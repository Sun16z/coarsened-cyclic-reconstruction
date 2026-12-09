#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int hex_norm(int x, int y) {
    int ax = x < 0 ? -x : x;
    int ay = y < 0 ? -y : y;
    int axy = (x + y) < 0 ? -(x + y) : (x + y);
    int m = ax > ay ? ax : ay;
    return m > axy ? m : axy;
}

/* Compute lambda_1^{hex}(L_a) = min_{x + a*y == 0 (mod p), (x,y)!=(0,0)} hex_norm(x, y) */
static int compute_lambda1(int p, int a) {
    int best = p;
    for (int y = -p; y <= p; y++) {
        int ay = (int)(((long long)a * y) % p);
        if (ay < 0) ay += p;
        int x1 = (p - ay) % p;          /* in [0, p-1] */
        int x2 = x1 - p;                /* in [-p, -1] */
        if (x1 != 0 || y != 0) {
            int n1 = hex_norm(x1, y);
            if (n1 < best) best = n1;
        }
        if (x2 != 0 || y != 0) {
            int n2 = hex_norm(x2, y);
            if (n2 < best) best = n2;
        }
    }
    return best;
}

static int mod_inv(int a, int p) {
    a %= p;
    if (a < 0) a += p;
    for (int x = 1; x < p; x++) {
        if ((a * x) % p == 1) return x;
    }
    return 0;
}

/* Canonical representative of AGL(1, Z/pZ) orbit of {0, 1, a} */
static int canon_a(int p, int a) {
    int cands[6];
    int b = (1 - a + p) % p;
    int ai = mod_inv(a, p);
    int bi = mod_inv(b, p);
    cands[0] = a;
    cands[1] = b;
    cands[2] = ai;
    cands[3] = bi;
    cands[4] = (1 - ai + p) % p;
    cands[5] = (1 - bi + p) % p;
    int mn = p;
    for (int i = 0; i < 6; i++) {
        if (cands[i] >= 2 && cands[i] < mn) mn = cands[i];
    }
    return mn;
}

/* Compute exact Psi_k({0, 1, a}) in Z/pZ (p <= 63) for k up to max_k.
   Fix d_0 = 0 by translation invariance: each k-subset containing 0 represents p/k shifts,
   actually count(w) = (p / k) * count_with_d0_eq_0(w). Since p is prime and k < p,
   just comparing count_with_d0_eq_0(w) is exact and k/p times faster! */
static uint64_t masks[64];
static uint64_t psi_counts[8][65];
static int cur_p;

static void dfs(int depth, int max_k, int start, uint64_t acc) {
    psi_counts[depth][__builtin_popcountll(acc)]++;
    if (depth == max_k) return;
    for (int i = start; i < cur_p; i++) {
        dfs(depth + 1, max_k, i + 1, acc ^ masks[i]);
    }
}

static void compute_psi(int p, int a, int max_k, uint64_t out[8][65]) {
    cur_p = p;
    memset(psi_counts, 0, sizeof(psi_counts));
    for (int d = 0; d < p; d++) {
        uint64_t m = 0;
        m ^= (1ULL << (d % p));
        m ^= (1ULL << ((d + 1) % p));
        m ^= (1ULL << ((d + a) % p));
        masks[d] = m;
    }
    /* Fix d_0 = 0 */
    dfs(1, max_k, 1, masks[0]);
    memcpy(out, psi_counts, sizeof(psi_counts));
}

static int eq_psi(uint64_t A[8][65], uint64_t B[8][65], int k, int p) {
    for (int w = 0; w <= p; w++) {
        if (A[k][w] != B[k][w]) return 0;
    }
    return 1;
}

int main(void) {
    int primes[] = {13, 17, 19, 23, 29, 31, 37, 41, 43};
    int nprimes = sizeof(primes) / sizeof(primes[0]);

    for (int pi = 0; pi < nprimes; pi++) {
        int p = primes[pi];
        int max_k = (p <= 37) ? 6 : 5;
        int seen[64] = {0};
        int reps[64], lam[64], nreps = 0;

        for (int a = 2; a <= p - 1; a++) {
            int c = canon_a(p, a);
            if (!seen[c]) {
                seen[c] = 1;
                reps[nreps] = c;
                lam[nreps] = compute_lambda1(p, c);
                nreps++;
            }
        }

        uint64_t (*all_psi)[8][65] = calloc(nreps, sizeof(*all_psi));
        int max_lam = 0;
        for (int i = 0; i < nreps; i++) {
            compute_psi(p, reps[i], max_k, all_psi[i]);
            if (lam[i] > max_lam) max_lam = lam[i];
        }

        printf("=== p = %d (AGL orbits for w=3: %d, max lambda1 = %d, tested up to k=%d) ===\n",
               p, nreps, max_lam, max_k);
        for (int i = 0; i < nreps; i++) {
            printf("  a=%2d: lambda1=%d\n", reps[i], lam[i]);
        }

        /* Check Sufficiency: for each k, do all i with lam[i] > k have identical Psi_k? */
        for (int k = 1; k <= max_k; k++) {
            int first_gt = -1;
            int cnt_gt = 0;
            int suff_ok = 1;
            int sharp_collisions = 0;
            for (int i = 0; i < nreps; i++) {
                if (lam[i] > k) {
                    cnt_gt++;
                    if (first_gt == -1) first_gt = i;
                    else if (!eq_psi(all_psi[first_gt], all_psi[i], k, p)) {
                        suff_ok = 0;
                        printf("  [COUNTEREXAMPLE TO SUFFICIENCY!] p=%d k=%d a1=%d(lam=%d) vs a2=%d(lam=%d)\n",
                               p, k, reps[first_gt], lam[first_gt], reps[i], lam[i]);
                    }
                }
            }
            /* Check Sharpness: if first_gt != -1, does ANY i with lam[i] == k match first_gt on Psi_k? */
            if (first_gt != -1) {
                for (int i = 0; i < nreps; i++) {
                    if (lam[i] == k) {
                        if (eq_psi(all_psi[first_gt], all_psi[i], k, p)) {
                            sharp_collisions++;
                            printf("  [NOTE: lam==k STILL MATCHES!] p=%d k=%d a_gt=%d(lam=%d) == a_eq=%d(lam=%d)\n",
                                   p, k, reps[first_gt], lam[first_gt], reps[i], lam[i]);
                        }
                    }
                }
            }
            printf("  k=%d: #orbits(lam>k)=%d, sufficiency=%s, #orbits(lam==k matching generic)=%d\n",
                   k, cnt_gt, suff_ok ? "PASS" : "FAIL", sharp_collisions);
        }
        free(all_psi);
    }
    return 0;
}

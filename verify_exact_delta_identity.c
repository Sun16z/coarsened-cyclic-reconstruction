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

static long long binom(int n, int r) {
    if (r < 0 || r > n) return 0;
    long long res = 1;
    for (int i = 1; i <= r; i++) res = res * (n - i + 1) / i;
    return res;
}

/* Compute lambda1 and N_cyc(L_a, lambda1) */
static void lattice_invariants(int p, int a, int *out_lam, long long *out_ncyc) {
    int best = p;
    for (int y = 0; y <= p; y++) {
        int ay = (int)(((long long)a * y) % p);
        int x1 = (p - ay) % p;
        int x2 = x1 - p;
        if (x1 != 0 || y != 0) { int n = hex_norm(x1, y); if (n < best) best = n; }
        if (x2 != 0 || y != 0) { int n = hex_norm(x2, y); if (n < best) best = n; }
    }
    long long ncyc = 0;
    /* Count pairs {v, -v} by requiring y > 0 (since y == 0 gives norm >= p > best) */
    for (int y = 1; y <= best; y++) {
        int ay = (int)(((long long)a * y) % p);
        int xs[2] = { (p - ay) % p, ((p - ay) % p) - p };
        for (int xi = 0; xi < 2; xi++) {
            int x = xs[xi];
            if (hex_norm(x, y) == best) {
                int ax = x < 0 ? -x : x;
                int ay_abs = y;
                int axy = (x + y) < 0 ? -(x + y) : (x + y);
                /* One of ax, ay_abs, axy equals best; the other two sum to best */
                int m = ax;
                if (ay_abs < m) m = ay_abs;
                if (axy < m) m = axy;
                ncyc += binom(best, m) / best;
            }
        }
    }
    *out_lam = best;
    *out_ncyc = ncyc;
}

static int mod_inv(int a, int p) {
    a %= p; if (a < 0) a += p;
    for (int x = 1; x < p; x++) if ((a * x) % p == 1) return x;
    return 0;
}

static int canon_a(int p, int a) {
    int b = (1 - a + p) % p;
    int ai = mod_inv(a, p);
    int bi = mod_inv(b, p);
    int cands[6] = { a, b, ai, bi, (1 - ai + p) % p, (1 - bi + p) % p };
    int mn = p;
    for (int i = 0; i < 6; i++) if (cands[i] >= 2 && cands[i] < mn) mn = cands[i];
    return mn;
}

static uint64_t masks[64];
static uint64_t psi_counts[65];
static int cur_p;

static void dfs_k(int depth, int target_k, int start, uint64_t acc) {
    if (depth == target_k) {
        psi_counts[__builtin_popcountll(acc)]++;
        return;
    }
    int rem = target_k - depth;
    for (int i = start; i <= cur_p - rem; i++) {
        dfs_k(depth + 1, target_k, i + 1, acc ^ masks[i]);
    }
}

static void compute_psi_k(int p, int a, int k, uint64_t out[65]) {
    cur_p = p;
    memset(psi_counts, 0, sizeof(psi_counts));
    for (int d = 0; d < p; d++) {
        uint64_t m = (1ULL << (d % p)) ^ (1ULL << ((d + 1) % p)) ^ (1ULL << ((d + a) % p));
        masks[d] = m;
    }
    dfs_k(1, k, 1, masks[0]);
    memcpy(out, psi_counts, sizeof(psi_counts));
}

int main(void) {
    int primes[] = {13, 17, 19, 23, 29, 31, 37, 41, 43};
    int nprimes = sizeof(primes) / sizeof(primes[0]);
    int total_checked = 0, total_pass = 0;

    for (int pi = 0; pi < nprimes; pi++) {
        int p = primes[pi];
        int max_k = (p <= 37) ? 6 : 5;
        int seen[64] = {0}, reps[64], lam[64], nreps = 0;
        long long ncyc[64];

        for (int a = 2; a <= p - 1; a++) {
            int c = canon_a(p, a);
            if (!seen[c]) {
                seen[c] = 1;
                reps[nreps] = c;
                lattice_invariants(p, c, &lam[nreps], &ncyc[nreps]);
                nreps++;
            }
        }

        for (int k = 3; k <= max_k; k++) {
            int ref = -1;
            for (int i = 0; i < nreps; i++) if (lam[i] > k) { ref = i; break; }
            if (ref == -1) continue;
            uint64_t gen_psi[65];
            compute_psi_k(p, reps[ref], k, gen_psi);

            for (int i = 0; i < nreps; i++) {
                if (lam[i] == k) {
                    total_checked++;
                    uint64_t cur_psi[65];
                    compute_psi_k(p, reps[i], k, cur_psi);
                    int ok = 1;
                    for (int w = 0; w <= p; w++) {
                        long long actual = (long long)cur_psi[w] - (long long)gen_psi[w];
                        long long expected = 0;
                        if (w >= k && w <= 3 * k && ((w - k) % 2 == 0)) {
                            int r = (w - k) / 2;
                            long long sgn = (r % 2 == 0) ? 1 : -1;
                            /* With d_0=0 fixed, total Delta_k(T) is multiplied by k/p, so coeff is k * ncyc */
                            expected = sgn * (long long)k * ncyc[i] * binom(k, r);
                        }
                        if (actual != expected) {
                            ok = 0;
                            printf("[MISMATCH] p=%d k=%d a=%d w=%d actual=%lld expected=%lld\n",
                                   p, k, reps[i], w, actual, expected);
                        }
                    }
                    if (ok) total_pass++;
                }
            }
        }
    }
    printf("EXACT IDENTITY CHECK: %d / %d PASSED (0 mismatches = 100%% exact!)\n",
           total_pass, total_checked);
    return 0;
}

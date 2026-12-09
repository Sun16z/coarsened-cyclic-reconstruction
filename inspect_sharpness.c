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

static int compute_lambda1(int p, int a) {
    int best = p;
    for (int y = -p; y <= p; y++) {
        int ay = (int)(((long long)a * y) % p);
        if (ay < 0) ay += p;
        int x1 = (p - ay) % p;
        int x2 = x1 - p;
        if (x1 != 0 || y != 0) { int n = hex_norm(x1, y); if (n < best) best = n; }
        if (x2 != 0 || y != 0) { int n = hex_norm(x2, y); if (n < best) best = n; }
    }
    return best;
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
        uint64_t m = 0;
        m ^= (1ULL << (d % p));
        m ^= (1ULL << ((d + 1) % p));
        m ^= (1ULL << ((d + a) % p));
        masks[d] = m;
    }
    dfs_k(1, k, 1, masks[0]);
    memcpy(out, psi_counts, sizeof(psi_counts));
}

int main(void) {
    /* 1. Test p=43, k=6 for a=7 (lam=7), a=10 (lam=7), a=6 (lam=6) */
    uint64_t p43_7[65], p43_10[65], p43_6[65];
    compute_psi_k(43, 7, 6, p43_7);
    compute_psi_k(43, 10, 6, p43_10);
    compute_psi_k(43, 6, 6, p43_6);

    int diff_7_10 = 0;
    for (int w = 0; w <= 43; w++) if (p43_7[w] != p43_10[w]) diff_7_10++;
    printf("p=43, k=6: a=7 (lam=7) vs a=10 (lam=7): diff_bins = %d\n", diff_7_10);

    printf("p=43, k=6: Delta(a=6 [lam=6] - a=7 [lam=7]):\n");
    for (int w = 0; w <= 43; w++) {
        if (p43_6[w] != p43_7[w]) {
            printf("  wt=%2d: %+lld (gen=%llu, a6=%llu)\n",
                   w, (long long)p43_6[w] - (long long)p43_7[w],
                   (unsigned long long)p43_7[w], (unsigned long long)p43_6[w]);
        }
    }

    /* 2. Inspect Delta at k = lam for p=37 (a=6 lam=6 vs a=11 lam=7) and p=31 (a=5 lam=5 vs a=6 lam=6) */
    struct { int p, a_eq, a_gt, k; } cases[] = {
        {19, 4, 8, 4},
        {31, 5, 6, 5},
        {31, 12, 6, 5},
        {37, 6, 11, 6},
    };
    for (int ci = 0; ci < 4; ci++) {
        int p = cases[ci].p, a1 = cases[ci].a_eq, a2 = cases[ci].a_gt, k = cases[ci].k;
        uint64_t c1[65], c2[65];
        compute_psi_k(p, a1, k, c1);
        compute_psi_k(p, a2, k, c2);
        printf("p=%d, k=%d: Delta(a=%d [lam=%d] - a=%d [lam=%d]):\n",
               p, k, a1, compute_lambda1(p, a1), a2, compute_lambda1(p, a2));
        for (int w = 0; w <= p; w++) {
            if (c1[w] != c2[w]) {
                printf("  wt=%2d: %+lld (gen=%llu, a_eq=%llu)\n",
                       w, (long long)c1[w] - (long long)c2[w],
                       (unsigned long long)c2[w], (unsigned long long)c1[w]);
            }
        }
    }
    return 0;
}

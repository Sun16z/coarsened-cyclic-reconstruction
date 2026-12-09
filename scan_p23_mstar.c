/*
 * Fast Full-SWE Collision & m*(p) Scanner for Prime p = 23 (all 1 <= |A| <= 11).
 *
 * Uses progressive hashing/refinement:
 *   Stage 0: Canonical AGL(1, Z/23Z) orbit enumeration via 2^22 bitmap (~4MB RAM).
 *   Stage 1: Filter by unordered Psi_2 (sorted mu_2 spectrum) -> eliminates >95% of orbits in <0.1s.
 *   Stage 2: Filter surviving classes by w_r = 3 slice (Psi_3).
 *   Stage 3: Filter surviving classes by w_r = 4, 5, ..., 11 slices (and full 2^23 Gray code if needed).
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define P 23

static inline int popcount32(uint32_t x) {
    return __builtin_popcount(x);
}

static void build_shifts(uint32_t mask, int p, uint32_t *shifts) {
    uint32_t full = (1u << p) - 1u;
    shifts[0] = mask;
    for (int s = 1; s < p; s++) {
        uint32_t prev = shifts[s - 1];
        shifts[s] = ((prev << 1) | (prev >> (p - 1))) & full;
    }
}

static void compute_slice_hist(const uint32_t *shifts, int p, int k, uint32_t *hist) {
    memset(hist, 0, sizeof(uint32_t) * (p + 1));
    if (k == 0) { hist[0] = 1; return; }
    if (k == p) {
        uint32_t all = 0;
        for (int s = 0; s < p; s++) all ^= shifts[s];
        hist[popcount32(all)] = 1;
        return;
    }
    int rem = k - 1;
    if (rem == 0) { hist[popcount32(shifts[0])] = 1; return; }
    uint32_t comb = (1u << rem) - 1u;
    uint32_t limit = 1u << (p - 1);
    uint32_t base = shifts[0];
    while (comb < limit) {
        uint32_t acc = base;
        uint32_t tmp = comb;
        while (tmp) {
            int b = __builtin_ctz(tmp);
            acc ^= shifts[b + 1];
            tmp &= (tmp - 1);
        }
        hist[popcount32(acc)]++;
        uint32_t c = comb & -comb;
        uint32_t r = comb + c;
        comb = (((r ^ comb) >> 2) / c) | r;
    }
}

/* Full 2^23 Gray-code SWE (only called on rare survivors after k=5!) */
static void compute_full_swe(uint32_t mask, int p, uint32_t *swe) {
    memset(swe, 0, sizeof(uint32_t) * (p + 1) * (p + 1));
    uint32_t shifts[32];
    build_shifts(mask, p, shifts);
    uint32_t total = 1u << p;
    uint32_t r = 0, prod = 0;
    int wt_r = 0;
    swe[0] = 1;
    for (uint32_t i = 1; i < total; i++) {
        int bit = __builtin_ctz(i);
        uint32_t bmask = 1u << bit;
        if (r & bmask) wt_r--; else wt_r++;
        r ^= bmask;
        prod ^= shifts[bit];
        swe[wt_r * (p + 1) + popcount32(prod)]++;
    }
}

static void print_set(uint32_t mask, int p) {
    printf("{");
    int first = 1;
    for (int i = 0; i < p; i++) {
        if ((mask >> i) & 1u) {
            if (!first) printf(",");
            printf("%d", i);
            first = 0;
        }
    }
    printf("}");
}

typedef struct {
    uint32_t mask;
    uint64_t hash;
    uint32_t hist[24];
} Item;

static uint64_t hash_hist(const uint32_t *h, int len) {
    uint64_t x = 1469598103934665603ULL;
    for (int i = 0; i < len; i++) {
        x ^= h[i];
        x *= 1099511628211ULL;
    }
    return x;
}

static int cmp_item(const void *a, const void *b) {
    const Item *x = (const Item *)a;
    const Item *y = (const Item *)b;
    if (x->hash != y->hash) return (x->hash > y->hash) - (x->hash < y->hash);
    return memcmp(x->hist, y->hist, sizeof(x->hist));
}

int main(void) {
    int p = P;
    printf("=== Scanning ALL AGL(1, Z/%dZ) orbits (1 <= w <= %d) ===\n", p, (p - 1) / 2);

    uint8_t *seen = (uint8_t *)calloc(1u << (p - 1), 1);
    int cap = 20000;
    uint32_t *orbits = (uint32_t *)malloc(sizeof(uint32_t) * cap);
    int n_orb = 0;

    for (uint32_t half = 0; half < (1u << (p - 1)); half++) {
        if (seen[half]) continue;
        uint32_t mask = (half << 1) | 1u;
        int w = popcount32(mask);
        if (w > (p - 1) / 2) continue;

        int elems[32], cnt = 0;
        for (int i = 0; i < p; i++) if ((mask >> i) & 1u) elems[cnt++] = i;
        uint32_t canon = 0xFFFFFFFFu;
        for (int a = 1; a < p; a++) {
            for (int idx = 0; idx < cnt; idx++) {
                int anchor = elems[idx];
                uint32_t m = 0;
                for (int j = 0; j < cnt; j++) {
                    int pos = (a * (elems[j] - anchor)) % p;
                    if (pos < 0) pos += p;
                    m |= (1u << pos);
                }
                seen[m >> 1] = 1;
                if (m < canon) canon = m;
            }
        }
        if (n_orb == cap) {
            cap *= 2;
            orbits = (uint32_t *)realloc(orbits, sizeof(uint32_t) * cap);
        }
        orbits[n_orb++] = canon;
    }
    free(seen);
    printf("Total AGL(1, Z/%dZ) orbits: %d\n", p, n_orb);
    fflush(stdout);

    int max_m_needed = 1;
    int full_collisions = 0;

    for (int w = 1; w <= (p - 1) / 2; w++) {
        int cnt = 0;
        for (int i = 0; i < n_orb; i++) if (popcount32(orbits[i]) == w) cnt++;
        if (cnt <= 1) continue;

        Item *items = (Item *)malloc(sizeof(Item) * cnt);
        int idx = 0;
        for (int i = 0; i < n_orb; i++) {
            if (popcount32(orbits[i]) == w) {
                items[idx].mask = orbits[i];
                uint32_t sh[32];
                build_shifts(orbits[i], p, sh);
                compute_slice_hist(sh, p, 2, items[idx].hist);
                items[idx].hash = hash_hist(items[idx].hist, p + 1);
                idx++;
            }
        }
        qsort(items, cnt, sizeof(Item), cmp_item);

        /* Collect non-singleton Psi_2 classes */
        int psi2_surv = 0, psi3_surv = 0, psi4_surv = 0, psi5_surv = 0;
        int i = 0;
        while (i < cnt) {
            int j = i + 1;
            while (j < cnt && items[j].hash == items[i].hash &&
                   memcmp(items[j].hist, items[i].hist, sizeof(items[i].hist)) == 0) j++;
            int csz = j - i;
            if (csz > 1) {
                psi2_surv += csz;
                /* Refine this small class by k = 3, 4, 5, then full SWE if still colliding! */
                int *cls = (int *)calloc(csz, sizeof(int));
                int n_cls = 1;
                uint32_t (*sh)[32] = malloc(sizeof(uint32_t[32]) * csz);
                for (int t = 0; t < csz; t++) build_shifts(items[i + t].mask, p, sh[t]);

                for (int k = 3; k <= 5 && n_cls < csz; k++) {
                    int *cls_sz = (int *)calloc(n_cls, sizeof(int));
                    for (int t = 0; t < csz; t++) cls_sz[cls[t]]++;
                    uint32_t (*h)[32] = calloc(csz, sizeof(uint32_t[32]));
                    for (int t = 0; t < csz; t++)
                        if (cls_sz[cls[t]] > 1) compute_slice_hist(sh[t], p, k, h[t]);
                    int *ncls = (int *)malloc(sizeof(int) * csz);
                    for (int t = 0; t < csz; t++) ncls[t] = -1;
                    int nc = 0;
                    for (int t = 0; t < csz; t++) {
                        if (ncls[t] != -1) continue;
                        ncls[t] = nc;
                        if (cls_sz[cls[t]] > 1) {
                            for (int u = t + 1; u < csz; u++) {
                                if (cls[u] == cls[t] && ncls[u] == -1 &&
                                    memcmp(h[t], h[u], sizeof(uint32_t) * (p + 1)) == 0) {
                                    ncls[u] = nc;
                                }
                            }
                        }
                        nc++;
                    }
                    if (nc > n_cls && k > max_m_needed) max_m_needed = k;
                    free(cls); cls = ncls; n_cls = nc;
                    free(cls_sz); free(h);

                    /* Count survivors */
                    int s = 0;
                    int *cs2 = (int *)calloc(n_cls, sizeof(int));
                    for (int t = 0; t < csz; t++) cs2[cls[t]]++;
                    for (int t = 0; t < csz; t++) if (cs2[cls[t]] > 1) s++;
                    free(cs2);
                    if (k == 3) psi3_surv += s;
                    else if (k == 4) psi4_surv += s;
                    else if (k == 5) psi5_surv += s;
                }

                if (n_cls < csz) {
                    /* Still colliding after k = 5! Run full 2^23 SWE on surviving pairs! */
                    int *cls_sz = (int *)calloc(n_cls, sizeof(int));
                    for (int t = 0; t < csz; t++) cls_sz[cls[t]]++;
                    for (int c = 0; c < n_cls; c++) {
                        if (cls_sz[c] <= 1) continue;
                        int mems[64], nm = 0;
                        for (int t = 0; t < csz; t++) if (cls[t] == c) mems[nm++] = t;
                        uint32_t **swes = (uint32_t **)malloc(sizeof(uint32_t *) * nm);
                        for (int a = 0; a < nm; a++) {
                            swes[a] = (uint32_t *)malloc(sizeof(uint32_t) * (p + 1) * (p + 1));
                            compute_full_swe(items[i + mems[a]].mask, p, swes[a]);
                        }
                        for (int a = 0; a < nm; a++) {
                            for (int b = a + 1; b < nm; b++) {
                                /* Find first k where SWE differs */
                                int first_diff = -1;
                                for (int k = 0; k <= p; k++) {
                                    if (memcmp(&swes[a][k * (p + 1)], &swes[b][k * (p + 1)],
                                               sizeof(uint32_t) * (p + 1)) != 0) {
                                        first_diff = k;
                                        break;
                                    }
                                }
                                if (first_diff == -1) {
                                    full_collisions++;
                                    printf("  [!!! FULL SWE COLLISION at p=%d, w=%d !!!]: ", p, w);
                                    print_set(items[i + mems[a]].mask, p);
                                    printf(" vs ");
                                    print_set(items[i + mems[b]].mask, p);
                                    printf("\n");
                                    fflush(stdout);
                                } else {
                                    if (first_diff > max_m_needed) max_m_needed = first_diff;
                                    printf("  [High-order sep at p=%d, w=%d, k=%d]: ", p, w, first_diff);
                                    print_set(items[i + mems[a]].mask, p);
                                    printf(" vs ");
                                    print_set(items[i + mems[b]].mask, p);
                                    printf("\n");
                                    fflush(stdout);
                                }
                            }
                        }
                        for (int a = 0; a < nm; a++) free(swes[a]);
                        free(swes);
                    }
                    free(cls_sz);
                }
                free(cls);
                free(sh);
            }
            i = j;
        }
        printf("  w=%2d: orbits=%4d | Psi2_surv=%4d | Psi3_surv=%3d | Psi4_surv=%2d | Psi5_surv=%2d\n",
               w, cnt, psi2_surv, psi3_surv, psi4_surv, psi5_surv);
        fflush(stdout);
        free(items);
    }

    if (full_collisions > 0) {
        printf("\nRESULT for p = %d: m*(%d) = INFINITY! (%d full SWE collision pairs found!)\n", p, p, full_collisions);
    } else {
        printf("\nRESULT for p = %d: m*(%d) = %d\n", p, p, max_m_needed);
    }
    free(orbits);
    return 0;
}

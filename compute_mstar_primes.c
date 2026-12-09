/*
 * Exact Computation of m*(p) for Prime Cyclic Groups Z/pZ (p in {3, 5, 7, 11, 13, 17, 19}):
 *
 * For each prime p, enumerates ALL AGL(1, Z/pZ)-inequivalent subsets A of Z/pZ
 * with 1 <= |A| <= (p-1)/2 (since |A| and p-|A| are separated by Psi_1 = {|A|}).
 *
 * Groups subsets by their progressive split weight enumerator slices:
 *   Slice w_r = 1: |A|
 *   Slice w_r = 2: multiset of W(x_A * r) over r of weight 2 (equiv to Psi_2)
 *   Slice w_r = 3: multiset of W(x_A * r) over r of weight 3 (equiv to Psi_3)
 *   ...
 *   Full split weight enumerator: all w_r = 0..p.
 *
 * Determines the EXACT minimal sufficient coarsened order m*(p), and checks whether
 * any two AGL(1, Z/pZ)-inequivalent subsets share the ENTIRE split weight enumerator!
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static inline int popcount32(uint32_t x) {
    return __builtin_popcount(x);
}

static uint32_t canonical_agl(uint32_t mask, int p) {
    uint32_t best = 0xFFFFFFFFu;
    /* All affine maps x -> (a*x + b) mod p, a in 1..p-1, b in 0..p-1 */
    /* Optimization: only consider shifts b that map some set bit to 0! */
    int elems[32], w = 0;
    for (int i = 0; i < p; i++)
        if ((mask >> i) & 1u) elems[w++] = i;
    if (w == 0) return 0;

    for (int a = 1; a < p; a++) {
        for (int idx = 0; idx < w; idx++) {
            int anchor = elems[idx];
            uint32_t m = 0;
            for (int j = 0; j < w; j++) {
                int pos = (a * (elems[j] - anchor)) % p;
                if (pos < 0) pos += p;
                m |= (1u << pos);
            }
            if (m < best) best = m;
        }
    }
    return best;
}

/* Compute cyclic convolution mask of A with r in F_2[X]/(X^p - 1) */
static inline uint32_t conv_mod_p(const uint32_t *shifts, uint32_t r, int p) {
    uint32_t res = 0;
    while (r) {
        int bit = __builtin_ctz(r);
        res ^= shifts[bit];
        r &= (r - 1);
    }
    return res;
}

static void build_shifts(uint32_t mask, int p, uint32_t *shifts) {
    uint32_t full = (1u << p) - 1u;
    shifts[0] = mask;
    for (int s = 1; s < p; s++) {
        uint32_t prev = shifts[s - 1];
        shifts[s] = ((prev << 1) | (prev >> (p - 1))) & full;
    }
}

/* Compute exact weight histogram of W(x_A * r) for all r of weight k with bit 0 fixed to 1
 * (since cyclic shift preserves W(x_A * r), fixing bit 0 = 1 divides every count by p/gcd(k,p) = p
 * for 1 <= k <= p-1 when p is prime!). Wait: every nonzero r of weight 1 <= k <= p-1 has
 * orbit size p under cyclic shift, so we can just fix bit 0 = 1 and choose k-1 bits from 1..p-1!
 * Wait: fixing bit 0 = 1 samples each orbit of size p exactly k times! Since k is constant across
 * all A for fixed k, the histogram over {r : wt(r)=k, r_0=1} is EXACTLY (k/p) times the full
 * histogram over {r : wt(r)=k}! That gives a p/k speedup with ZERO loss of exactness! */
static void compute_slice_hist(const uint32_t *shifts, int p, int k, uint32_t *hist) {
    memset(hist, 0, sizeof(uint32_t) * (p + 1));
    if (k == 0) { hist[0] = 1; return; }
    if (k == p) {
        uint32_t all = 0;
        for (int s = 0; s < p; s++) all ^= shifts[s];
        hist[popcount32(all)] = 1;
        return;
    }
    /* Enumerate all (k-1)-subsets of {1..p-1} using Gosper's hack */
    int rem = k - 1;
    if (rem == 0) {
        hist[popcount32(shifts[0])] = 1;
        return;
    }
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

/* Compute FULL split weight enumerator of A in O(2^p) via Gray code (for p <= 19) */
static void compute_full_swe(uint32_t mask, int p, uint32_t *swe) {
    /* swe[u * (p+1) + v] = #{r : wt(r)=u, wt(x_A * r)=v} */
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

static int cmp_u32(const void *a, const void *b) {
    uint32_t x = *(const uint32_t *)a;
    uint32_t y = *(const uint32_t *)b;
    return (x > y) - (x < y);
}

static void analyze_prime(int p) {
    printf("=== Prime p = %d ===\n", p);
    uint32_t max_mask = 1u << p;
    /* Enumerate all canonical AGL(1, Z/pZ) orbits with 1 <= w <= (p-1)/2 */
    /* Optimization: bit 0 is always 1 in canonical representative */
    int cap = 10000;
    uint32_t *orbits = (uint32_t *)malloc(sizeof(uint32_t) * cap);
    int n_orb = 0;

    /* Use a bitmap of seen masks with bit 0 = 1? For p <= 19, 2^(p-1) = 262144 bits = 32KB! */
    uint8_t *seen = (uint8_t *)calloc(1u << (p - 1), 1);
    for (uint32_t half = 0; half < (1u << (p - 1)); half++) {
        if (seen[half]) continue;
        uint32_t mask = (half << 1) | 1u;
        int w = popcount32(mask);
        if (w > (p - 1) / 2) continue;
        /* Mark all affine images of mask that have bit 0 = 1 */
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
    qsort(orbits, n_orb, sizeof(uint32_t), cmp_u32);
    printf("Total AGL(1, Z/%dZ) orbits (1 <= |A| <= %d): %d\n", p, (p - 1) / 2, n_orb);

    /* Group orbits by weight w, then refine progressively by k = 2, 3, ..., p */
    int max_m_needed = 1;
    int full_collisions = 0;
    uint32_t witness_a = 0, witness_b = 0;
    int witness_w = 0, witness_m = 1;

    /* For each weight w */
    for (int w = 1; w <= (p - 1) / 2; w++) {
        int idxs[4096], cnt = 0;
        for (int i = 0; i < n_orb; i++) {
            if (popcount32(orbits[i]) == w) idxs[cnt++] = i;
        }
        if (cnt <= 1) continue;

        /* Maintain equivalence classes among these cnt orbits */
        int *cls = (int *)calloc(cnt, sizeof(int));
        int n_cls = 1;

        /* Precompute shifts for all cnt orbits */
        uint32_t (*all_shifts)[32] = malloc(sizeof(uint32_t[32]) * cnt);
        for (int i = 0; i < cnt; i++) build_shifts(orbits[idxs[i]], p, all_shifts[i]);

        /* Refine by slice k = 2, 3, ..., p */
        for (int k = 2; k <= p && n_cls < cnt; k++) {
            /* Compute slice k ONLY for elements in non-singleton classes */
            int *cls_size = (int *)calloc(n_cls, sizeof(int));
            for (int i = 0; i < cnt; i++) cls_size[cls[i]]++;

            uint32_t (*hists)[32] = calloc(cnt, sizeof(uint32_t[32]));
            for (int i = 0; i < cnt; i++) {
                if (cls_size[cls[i]] > 1) {
                    compute_slice_hist(all_shifts[i], p, k, hists[i]);
                }
            }

            /* Split each non-singleton class by hists[i] */
            int *new_cls = (int *)malloc(sizeof(int) * cnt);
            for (int i = 0; i < cnt; i++) new_cls[i] = -1;
            int next_c = 0;
            for (int i = 0; i < cnt; i++) {
                if (new_cls[i] != -1) continue;
                new_cls[i] = next_c;
                if (cls_size[cls[i]] > 1) {
                    for (int j = i + 1; j < cnt; j++) {
                        if (cls[j] == cls[i] && new_cls[j] == -1) {
                            if (memcmp(hists[i], hists[j], sizeof(uint32_t) * (p + 1)) == 0) {
                                new_cls[j] = next_c;
                            }
                        }
                    }
                }
                next_c++;
            }

            /* If any class split at this k, record that k was needed */
            if (next_c > n_cls) {
                if (k > max_m_needed) {
                    max_m_needed = k;
                    /* Find a pair that was together at k-1 and separated at k */
                    for (int i = 0; i < cnt; i++) {
                        for (int j = i + 1; j < cnt; j++) {
                            if (cls[i] == cls[j] && new_cls[i] != new_cls[j]) {
                                witness_a = orbits[idxs[i]];
                                witness_b = orbits[idxs[j]];
                                witness_w = w;
                                witness_m = k;
                                goto found_wit;
                            }
                        }
                    }
                found_wit:;
                }
            }
            free(cls);
            cls = new_cls;
            n_cls = next_c;
            free(cls_size);
            free(hists);
        }

        if (n_cls < cnt) {
            /* FULL SPLIT WEIGHT ENUMERATOR COLLISION FOUND!! */
            int *cls_size = (int *)calloc(n_cls, sizeof(int));
            for (int i = 0; i < cnt; i++) cls_size[cls[i]]++;
            for (int c = 0; c < n_cls; c++) {
                if (cls_size[c] > 1) {
                    full_collisions++;
                    printf("  [!!! FULL SWE COLLISION at p=%d, w=%d, class size=%d !!!]: ", p, w, cls_size[c]);
                    for (int i = 0; i < cnt; i++) {
                        if (cls[i] == c) {
                            print_set(orbits[idxs[i]], p);
                            printf(" ");
                        }
                    }
                    printf("\n");
                }
            }
            free(cls_size);
        }

        free(cls);
        free(all_shifts);
    }

    if (full_collisions > 0) {
        printf("RESULT for p = %d: m*(%d) = INFINITY! (%d full SWE collision classes found!)\n\n", p, p, full_collisions);
    } else {
        printf("RESULT for p = %d: m*(%d) = %d (unique up to AGL(1, Z/%dZ))\n", p, p, max_m_needed, p);
        if (witness_m > 1) {
            printf("  Tightest separation witness (matches Psi_1..Psi_%d, separates at Psi_%d, w=%d): ",
                   witness_m - 1, witness_m, witness_w);
            print_set(witness_a, p);
            printf(" vs ");
            print_set(witness_b, p);
            printf("\n");
        }
        printf("\n");
    }

    free(orbits);
}

int main(void) {
    int primes[] = {3, 5, 7, 11, 13, 17, 19};
    for (int i = 0; i < 7; i++) {
        analyze_prime(primes[i]);
    }
    return 0;
}

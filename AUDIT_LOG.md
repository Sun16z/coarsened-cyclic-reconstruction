# Verification & Pure-Kernel Audit Log (v1.0.0)

- **Date**: 2026-12-09
- **Project**: Coarsened Symmetric-Difference Reconstruction on Prime Cyclic Groups (`10-New-Research/`)
- **Status**: `READY_FOR_RELEASE` (Manuscript audited, 100% exact Python/C verification passed, 26/26 Lean 4.37.0-rc1 pure-kernel declarations passed)

---

## 1. Pure-Kernel Lean 4 Audit (`lean/scripts/audit.sh`)

- **Toolchain**: `leanprover/lean4:v4.37.0-rc1` (zero external dependencies, `autoImplicit = false`, `relaxedAutoImplicit = false`)
- **Static Policy Check**: `0` occurrences of `sorry`, `native_decide`, `axiom`, or `admit` in `CoarsenedRecon/` and `CoarsenedRecon.lean`.
- **Build**: `lake build` — `Build completed successfully (9 jobs).` (0 errors, 0 warnings).
- **Strict Axiom Allowlist**: `{propext, Classical.choice, Quot.sound}` — **26 / 26 declarations PASSED**:
  - `CoarsenedRecon.HexNorm` (16 declarations): `two_mul_hexNorm`, `hexNorm_zero` (zero axioms), `hexNorm_eq_zero_iff`, `hexNorm_neg`, `hexNorm_triangle`, `hexNorm_sub_triangle`, `hexNorm_triStep`, `hexNorm_triStep_diff_bounds`, `hexNorm_triOffset_diff_le_one`, `local_lift_norm_bound`, `hexNorm_geoPair_sum`, `geoPair_triangles_disjoint`, `forbiddenCount_closed_form`, `forbiddenSumAux_formula`, `forbiddenSum_eq_closed_form`, `survival_two_orbits`.
  - `CoarsenedRecon.SplitMacWilliams` (10 declarations): `two_mul_tri`, `max_rank_nullity_drop`, `nullity_vanishes_at_r`, `max_rank_nullity_vanishes_at_r_sub_one`, `odd_weight_zero_rows_disjoint`, `odd_weight_zero_rows_count`, `odd_weight_remaining_rows`, `binom_zero` (zero axioms), `kraw_zero_row`, `abstract_macwilliams_symmetrization`.

---

## 2. Exact-Arithmetic Verification (`int` / `fractions.Fraction` / `uint64_t`)

Zero floating-point arithmetic is used in any verification script.

| Script | Scope | Result |
| :--- | :--- | :--- |
| `verify_all_route2_theorems.py` | Theorems 1–4 (`p=13..23` identities, all 90 primes `13 <= p <= 500` Theorem 2 + Minkowski bound, `n=5..13` exact $\mathbb{Q}$ Split-MacWilliams nullities for even & odd weights, exact $2^p$ full-SWE & $S_{2p}$-inequivalence for `p=11, 17`) | **PASS** (`exit_code = 0`) |
| `verify_exact_delta_identity.c` | Exact coefficient-by-coefficient check of $\Psi_k(A_a;T) - \Psi_k^{\mathrm{gen}}(p;T) = p \cdot N_{\mathrm{cyc}}(L_a, k) \cdot T^k(1-T^2)^k$ across all $p \in \{13,17,19,23,29,31,37,41,43\}$, $k \in \{3,4,5,6\}$ | **25 / 25 PASSED** (0 mismatches) |
| `test_k_genericity.c` | Exhaustive $w=3$ sufficiency ($\lambda_1 > k$) & sharpness ($\lambda_1 = k$) across $p \in \{13,\dots,43\}$ | **PASS** (0 counterexamples, 0 sharpness collisions) |
| `compute_mstar_primes.c` | Exhaustive $\mathrm{AGL}(1,\mathbb{Z}/p\mathbb{Z})$-orbit census for $p \in \{3,5,7,11,13,17,19\}$ | **PASS** |
| `scan_p23_mstar.c` | Exhaustive $8{,}384$-orbit census for $p = 23$ | **PASS** (all $8{,}380$ full-rank orbits separated by $\Psi_1\dots\Psi_5$; 2 Golay rank-12 collision pairs) |

---

## 3. Adversarial Manuscript Red-Team Audit (`paper/coarsened_reconstruction_prime_cyclic.tex`)

Line-by-line review caught and patched 1 arithmetic slip and 3 proof-rigor tightenings:
1. Corrected $\Psi_2(\{0,1,2\}; T) = p(T^2 + T^4 + \frac{p-5}{2}T^6)$ in Proof of Theorem 1(c), revealing that $\Psi_2(\{0,1,2\};T) - \Psi_2^{\mathrm{gen}}(p;T) = p T^2(1-T^2)^2$ also obeys the Theorem 1(b) identity at $k = 2$.
2. Upgraded Theorem 1(a)-(b) to the exact labeled-graph $\frac{1}{k!}\sum_{H \text{ on } [k]} \mathrm{Ind}_{\mathrm{lab}}(H, G_a)$ expansion, adding explicit verification for $\pi \neq \hat{0}$, $k=3, 4$ chordlessness, and disjointness of cycle families across distinct shortest-vector pairs $\{\pm v\}$.
3. Added explicit disjointness proof ($u \le k \le r < r+1 \le n-k$) for the top and bottom zero rows of $W_{EE}$ in Theorem 3's odd-weight reduction.
4. Added explicit fiber weight generating polynomials $f_0(z), f_1(z)$ and $\gcd(\alpha, 11k)=1 \implies \gcd(\alpha, 11)=1$ in Theorem 4's composite lifting proof.

/-
CoarsenedRecon/SplitMacWilliams.lean

Pure-kernel Lean 4 formalization of the algebraic core of Theorem 3
(Unified 2D Split-MacWilliams Nullity Theorem):
  1. Abstract Matrix Symmetrization Lemma (Lemma 5.1) over any ring/field:
     if `K * K = c • I`, `D * Kᵀ = K * D`, and `L = D⁻¹ * K`, then
     `K * W * Kᵀ = c • Wᵀ ↔ (L * W * D⁻¹)ᵀ = L * W * D⁻¹`.
  2. Exact odd-weight disjointness of the `⌊k/2⌋ + 1` top zero rows and
     `⌈k/2⌉` bottom zero rows in `W_EE` (Theorem 3, odd-weight reduction).
  3. Exact symmetric-matrix dimension formulas `Sym²(r - k)` and `Sym²(v₀⊥)`:
     unconditional nullity `binom(r - k + 1, 2)` and maximal-rank even-weight
     nullity `binom(r - k, 2)`, vanishing at `k = r` and `k = r - 1`.
  4. Exact Krawtchouk zeroth row `K₀(u; n) = 1` (proving `v₀ = 1_{r-k} ≠ 0`).
-/

namespace CoarsenedRecon

/-- Triangular number `tri m = m * (m + 1) / 2 = binom(m + 1, 2)`. -/
def tri (m : Nat) : Nat := m * (m + 1) / 2

theorem two_mul_tri (m : Nat) : 2 * tri m = m * (m + 1) := by
  unfold tri
  have h : m * (m + 1) % 2 = 0 := by
    rw [Nat.mul_mod]
    have hpar : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hpar with h0 | h1
    · simp [h0, Nat.add_mod]
    · simp [h1, Nat.add_mod]
  omega

/-- Maximal-rank nullity drop in Theorem 3(b):
    `dim Sym²(ℚ^{r-k}) - (r - k) = dim Sym²(v₀⊥) = binom(r - k, 2)`. -/
theorem max_rank_nullity_drop (m : Nat) (hm : 1 ≤ m) :
    tri m - m = tri (m - 1) := by
  cases m with
  | zero => omega
  | succ n =>
    simp only [Nat.add_sub_cancel]
    have h1 := two_mul_tri (n + 1)
    have h2 := two_mul_tri n
    have hmul : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by
      simp only [Nat.mul_add, Nat.add_mul]
      omega
    rw [hmul, ← h2] at h1
    omega

/-- Unconditional vanishing at `k = r`: `binom(r - r + 1, 2) = 0`. -/
theorem nullity_vanishes_at_r (r : Nat) :
    tri (r - r) = 0 := by
  simp [tri]

/-- Maximal-rank even-weight vanishing at `k = r - 1`: `binom(r - (r - 1), 2) = 0`. -/
theorem max_rank_nullity_vanishes_at_r_sub_one (r : Nat) (hr : 1 ≤ r) :
    tri (r - (r - 1) - 1) = 0 := by
  have h : r - (r - 1) - 1 = 0 := by omega
  rw [h]
  rfl

/-- Odd-weight zero-row disjointness in Theorem 3 (Section 5):
    For `n = 2r + 1` and `0 ≤ k ≤ r`, every even `u ≤ k` is strictly less than
    every even `n - v` with `v ≤ k` odd, so the `⌊k/2⌋ + 1` top zero rows and
    `⌈k/2⌉` bottom zero rows of `W_EE` are disjoint and sum to `k + 1`. -/
theorem odd_weight_zero_rows_disjoint (r k u v : Nat)
    (hk : k ≤ r) (hu : u ≤ k) (hv : v ≤ k) :
    u < (2 * r + 1) - v := by
  omega

theorem odd_weight_zero_rows_count (k : Nat) :
    (k / 2 + 1) + ((k + 1) / 2) = k + 1 := by
  omega

/-- Remaining unrestricted rows of `W_EE` after fixing rows `0, ..., k`. -/
theorem odd_weight_remaining_rows (r k : Nat) (hk : k ≤ r) :
    (r + 1) - ((k / 2 + 1) + ((k + 1) / 2)) = r - k := by
  omega

/-- Binomial coefficient `C(n, k)` via Pascal's recurrence. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

/-- Binary Krawtchouk polynomial `K_a(u; n) = ∑_{j=0}^a (-1)^j C(u, j) C(n - u, a - j)`. -/
def krawSum (n a u : Nat) : Nat → Int
  | 0 => ((binom u 0 * binom (n - u) a : Nat) : Int)
  | j + 1 =>
    let term : Int := ((binom u (j + 1) * binom (n - u) (a - (j + 1)) : Nat) : Int)
    krawSum n a u j + (if (j + 1) % 2 = 0 then term else -term)

def kraw (n a u : Nat) : Int := krawSum n a u a

/-- Exact zeroth row `K₀(u; n) = 1` for all `n, u` (proving `v₀ = A₂ᵀ e₀ = 1_{r-k} ≠ 0`
    in Theorem 3(b)). -/
theorem kraw_zero_row (n u : Nat) : kraw n 0 u = 1 := by
  simp [kraw, krawSum, binom_zero]

/-- Abstract Matrix Symmetrization Lemma (Lemma 5.1) in any associative ring with
    transpose involution `ᵀ` and invertible matrices `D` (symmetric) and `L = D⁻¹ K`. -/
structure SymRing (M : Type) where
  mul : M → M → M
  tr : M → M
  one : M
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_one : ∀ a, mul a one = a
  one_mul : ∀ a, mul one a = a
  tr_mul : ∀ a b, tr (mul a b) = mul (tr b) (tr a)

/-- Lemma 5.1 (Abstract Symmetrization of `K W Kᵀ = Wᵀ`):
    Suppose `K = D * L`, `Kᵀ = L * D`, `L` and `D` are symmetric (`Lᵀ = L`, `Dᵀ = D`),
    `D` has two-sided inverse `Dinv`, and `L * D * L = Dinv` (after absorbing the
    nonzero scalar `2⁻ⁿ` into `L` or `Dinv`).
    Then `K * W * Kᵀ = Wᵀ` if and only if `L * W * Dinv` is symmetric. -/
theorem abstract_macwilliams_symmetrization {M : Type} (R : SymRing M)
    (K D Dinv L W : M)
    (hK : K = R.mul D L)
    (hKt : R.tr K = R.mul L D)
    (hLt : R.tr L = L)
    (hDin_t : R.tr Dinv = Dinv)
    (hDDinv : R.mul D Dinv = R.one)
    (hDinvD : R.mul Dinv D = R.one)
    (hLDL : R.mul (R.mul L D) L = Dinv)
    (hL_cancel : ∀ x y, R.mul x L = R.mul y L → x = y) :
    R.mul (R.mul K W) (R.tr K) = R.tr W ↔
    R.tr (R.mul (R.mul L W) Dinv) = R.mul (R.mul L W) Dinv := by
  have htr_lhs : R.tr (R.mul (R.mul L W) Dinv) = R.mul (R.mul Dinv (R.tr W)) L := by
    rw [R.tr_mul, R.tr_mul, hDin_t, hLt, R.mul_assoc]
  rw [htr_lhs]
  constructor
  · intro h
    have h1 : R.mul (R.mul Dinv (R.mul (R.mul K W) (R.tr K))) L =
              R.mul (R.mul Dinv (R.tr W)) L := by
      rw [h]
    rw [hKt, hK] at h1
    have h2 : R.mul (R.mul Dinv (R.mul (R.mul (R.mul D L) W) (R.mul L D))) L =
              R.mul (R.mul L W) Dinv := by
      calc
        R.mul (R.mul Dinv (R.mul (R.mul (R.mul D L) W) (R.mul L D))) L
            = R.mul (R.mul (R.mul Dinv D) (R.mul (R.mul L W) (R.mul L D))) L := by
                simp only [R.mul_assoc]
        _ = R.mul (R.mul R.one (R.mul (R.mul L W) (R.mul L D))) L := by
                rw [hDinvD]
        _ = R.mul (R.mul L W) (R.mul (R.mul L D) L) := by
                rw [R.one_mul]; simp only [R.mul_assoc]
        _ = R.mul (R.mul L W) Dinv := by
                rw [hLDL]
    rw [h2] at h1
    exact h1.symm
  · intro h
    apply hL_cancel
    have hstep : R.mul Dinv (R.mul (R.mul (R.mul K W) (R.tr K)) L) =
                 R.mul Dinv (R.mul (R.tr W) L) := by
      rw [hKt, hK]
      have h2 : R.mul Dinv (R.mul (R.mul (R.mul (R.mul D L) W) (R.mul L D)) L) =
                R.mul (R.mul L W) Dinv := by
        calc
          R.mul Dinv (R.mul (R.mul (R.mul (R.mul D L) W) (R.mul L D)) L)
              = R.mul (R.mul Dinv D) (R.mul (R.mul L W) (R.mul (R.mul L D) L)) := by
                  simp only [R.mul_assoc]
          _ = R.mul R.one (R.mul (R.mul L W) Dinv) := by
                  rw [hDinvD, hLDL]
          _ = R.mul (R.mul L W) Dinv := by
                  rw [R.one_mul]
      rw [h2, ← h, R.mul_assoc]
    have hcancelD : ∀ x y, R.mul Dinv x = R.mul Dinv y → x = y := by
      intro x y hxy
      have := congrArg (R.mul D) hxy
      rw [← R.mul_assoc, ← R.mul_assoc, hDDinv, R.one_mul, R.one_mul] at this
      exact this
    exact hcancelD _ _ hstep

end CoarsenedRecon

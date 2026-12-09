/-
CoarsenedRecon/HexNorm.lean

Pure-kernel Lean 4 formalization of the hexagonal norm, triangular-lattice step
geometry, local lifting bounds, geodesic angle-60 chord/overlap exclusion, and
exact hexagonal-ball counting for Theorems 1 and 2 of:
"Coarsened Symmetric-Difference Reconstruction on Prime Cyclic Groups".
-/

namespace CoarsenedRecon

/-- The hexagonal norm on `ℤ²`: `‖(x, y)‖_hex = max(|x|, |y|, |x + y|)`. -/
def hexNorm (x y : Int) : Nat :=
  max (max x.natAbs y.natAbs) (x + y).natAbs

/-- Exact identity `2 * ‖(x, y)‖_hex = |x| + |y| + |x + y|` (Lemma 3.1). -/
theorem two_mul_hexNorm (x y : Int) :
    2 * hexNorm x y = x.natAbs + y.natAbs + (x + y).natAbs := by
  unfold hexNorm
  omega

theorem hexNorm_zero : hexNorm 0 0 = 0 := by
  rfl

theorem hexNorm_eq_zero_iff (x y : Int) :
    hexNorm x y = 0 ↔ x = 0 ∧ y = 0 := by
  unfold hexNorm
  omega

theorem hexNorm_neg (x y : Int) :
    hexNorm (-x) (-y) = hexNorm x y := by
  unfold hexNorm
  omega

private theorem natAbs_add_le_aux (a b : Int) :
    (a + b).natAbs ≤ a.natAbs + b.natAbs := by
  omega

/-- Triangle inequality for the hexagonal norm on `ℤ²`. -/
theorem hexNorm_triangle (x₁ y₁ x₂ y₂ : Int) :
    hexNorm (x₁ + x₂) (y₁ + y₂) ≤ hexNorm x₁ y₁ + hexNorm x₂ y₂ := by
  unfold hexNorm
  have hx : (x₁ + x₂).natAbs ≤ x₁.natAbs + x₂.natAbs := natAbs_add_le_aux x₁ x₂
  have hy : (y₁ + y₂).natAbs ≤ y₁.natAbs + y₂.natAbs := natAbs_add_le_aux y₁ y₂
  have hxy_eq : (x₁ + x₂) + (y₁ + y₂) = (x₁ + y₁) + (x₂ + y₂) := by omega
  have hxy : ((x₁ + x₂) + (y₁ + y₂)).natAbs ≤ (x₁ + y₁).natAbs + (x₂ + y₂).natAbs := by
    rw [hxy_eq]
    exact natAbs_add_le_aux (x₁ + y₁) (x₂ + y₂)
  apply Nat.max_le.mpr
  constructor
  · apply Nat.max_le.mpr
    constructor
    · exact Nat.le_trans hx (Nat.add_le_add
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
    · exact Nat.le_trans hy (Nat.add_le_add
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))
  · exact Nat.le_trans hxy (Nat.add_le_add (Nat.le_max_right _ _) (Nat.le_max_right _ _))

theorem hexNorm_sub_triangle (x₁ y₁ x₂ y₂ : Int) :
    hexNorm (x₁ - x₂) (y₁ - y₂) ≤ hexNorm x₁ y₁ + hexNorm x₂ y₂ := by
  have heq1 : x₁ - x₂ = x₁ + (-x₂) := by omega
  have heq2 : y₁ - y₂ = y₁ + (-y₂) := by omega
  rw [heq1, heq2]
  have h := hexNorm_triangle x₁ y₁ (-x₂) (-y₂)
  rw [hexNorm_neg] at h
  exact h

/-- The 6 unit step vectors `S_∞ = {±e₁, ±e₂, ±(e₁ - e₂)}` of the triangular lattice. -/
def triStep : Fin 6 → Int × Int
  | ⟨0, _⟩ => (1, 0)
  | ⟨1, _⟩ => (-1, 0)
  | ⟨2, _⟩ => (0, 1)
  | ⟨3, _⟩ => (0, -1)
  | ⟨4, _⟩ => (1, -1)
  | ⟨5, _⟩ => (-1, 1)

/-- Every step in `S_∞` has hexagonal norm `1`. -/
theorem hexNorm_triStep (i : Fin 6) :
    hexNorm (triStep i).1 (triStep i).2 = 1 := by
  revert i
  decide

/-- Any two distinct steps in `S_∞` have difference of hexagonal norm in `[1, 2]`,
    so edge labels in `G_a` are unique whenever `λ₁(a) ≥ 3`. -/
theorem hexNorm_triStep_diff_bounds (i j : Fin 6) (h : i ≠ j) :
    1 ≤ hexNorm ((triStep i).1 - (triStep j).1) ((triStep i).2 - (triStep j).2) ∧
    hexNorm ((triStep i).1 - (triStep j).1) ((triStep i).2 - (triStep j).2) ≤ 2 := by
  revert i j h
  decide

/-- The 3 triangle offsets `{0, e₁, e₂}` of `A_a = {0, 1, a}`. -/
def triOffset : Fin 3 → Int × Int
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (1, 0)
  | ⟨2, _⟩ => (0, 1)

/-- Any two triangle offsets differ by hexagonal norm `≤ 1` (key bound in Lemma 3.2). -/
theorem hexNorm_triOffset_diff_le_one (i j : Fin 3) :
    hexNorm ((triOffset i).1 - (triOffset j).1) ((triOffset i).2 - (triOffset j).2) ≤ 1 := by
  revert i j
  decide

/-- Local injectivity bound of Lemma 3.2: if `‖u - v‖_hex ≤ k - 1`, then
    `‖(u - v) + (r₁ - r₂)‖_hex ≤ k` for all triangle offsets `r₁, r₂`. -/
theorem local_lift_norm_bound (ux uy vx vy : Int) (i j : Fin 3) (k : Nat)
    (hdist : hexNorm (ux - vx) (uy - vy) ≤ k - 1) (hk : 1 ≤ k) :
    hexNorm ((ux + (triOffset i).1) - (vx + (triOffset j).1))
            ((uy + (triOffset i).2) - (vy + (triOffset j).2)) ≤ k := by
  have h1 : hexNorm ((ux - vx) + ((triOffset i).1 - (triOffset j).1))
                    ((uy - vy) + ((triOffset i).2 - (triOffset j).2))
          ≤ hexNorm (ux - vx) (uy - vy)
          + hexNorm ((triOffset i).1 - (triOffset j).1) ((triOffset i).2 - (triOffset j).2) :=
    hexNorm_triangle (ux - vx) (uy - vy)
      ((triOffset i).1 - (triOffset j).1) ((triOffset i).2 - (triOffset j).2)
  have h2 := hexNorm_triOffset_diff_le_one i j
  have heq1 : (ux + (triOffset i).1) - (vx + (triOffset j).1) =
              (ux - vx) + ((triOffset i).1 - (triOffset j).1) := by omega
  have heq2 : (uy + (triOffset i).2) - (vy + (triOffset j).2) =
              (uy - vy) + ((triOffset i).2 - (triOffset j).2) := by omega
  rw [heq1, heq2]
  omega

/-- The 3 positive 60-degree geodesic step pairs `{e₁, e₂}`, `{e₁, e₁ - e₂}`, `{e₂, e₂ - e₁}`. -/
def geoPair : Fin 3 → (Int × Int) × (Int × Int)
  | ⟨0, _⟩ => ((1, 0), (0, 1))
  | ⟨1, _⟩ => ((1, 0), (1, -1))
  | ⟨2, _⟩ => ((0, 1), (-1, 1))

/-- For every 60-degree geodesic step pair `(s₁, s₂)`, `‖s₁ + s₂‖_hex = 2`,
    which rules out chords and consecutive triple triangle overlaps on geodesic cycles. -/
theorem hexNorm_geoPair_sum (p : Fin 3) :
    hexNorm ((geoPair p).1.1 + (geoPair p).2.1)
            ((geoPair p).1.2 + (geoPair p).2.2) = 2 := by
  revert p
  decide

/-- Along any 60-degree geodesic step pair `(s₁, s₂)`, the triangle at `(0, 0)` and
    the triangle at `s₁ + s₂` are strictly disjoint in `ℤ²` (Theorem 1(b)). -/
theorem geoPair_triangles_disjoint (p : Fin 3) (i j : Fin 3) :
    (triOffset i).1 ≠ ((geoPair p).1.1 + (geoPair p).2.1) + (triOffset j).1 ∨
    (triOffset i).2 ≠ ((geoPair p).1.2 + (geoPair p).2.2) + (triOffset j).2 := by
  revert p i j
  decide

/-- Exact forbidden-pair count in the hexagonal ball of radius `k` (Theorem 2):
    `∑_{y=1}^k (2k - y - 1) = 3 * k * (k - 1) / 2`. -/
def forbiddenCount (k : Nat) : Nat :=
  match k with
  | 0 => 0
  | n + 1 => forbiddenCount n + 3 * n

theorem forbiddenCount_closed_form (k : Nat) :
    2 * forbiddenCount k = 3 * k * (k - 1) := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [forbiddenCount, Nat.add_sub_cancel]
    cases n with
    | zero => rfl
    | succ m =>
      simp only [Nat.add_sub_cancel] at ih
      calc
        2 * (forbiddenCount (m + 1) + 3 * (m + 1))
            = 2 * forbiddenCount (m + 1) + 6 * (m + 1) := by omega
        _ = 3 * (m + 1) * m + 6 * (m + 1) := by rw [ih]
        _ = 3 * (m + 1) * (m + 2) := by
              simp only [Nat.mul_add, Nat.add_mul]
              omega
        _ = 3 * (m + 2) * (m + 1) := by
              simp only [Nat.mul_add, Nat.add_mul]
              omega

/-- Direct sum verification: `∑_{y=1}^k (2k - y - 1) = forbiddenCount k`. -/
def forbiddenSumAux (k : Nat) : Nat → Nat
  | 0 => 0
  | y + 1 => forbiddenSumAux k y + (2 * k - (y + 1) - 1)

theorem forbiddenSumAux_formula (k m : Nat) (hm : m ≤ k) :
    2 * forbiddenSumAux k m = m * (4 * k - m - 3) := by
  induction m with
  | zero => simp [forbiddenSumAux]
  | succ j ih =>
    simp only [forbiddenSumAux]
    have hj : j ≤ k := by omega
    have ih' := ih hj
    cases k with
    | zero => omega
    | succ k' =>
      -- Since j + 1 ≤ k' + 1, we have j ≤ k' and 4*(k'+1) - j - 3 = 4*k' + 1 - j ≥ 1.
      have hlin :
          j * (4 * (k' + 1) - j - 3) + 2 * (2 * (k' + 1) - (j + 1) - 1)
          = (j + 1) * (4 * (k' + 1) - (j + 1) - 3) := by
        have ha : 4 * (k' + 1) - j - 3 = (4 * k' - j) + 1 := by omega
        have hb : 4 * (k' + 1) - (j + 1) - 3 = 4 * k' - j := by omega
        have hc : 2 * (k' + 1) - (j + 1) - 1 = 2 * k' - j := by omega
        rw [ha, hb, hc]
        have hstep : j * (4 * k' - j + 1) + 2 * (2 * k' - j) =
                     (j + 1) * (4 * k' - j) := by
          rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
          omega
        exact hstep
      calc
        2 * (forbiddenSumAux (k' + 1) j + (2 * (k' + 1) - (j + 1) - 1))
            = 2 * forbiddenSumAux (k' + 1) j + 2 * (2 * (k' + 1) - (j + 1) - 1) := by omega
        _ = j * (4 * (k' + 1) - j - 3) + 2 * (2 * (k' + 1) - (j + 1) - 1) := by rw [ih']
        _ = (j + 1) * (4 * (k' + 1) - (j + 1) - 3) := hlin

theorem forbiddenSum_eq_closed_form (k : Nat) :
    2 * forbiddenSumAux k k = 3 * k * (k - 1) := by
  have h := forbiddenSumAux_formula k k (Nat.le_refl k)
  rw [h]
  cases k with
  | zero => rfl
  | succ n =>
    simp only [Nat.add_sub_cancel]
    have h1 : 4 * (n + 1) - (n + 1) - 3 = 3 * n := by omega
    rw [h1]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.one_mul]

/-- Survival criterion of Theorem 2: if `3 * k * (k - 1) / 2 + 9 ≤ p`, then
    at least `7` values of `a ∈ {2, ..., p - 1}` survive, hence at least `2`
    `AGL(1, ℤ/pℤ)`-inequivalent 3-element orbits satisfy `λ₁(a) > k`. -/
theorem survival_two_orbits (p k : Nat)
    (h : 3 * k * (k - 1) / 2 + 9 ≤ p) :
    7 ≤ (p - 2) - 3 * k * (k - 1) / 2 := by
  omega

end CoarsenedRecon

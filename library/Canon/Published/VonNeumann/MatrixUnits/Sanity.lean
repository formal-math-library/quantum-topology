/-
Tests for systems of matrix units.
-/
import Canon.Published.VonNeumann.Amplification
import Canon.Published.VonNeumann.MatrixUnits

/-!
# Tests for systems of matrix units

* the operators that move one copy of `H` to another in `ℓ²(ι, H)` form a system of matrix units,
  for every index set, and for `H = ℂ` these are the matrices with a single entry `1`;
* with the units off the diagonal replaced by zero they form no system, as the products are wrong;
  rescaled, they multiply like matrix units and have the same diagonal, but their adjoints are wrong;
* for finitely many units the last condition says that the diagonal units sum to `1`, so that a
  single operator is a system only if it is the identity;
* the diagonal units are projections, and so are sums of them;
* isometries `s i` with orthogonal ranges that sum to the identity, as in a Cuntz algebra, give the
  system `s i * star (s j)`.
-/

namespace Published.VonNeumann.MatrixUnitsSanity

variable {ι H : Type*} [DecidableEq ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- The operators that move one copy of `H` to another in `ℓ²(ι, H)` form a system of matrix
units. -/
theorem isMatrixUnits_matrixUnit :
    IsMatrixUnits (matrixUnit : ι → ι → lp (fun _ : ι => H) 2 →L[ℂ] lp (fun _ : ι => H) 2) := by
  refine ⟨fun i j k l => ?_, fun i j => ?_, fun ξ => lp.hasSum_single (by simp) ξ⟩
  · ext ξ m
    split_ifs with hjk
    · subst hjk
      simp
    · simp [hjk]
  · rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro ξ η
    simp [lp.inner_single_left, lp.inner_single_right]

/-- The diagonal matrix units alone, with zero off the diagonal, form no system. -/
theorem not_isMatrixUnits_onlyDiagonal : ¬ IsMatrixUnits (fun i j : Fin 2 =>
    if i = j then matrixUnit i j else (0 : lp (fun _ : Fin 2 => ℂ) 2 →L[ℂ] _)) := by
  intro h
  have h₁ := h.mul_eq 0 1 1 0
  have h₂ := congrArg (fun T => entry T 0 0 1) h₁
  simp [entry_apply] at h₂

/-- The matrix units of two copies of `ℂ`, with `e 0 1` halved and `e 1 0` doubled, multiply like
matrix units. -/
theorem rescaled_mul (i j k l : Fin 2) :
    ((![1, 2] i : ℂ) / ![1, 2] j) • matrixUnit i j * ((![1, 2] k : ℂ) / ![1, 2] l) • matrixUnit k l =
      if j = k then ((![1, 2] i : ℂ) / ![1, 2] l) •
        (matrixUnit i l : lp (fun _ : Fin 2 => ℂ) 2 →L[ℂ] _) else 0 := by
  rw [smul_mul_smul_comm, isMatrixUnits_matrixUnit.mul_eq]
  split_ifs with hjk
  · subst hjk
    have hj : (![1, 2] j : ℂ) ≠ 0 := by fin_cases j <;> simp
    rw [div_mul_div_cancel₀ hj]
  · exact smul_zero _

/-- The rescaled units form no system of matrix units. -/
theorem not_isMatrixUnits_rescaled : ¬ IsMatrixUnits (fun i j : Fin 2 =>
    ((![1, 2] i : ℂ) / ![1, 2] j) • (matrixUnit i j : lp (fun _ : Fin 2 => ℂ) 2 →L[ℂ] _)) := by
  intro h
  have h₁ := h.star_eq 1 0
  simp only [star_smul, isMatrixUnits_matrixUnit.star_eq] at h₁
  have h₂ := congrArg (fun T => entry T 0 1 1) h₁
  simp [entry_apply] at h₂
  norm_num at h₂

/-- For finitely many units the sum of the diagonal units is `1`. -/
theorem sum_diag [Fintype ι] {e : ι → ι → H →L[ℂ] H} (he : IsMatrixUnits e) : ∑ i, e i i = 1 := by
  ext ξ
  rw [sum_apply]
  exact (hasSum_fintype _).unique (he.hasSum_diag ξ)

/-- A single operator is a system of matrix units only if it is the identity. -/
theorem eq_one_of_unique [Unique ι] {e : ι → ι → H →L[ℂ] H} (he : IsMatrixUnits e) (i j : ι) :
    e i j = 1 := by
  rw [Subsingleton.elim i default, Subsingleton.elim j default, ← sum_diag he]
  exact (Fintype.sum_unique _).symm

/-- The diagonal units are projections. -/
theorem isStarProjection_diag {e : ι → ι → H →L[ℂ] H} (he : IsMatrixUnits e) (i : ι) :
    IsStarProjection (e i i) :=
  ⟨(he.mul_eq i i i i).trans (if_pos rfl), he.star_eq i i⟩

/-- Isometries with `star (s i) * s j = δ i j` whose ranges sum to the identity give the matrix units
`s i * star (s j)`. -/
theorem isMatrixUnits_of_isometries [Fintype ι] {s : ι → H →L[ℂ] H}
    (h : ∀ i j, star (s i) * s j = if i = j then 1 else 0) (h₁ : ∑ i, s i * star (s i) = 1) :
    IsMatrixUnits (fun i j => s i * star (s j)) := by
  refine ⟨fun i j k l => ?_, fun i j => ?_, fun ξ => ?_⟩
  · rw [mul_assoc, ← mul_assoc (star (s j)), h]
    split_ifs <;> simp
  · simp
  · have h₂ := hasSum_fintype fun i => (s i * star (s i)) ξ
    rwa [← sum_apply, h₁] at h₂

end Published.VonNeumann.MatrixUnitsSanity

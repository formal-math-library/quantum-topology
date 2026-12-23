import Canon.Lemmas.Hyperbolic.ParabolicPair

/-!
# The matrices of a twist knot

Two parabolic matrices `X` and `Y` generate the image of the group of the twist knot with `q` full
twists, if the power `C ^ q` of their commutator conjugates `X` to `X Y X⁻¹`.  With
`Y = !![1, 0; s - s⁻¹, 1]` this is the equation `s ^ (-4 q) = -s (s - 1) / (s + 1)`.

## Main results

* `KashaevVolumeConjecture.TwistKnots.zpow_shape_eq`: the equation follows from the relation.
* `KashaevVolumeConjecture.TwistKnots.commutatorMatrix_zpow_eq`: the relation follows from it.
-/

noncomputable section

open Matrix Hyperbolic
open scoped MatrixGroups

namespace KashaevVolumeConjecture.TwistKnots

variable {s t : ℂ} {N : SL(2, ℂ)} {q : ℤ}

variable (t) in
/-- The commutator of the parabolic matrices that fix `0` and `∞`. -/
def commutatorMatrix : SL(2, ℂ) :=
  parabolicMatrix 0 t * translationMatrix 1 * (parabolicMatrix 0 t)⁻¹ * (translationMatrix 1)⁻¹

/-- The entries of the commutator. -/
theorem coe_commutatorMatrix (t : ℂ) :
    (commutatorMatrix t : Matrix (Fin 2) (Fin 2) ℂ) = !![1 - t, t; -t ^ 2, t ^ 2 + t + 1] := by
  rw [commutatorMatrix, parabolicMatrix_inv, translationMatrix_inv]
  simp only [SpecialLinearGroup.coe_mul, parabolicMatrix_zero_left_coe]
  show (!![1, 0; t, 1] * !![1, 1; 0, 1] * !![1, 0; -t, 1] * !![1, -1; 0, 1] :
    Matrix (Fin 2) (Fin 2) ℂ) = _
  simp only [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- An eigenvector of a matrix is an eigenvector of its powers. -/
theorem zpow_mulVec {A : SL(2, ℂ)} {v : Fin 2 → ℂ} {μ : ℂ} (hμ : μ ≠ 0) (h : A.1 *ᵥ v = μ • v)
    (n : ℤ) : (A ^ n).1 *ᵥ v = μ ^ n • v := by
  have hinv : A⁻¹.1 *ᵥ v = μ⁻¹ • v := by
    rw [eq_inv_smul_iff₀ hμ, ← mulVec_smul, ← h, mulVec_mulVec, ← SpecialLinearGroup.coe_mul,
      inv_mul_cancel, SpecialLinearGroup.coe_one, one_mulVec]
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, SpecialLinearGroup.coe_mul, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul,
      zpow_add_one₀ hμ, mul_comm]
  | pred k ih =>
    rw [zpow_sub_one, SpecialLinearGroup.coe_mul, ← mulVec_mulVec, hinv, mulVec_smul, ih, smul_smul,
      zpow_sub_one₀ hμ, mul_comm]

/-- The first eigenvector of the commutator. -/
theorem commutatorMatrix_mulVec (hs : s ≠ 0) :
    (commutatorMatrix (s - s⁻¹)).1 *ᵥ ![s, s - 1] = (s ^ 2)⁻¹ • ![s, s - 1] := by
  rw [coe_commutatorMatrix]
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp <;> ring

/-- The second eigenvector of the commutator. -/
theorem commutatorMatrix_mulVec' (hs : s ≠ 0) :
    (commutatorMatrix (s - s⁻¹)).1 *ᵥ ![1, s + 1] = s ^ 2 • ![1, s + 1] := by
  rw [coe_commutatorMatrix]
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp <;> ring

/-- The commutator is loxodromic if the shape is not a fourth root of unity. -/
theorem trace_commutatorMatrix_sq_ne (hs : s ≠ 0) (hs' : s ^ 4 ≠ 1) :
    (commutatorMatrix (s - s⁻¹)).1.trace ^ 2 ≠ 4 := by
  rw [coe_commutatorMatrix, trace_fin_two_of]
  intro h
  have h1 : (s ^ 4 - 1) ^ 2 = 0 := by
    field_simp at h
    linear_combination h
  exact hs' (sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1))

/-- A matrix that commutes with the commutator and conjugates `X` to `X Y X⁻¹`. -/
theorem exists_eq_of_relation (ht : t ≠ 0) (hN : Commute (commutatorMatrix t) N)
    (h : N * translationMatrix 1 * N⁻¹ =
      translationMatrix 1 * parabolicMatrix 0 t * (translationMatrix 1)⁻¹) :
    ∃ b : ℂ, b ^ 2 * t = -1 ∧ N.1 = !![-t * b, b; -t * b, 2 * b] := by
  have h1 := congrArg Subtype.val hN.eq
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, coe_commutatorMatrix] at h1
  rw [mul_inv_eq_iff_eq_mul, translationMatrix_inv] at h
  have h2 := congrArg Subtype.val h
  simp only [SpecialLinearGroup.coe_mul, parabolicMatrix_zero_left_coe] at h2
  change N.1 * !![1, 1; 0, 1] = !![1, 1; 0, 1] * !![1, 0; t, 1] * !![1, -1; 0, 1] * N.1 at h2
  have hdet := N.2
  rw [det_fin_two] at hdet
  have e1 := congrFun (congrFun h1 0) 0
  have e2 := congrFun (congrFun h2 0) 0
  have e3 := congrFun (congrFun h2 0) 1
  simp [mul_apply, Fin.sum_univ_two] at e1 e2 e3
  have e4 : N.1 1 0 = N.1 0 0 := mul_left_cancel₀ ht (by linear_combination e2)
  have e5 : N.1 0 0 = -t * N.1 0 1 := mul_left_cancel₀ ht (by linear_combination e1 - t * e4)
  have e6 : N.1 1 1 = 2 * N.1 0 1 := mul_left_cancel₀ ht (by linear_combination e3 - e5)
  refine ⟨N.1 0 1, ?_, ?_⟩
  · rw [e6, e4, e5] at hdet
    linear_combination -hdet
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [e4, e5, e6]

/-- Matrices that agree on two independent vectors are equal. -/
theorem eq_of_mulVec_eq {A B : Matrix (Fin 2) (Fin 2) ℂ} {v w : Fin 2 → ℂ}
    (h : v 0 * w 1 - v 1 * w 0 ≠ 0) (hv : A *ᵥ v = B *ᵥ v) (hw : A *ᵥ w = B *ᵥ w) : A = B := by
  ext i j
  have e1 := congrFun hv i
  have e2 := congrFun hw i
  simp only [mulVec, dotProduct, Fin.sum_univ_two] at e1 e2
  refine mul_left_cancel₀ h ?_
  fin_cases j
  · show _ * A i 0 = _ * B i 0
    linear_combination w 1 * e1 - v 1 * e2
  · show _ * A i 1 = _ * B i 1
    linear_combination v 0 * e2 - w 0 * e1

/-- The power of the shape in terms of the eigenvalue. -/
theorem zpow_neg_four_mul (hs : s ≠ 0) (q : ℤ) :
    s ^ (-4 * q) = ((s ^ 2) ^ q)⁻¹ * ((s ^ 2) ^ q)⁻¹ := by
  rw [← zpow_natCast, ← zpow_mul, ← zpow_neg, ← zpow_add₀ hs]
  congr 1
  push_cast
  ring

/-- **The equation of the shape follows from the relation.** -/
theorem zpow_shape_eq (hs : s ≠ 0) (hs' : s + 1 ≠ 0) {b : ℂ}
    (h : (commutatorMatrix (s - s⁻¹) ^ q).1 =
      !![-(s - s⁻¹) * b, b; -(s - s⁻¹) * b, 2 * b]) :
    s ^ (-4 * q) = -s * (s - 1) / (s + 1) := by
  have h1 := zpow_mulVec (inv_ne_zero (pow_ne_zero 2 hs)) (commutatorMatrix_mulVec hs) q
  have h2 := zpow_mulVec (pow_ne_zero 2 hs) (commutatorMatrix_mulVec' hs) q
  rw [h] at h1 h2
  have e1 := congrFun h1 0
  have e2 := congrFun h2 0
  simp only [mulVec, dotProduct, Fin.sum_univ_two, inv_zpow, Pi.smul_apply, of_apply, cons_val_zero,
    cons_val_one, cons_val_fin_one, cons_val', smul_eq_mul, mul_one] at e1 e2
  have h0 : (s ^ 2) ^ q ≠ 0 := zpow_ne_zero _ (pow_ne_zero 2 hs)
  have e3 : ((s ^ 2) ^ q)⁻¹ = b * (1 - s) := mul_right_cancel₀ hs (by
    rw [← e1]
    linear_combination b * mul_inv_cancel₀ hs)
  have e4 : b * (s + 1) = (s ^ 2) ^ q * s := by
    rw [← e2]
    linear_combination -b * mul_inv_cancel₀ hs
  rw [zpow_neg_four_mul hs, eq_div_iff hs', mul_assoc, inv_mul_eq_iff_eq_mul₀ h0, e3]
  linear_combination (1 - s) * e4

/-- The relation does not hold if the commutator is parabolic. -/
theorem sq_add_one_ne_zero_of_zpow_eq {b : ℂ} (h : (commutatorMatrix (s - s⁻¹) ^ q).1 =
    !![-(s - s⁻¹) * b, b; -(s - s⁻¹) * b, 2 * b]) : s ^ 2 + 1 ≠ 0 := by
  intro hs
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  have ht : s - s⁻¹ = 2 * s := by
    field_simp
    linear_combination -hs
  rw [ht] at h
  have hC : commutatorMatrix (2 * s) = -parabolicMatrix ((1 - s) / 2) (-4) := by
    refine Subtype.ext ?_
    rw [coe_commutatorMatrix]
    obtain ⟨h00, h01, h10, h11⟩ := parabolicMatrix_apply ((1 - s) / 2) (-4)
    ext i j
    fin_cases i <;> fin_cases j
    · show 1 - 2 * s = -parabolicMatrix ((1 - s) / 2) (-4) 0 0
      rw [h00]
      ring
    · show 2 * s = -parabolicMatrix ((1 - s) / 2) (-4) 0 1
      rw [h01]
      linear_combination hs
    · show -(2 * s) ^ 2 = -parabolicMatrix ((1 - s) / 2) (-4) 1 0
      rw [h10]
      linear_combination -4 * hs
    · show (2 * s) ^ 2 + 2 * s + 1 = -parabolicMatrix ((1 - s) / 2) (-4) 1 1
      rw [h11]
      linear_combination 4 * hs
  obtain ⟨h00, -, h10, -⟩ := parabolicMatrix_apply ((1 - s) / 2) (q * -4)
  have h1 : 1 + 2 * (q : ℂ) = -(2 * q) * s := by
    have h2 := Hyperbolic.coe_eq_or_eq_neg_of_moebius_eq
      (A := commutatorMatrix (2 * s) ^ q) (B := parabolicMatrix ((1 - s) / 2) (q * -4)) (by
        rw [map_zpow, hC, moebius_neg_matrix, ← map_zpow, parabolicMatrix_zpow])
    have h3 : parabolicMatrix ((1 - s) / 2) (q * -4) 0 0 =
        parabolicMatrix ((1 - s) / 2) (q * -4) 1 0 := by
      rw [h] at h2
      rcases h2 with h2 | h2
      · exact (congrFun (congrFun h2 0) 0).symm.trans (congrFun (congrFun h2 1) 0)
      · exact neg_injective ((congrFun (congrFun h2 0) 0).symm.trans (congrFun (congrFun h2 1) 0))
    rw [h00, h10] at h3
    linear_combination h3
  have h2 : ((1 + 2 * q) ^ 2 + (2 * q) ^ 2 : ℤ) = 0 := by
    have h3 : ((1 + 2 * q) ^ 2 + (2 * q) ^ 2 : ℂ) = 0 := by
      rw [h1]
      linear_combination 4 * (q : ℂ) ^ 2 * hs
    exact_mod_cast h3
  nlinarith [sq_nonneg (1 + 2 * q), sq_nonneg (2 * q)]

/-- **The relation follows from the equation of the shape.** -/
theorem commutatorMatrix_zpow_eq (hs : s ≠ 0) (hs' : s + 1 ≠ 0) (hs'' : s ^ 2 + 1 ≠ 0)
    (h : s ^ (-4 * q) = -s * (s - 1) / (s + 1)) :
    ∃ b : ℂ, (commutatorMatrix (s - s⁻¹) ^ q).1 =
      !![-(s - s⁻¹) * b, b; -(s - s⁻¹) * b, 2 * b] := by
  have h1 := zpow_mulVec (inv_ne_zero (pow_ne_zero 2 hs)) (commutatorMatrix_mulVec hs) q
  have h2 := zpow_mulVec (pow_ne_zero 2 hs) (commutatorMatrix_mulVec' hs) q
  have h0 : (s ^ 2) ^ q ≠ 0 := zpow_ne_zero _ (pow_ne_zero 2 hs)
  rw [zpow_neg_four_mul hs, eq_div_iff hs', mul_assoc, inv_mul_eq_iff_eq_mul₀ h0,
    inv_mul_eq_iff_eq_mul₀ h0] at h
  refine ⟨(s ^ 2) ^ q * s / (s + 1), eq_of_mulVec_eq (v := ![s, s - 1]) (w := ![1, s + 1]) ?_ ?_ ?_⟩
  · simpa using fun h3 => hs'' (by linear_combination h3)
  · rw [h1, inv_zpow]
    ext i
    fin_cases i
    · simp [mulVec, dotProduct, Fin.sum_univ_two]
      field_simp
      linear_combination h
    · simp [mulVec, dotProduct, Fin.sum_univ_two]
      field_simp
      linear_combination (s - 1) * h
  · rw [h2]
    ext i
    fin_cases i
    · simp [mulVec, dotProduct, Fin.sum_univ_two]
      field_simp
      ring
    · simp [mulVec, dotProduct, Fin.sum_univ_two]
      field_simp
      ring

/-- Matrices of this form conjugate `X` to `X Y X⁻¹`. -/
theorem mul_translationMatrix_mul_inv {b : ℂ} (h : N.1 = !![-t * b, b; -t * b, 2 * b]) :
    N * translationMatrix 1 * N⁻¹ =
      translationMatrix 1 * parabolicMatrix 0 t * (translationMatrix 1)⁻¹ := by
  rw [mul_inv_eq_iff_eq_mul, translationMatrix_inv]
  refine Subtype.ext ?_
  simp only [SpecialLinearGroup.coe_mul, parabolicMatrix_zero_left_coe, h]
  show !![-t * b, b; -t * b, 2 * b] * !![1, 1; 0, 1] =
    !![1, 1; 0, 1] * !![1, 0; t, 1] * !![1, -1; 0, 1] * !![-t * b, b; -t * b, 2 * b]
  simp only [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

end KashaevVolumeConjecture.TwistKnots

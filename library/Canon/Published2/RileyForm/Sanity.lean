/-
Tests for `Canon.Published2.RileyForm`: Riley's normal form.
-/
import Canon.Published2.RileyForm
import Canon.Published2.RileyGroup
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.LinearCombination

/-!
# Tests for Riley's normal form

* Two matrices of `SL(2)` over a field with the eigenvalue `m` of the first and `m⁻¹` of the second
  and with equal traces are conjugate to a pair in normal form if they have no common eigenvector
  (`exists_conj`), and the parameter of the normal form is unique (`parameter_unique`).
* The pair satisfies the braid relation `a b a = b a b`, which presents the group of the trefoil,
  for exactly one value of the parameter (`trefoil_iff`).
* For `m = 1` one gets the matrices of Riley's group of the figure-eight knot (`eq_rileyGroup`).
-/

namespace Published2.RileyForm.Sanity

open Matrix
open scoped MatrixGroups

variable {R : Type*} [CommRing R]

/-- The entries of the first matrix. -/
theorem coe_firstMeridian (m : Rˣ) :
    (firstMeridian m : Matrix (Fin 2) (Fin 2) R) = !![↑m, 1; 0, ↑m⁻¹] := rfl

/-- The entries of the second matrix. -/
theorem coe_secondMeridian (m : Rˣ) (u : R) :
    (secondMeridian m u : Matrix (Fin 2) (Fin 2) R) = !![↑m, 0; u, ↑m⁻¹] := rfl

/-- Both matrices have the trace `m + m⁻¹`: the images of conjugate elements have equal traces. -/
theorem trace_eq (m : Rˣ) (u : R) :
    Matrix.trace (firstMeridian m : Matrix (Fin 2) (Fin 2) R) = m + ↑m⁻¹ ∧
      Matrix.trace (secondMeridian m u : Matrix (Fin 2) (Fin 2) R) = m + ↑m⁻¹ := by
  simp [coe_firstMeridian, coe_secondMeridian, trace_fin_two_of]

/-- The trace of the first matrix times the inverse of the second is `2 - u`. -/
theorem trace_mul_inv (m : Rˣ) (u : R) :
    Matrix.trace ((firstMeridian m * (secondMeridian m u)⁻¹ : SL(2, R)) :
      Matrix (Fin 2) (Fin 2) R) = 2 - u := by
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, coe_firstMeridian, coe_secondMeridian,
    adjugate_fin_two_of, mul_fin_two, trace_fin_two_of]
  simp only [Units.mul_inv, Units.inv_mul]
  ring

/-- The trace of the commutator of the two matrices: over a field they have a common eigenvector
exactly if it is `2`, that is for `u = 0` and for `u = 2 - m² - m⁻²`. -/
theorem trace_commutator (m : Rˣ) (u : R) :
    Matrix.trace ((firstMeridian m * secondMeridian m u * (firstMeridian m)⁻¹ *
      (secondMeridian m u)⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
        2 + u * (u - (2 - m ^ 2 - ↑m⁻¹ ^ 2)) := by
  have h : (m : R) * ↑m⁻¹ = 1 := m.mul_inv
  simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, coe_firstMeridian,
    coe_secondMeridian, adjugate_fin_two_of, mul_fin_two, trace_fin_two_of]
  generalize (m : R) = x at h ⊢
  generalize ((m⁻¹ : Rˣ) : R) = y at h ⊢
  linear_combination (2 * (x * y + 1) - 2 * u) * h

/-- The two matrices satisfy the relation `a b a = b a b` of the group of the trefoil exactly for
the parameter `1 - m² - m⁻²`. -/
theorem trefoil_iff (m : Rˣ) (u : R) :
    firstMeridian m * secondMeridian m u * firstMeridian m =
        secondMeridian m u * firstMeridian m * secondMeridian m u ↔ u = 1 - m ^ 2 - ↑m⁻¹ ^ 2 := by
  have h : (m : R) * ↑m⁻¹ = 1 := m.mul_inv
  simp only [SpecialLinearGroup.ext_iff, SpecialLinearGroup.coe_mul, coe_firstMeridian,
    coe_secondMeridian, mul_fin_two, Fin.forall_fin_two]
  generalize (m : R) = x at h ⊢
  generalize ((m⁻¹ : Rˣ) : R) = y at h ⊢
  simp only [of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one]
  constructor
  · intro h'
    linear_combination h'.1.2 + h
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · ring
    · linear_combination -h
    · linear_combination (1 - x ^ 2 - y ^ 2) * h
    · ring

/-- For the eigenvalue `1` and the parameter `-σ` these are the two parabolic matrices of Riley's
group of the figure-eight knot. -/
theorem eq_rileyGroup (σ : ℂ) :
    firstMeridian (1 : ℂˣ) = RileyGroup.meridian ∧
      secondMeridian (1 : ℂˣ) (-σ) = RileyGroup.secondMeridian σ := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [coe_firstMeridian, coe_secondMeridian, RileyGroup.meridian, RileyGroup.secondMeridian]

section Field

variable {K : Type*} [Field K]

/-- **Normal form.** Let `A` and `B` be matrices of determinant one over a field, with equal traces,
let `m` be an eigenvalue of `A`, and let `A` and `B` have no common eigenvector over the field. Then
`A` and `B` are simultaneously conjugate to a pair in Riley's normal form. -/
theorem exists_conj (A B : SL(2, K)) (m : Kˣ)
    (hA : Matrix.trace (A : Matrix (Fin 2) (Fin 2) K) = m + ↑m⁻¹)
    (hB : Matrix.trace (B : Matrix (Fin 2) (Fin 2) K) = m + ↑m⁻¹)
    (h : ¬∃ v : Fin 2 → K, v ≠ 0 ∧ (∃ a : K, A *ᵥ v = a • v) ∧ ∃ b : K, B *ᵥ v = b • v) :
    ∃ (P : GL (Fin 2) K) (u : K), (P : Matrix (Fin 2) (Fin 2) K) * firstMeridian m = A * P ∧
      (P : Matrix (Fin 2) (Fin 2) K) * secondMeridian m u = B * P := by
  have hm : (m : K) * ↑m⁻¹ = 1 := m.mul_inv
  obtain ⟨A, hdA⟩ := A
  obtain ⟨B, hdB⟩ := B
  simp only at hA hB h ⊢
  have htA := hA
  have htB := hB
  rw [trace_fin_two] at htA htB
  rw [det_fin_two] at hdA hdB
  -- an eigenvector `v` of `B` for the eigenvalue `m⁻¹`
  obtain ⟨v, hv, hBv⟩ : ∃ v ≠ 0, (B - (↑m⁻¹ : K) • (1 : Matrix (Fin 2) (Fin 2) K)) *ᵥ v = 0 := by
    rw [exists_mulVec_eq_zero_iff, det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, one_apply_ne, ne_eq, zero_ne_one,
      one_ne_zero, not_false_eq_true, smul_eq_mul]
    linear_combination hdB - (↑m⁻¹ : K) * htB - hm
  replace hBv : B *ᵥ v = (↑m⁻¹ : K) • v := by
    rwa [sub_mulVec, sub_eq_zero, smul_mulVec, one_mulVec] at hBv
  -- the eigenvector `w = A v - m⁻¹ v` of `A` for the eigenvalue `m`
  set w : Fin 2 → K := A *ᵥ v - (↑m⁻¹ : K) • v with hwdef
  have hAv : A *ᵥ v = w + (↑m⁻¹ : K) • v := by rw [hwdef, sub_add_cancel]
  have hAw : A *ᵥ w = (m : K) • w := by
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, hwdef, mulVec_eq_sum, Fin.sum_univ_two, Pi.sub_apply,
        Pi.add_apply, Pi.smul_apply, transpose_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op]
    · linear_combination (v 0 * A 0 0 + v 1 * A 0 1) * htA - v 0 * hdA + v 0 * hm
    · linear_combination (v 0 * A 1 0 + v 1 * A 1 1) * htA - v 1 * hdA + v 1 * hm
  have hmul (z : Fin 2 → K) : !![w 0, v 0; w 1, v 1] *ᵥ z = z 0 • w + z 1 • v := by
    ext i
    fin_cases i <;> simp [mulVec_eq_sum, Fin.sum_univ_two]
  have hdet : (!![w 0, v 0; w 1, v 1]).det ≠ 0 := by
    intro h0
    obtain ⟨z, hz, hz'⟩ := exists_mulVec_eq_zero_iff.2 h0
    rw [hmul] at hz'
    by_cases h1 : z 0 = 0
    · rw [h1, zero_smul, zero_add, smul_eq_zero, or_iff_left hv] at hz'
      exact hz (by ext i; fin_cases i <;> assumption)
    · refine h ⟨v, hv, ⟨↑m⁻¹ - z 1 / z 0, ?_⟩, _, hBv⟩
      have : w = -(z 1 / z 0) • v := by
        rw [neg_smul, ← sub_eq_zero, sub_neg_eq_add]
        have := congrArg ((z 0)⁻¹ • ·) hz'
        simpa [smul_smul, h1, div_eq_inv_mul] using this
      rw [hAv, this, ← add_smul, neg_add_eq_sub]
  set P : GL (Fin 2) K := GeneralLinearGroup.mkOfDetNeZero _ hdet
  have hP : (P : Matrix (Fin 2) (Fin 2) K) = !![w 0, v 0; w 1, v 1] := rfl
  -- a matrix `C` in the basis `w`, `v`
  have key (C : Matrix (Fin 2) (Fin 2) K) {a b c d : K} (h1 : C *ᵥ w = a • w + c • v)
      (h2 : C *ᵥ v = b • w + d • v) : (P : Matrix (Fin 2) (Fin 2) K) * !![a, b; c, d] = C * P := by
    replace h1 := congrFun h1
    replace h2 := congrFun h2
    simp only [mulVec_eq_sum, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, transpose_apply,
      smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at h1 h2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hP, mul_apply, Fin.sum_univ_two]
    · linear_combination -h1 0
    · linear_combination -h2 0
    · linear_combination -h1 1
    · linear_combination -h2 1
  -- the vector `B w` is a combination of `w` and `v`
  obtain ⟨z, hz⟩ : ∃ z : Fin 2 → K, B *ᵥ w = z 0 • w + z 1 • v :=
    ⟨(P⁻¹ : GL (Fin 2) K) *ᵥ (B *ᵥ w), by
      rw [← hmul, ← hP, mulVec_mulVec, Units.mul_inv, one_mulVec]⟩
  have hB' := key B (a := z 0) (b := 0) (c := z 1) (d := ↑m⁻¹) hz (by rw [hBv, zero_smul, zero_add])
  have hz0 : z 0 = m := by
    have h1 : (P : Matrix (Fin 2) (Fin 2) K) * !![z 0, 0; z 1, ↑m⁻¹] * (P⁻¹ : GL (Fin 2) K) =
        B := by
      rw [hB', mul_assoc, Units.mul_inv, mul_one]
    rw [← h1, trace_units_conj, trace_fin_two_of] at hB
    exact add_right_cancel hB
  refine ⟨P, z 1, ?_, ?_⟩
  · rw [coe_firstMeridian]
    exact key A (by rw [hAw, zero_smul, add_zero]) (by rw [hAv, one_smul])
  · rw [coe_secondMeridian, ← hz0]
    exact hB'

/-- The parameter of the normal form is determined by the pair of matrices up to conjugation. -/
theorem parameter_unique {m : Kˣ} {u u' : K} (P : GL (Fin 2) K)
    (hA : (P : Matrix (Fin 2) (Fin 2) K) * firstMeridian m = firstMeridian m * P)
    (hB : (P : Matrix (Fin 2) (Fin 2) K) * secondMeridian m u = secondMeridian m u' * P) :
    u = u' := by
  have h : (firstMeridian m : Matrix (Fin 2) (Fin 2) K) * secondMeridian m u' =
      P * ((firstMeridian m : Matrix (Fin 2) (Fin 2) K) * secondMeridian m u) *
        (P⁻¹ : GL (Fin 2) K) := by
    rw [← mul_assoc, hA, mul_assoc _ (P : Matrix (Fin 2) (Fin 2) K), hB, mul_assoc, mul_assoc,
      Units.mul_inv, mul_one]
  have h' := congrArg Matrix.trace h
  rw [trace_units_conj] at h'
  simpa [coe_firstMeridian, coe_secondMeridian, mul_fin_two, trace_fin_two_of] using h'.symm

end Field

end Published2.RileyForm.Sanity

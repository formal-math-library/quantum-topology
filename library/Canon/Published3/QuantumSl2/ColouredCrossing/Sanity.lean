import Canon.Lemmas.QuantumSl2.BraidImage
import Canon.Published3.QuantumSl2.ColouredCrossing
import Mathlib

/-!
# Tests for the map of a crossing of two coloured strands

* Two opposite crossings one above the other cancel: the second Reidemeister move.
* On modules on which the R-matrix is defined the maps are maps of modules over quantum `sl₂`.
* For two strands coloured by the two-dimensional module: the values on the basis, and the skein
  relation `s c₊ - s⁻¹ c₋ = q - q⁻¹`.
* At `s = 1` every crossing is the flip of the two factors.
-/

namespace Published3.ColouredCrossingTest

open QuantumSl2 QuantumSl2.WeightModuleB

variable {k : Type*} [Field k] {s : kˣ}

/-- A negative crossing above a positive one. -/
theorem colouredCrossing_false_mul_true (X Y : WeightModuleB (s ^ 2)) :
    colouredCrossing false Y X * colouredCrossing true X Y = 1 :=
  braidingInvMatrix_mul_braidingMatrix X Y

/-- A positive crossing above a negative one. -/
theorem colouredCrossing_true_mul_false (X Y : WeightModuleB (s ^ 2)) :
    colouredCrossing true Y X * colouredCrossing false X Y = 1 :=
  braidingMatrix_mul_braidingInvMatrix Y X

/-- The maps of the crossings are maps of modules. -/
theorem colouredCrossing_mem (positive : Bool) (X Y : WeightModuleB (s ^ 2)) (hX : IsRestricted X)
    (hY : IsRestricted Y) :
    colouredCrossing positive X Y ∈ homSubmodule (tensorObj X Y) (tensorObj Y X) := by
  cases positive
  · exact braidingInvMatrix_mem Y X hY hX
  · exact braidingMatrix_mem X Y hX hY

/-- Two strands coloured by the two-dimensional module `V`: a positive crossing multiplies
`v₀ ⊗ v₀` and `v₁ ⊗ v₁` by `s`, sends `v₀ ⊗ v₁` to `s⁻¹ v₁ ⊗ v₀`, and sends `v₁ ⊗ v₀` to
`s⁻¹ v₀ ⊗ v₁ + s⁻¹ (q - q⁻¹) v₁ ⊗ v₀`. -/
theorem colouredCrossing_true_std (i j a b : Fin 2) :
    colouredCrossing true (stdModule (s ^ 2)) (stdModule (s ^ 2)) (i, j) (a, b) =
      if i = b ∧ j = a then (if i = j then (s : k) else (s : k)⁻¹)
      else if i = 1 ∧ j = 0 ∧ a = 1 ∧ b = 0 then (s : k)⁻¹ * ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹)
      else 0 := by
  refine (braidingMatrix_stdModule_apply s i j a b).trans ?_
  simp [lam]

/-- The skein relation `s c₊ - s⁻¹ c₋ = q - q⁻¹` for two strands coloured by the two-dimensional
module. -/
theorem colouredCrossing_skein :
    (s : k) • colouredCrossing true (stdModule (s ^ 2)) (stdModule (s ^ 2)) -
        (s : k)⁻¹ • colouredCrossing false (stdModule (s ^ 2)) (stdModule (s ^ 2)) =
      ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹) • 1 := by
  have hs : (s : k) ≠ 0 := s.ne_zero
  let C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k :=
    colouredCrossing true (stdModule (s ^ 2)) (stdModule (s ^ 2))
  let D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k :=
    colouredCrossing false (stdModule (s ^ 2)) (stdModule (s ^ 2))
  have hC : ∀ i j a b : Fin 2, C (i, j) (a, b) =
      if i = b ∧ j = a then (if i = j then (s : k) else (s : k)⁻¹)
      else if i = 1 ∧ j = 0 ∧ a = 1 ∧ b = 0 then (s : k)⁻¹ * ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹)
      else 0 := colouredCrossing_true_std
  have hDC : D * C = 1 := colouredCrossing_false_mul_true _ _
  have h2 : (s : k) • C * C = ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹) • C + (s : k)⁻¹ • 1 := by
    ext ⟨i, j⟩ ⟨a, b⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.smul_apply, Matrix.add_apply, hC, Fin.sum_univ_two, Matrix.one_apply,
      smul_eq_mul]
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp <;> field_simp <;> ring
  have h3 : D * ((s : k) • C * C) = (s : k) • C := by
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, hDC, Matrix.one_mul]
  rw [h2, Matrix.mul_add, Matrix.mul_smul, hDC, Matrix.mul_smul, Matrix.mul_one] at h3
  exact sub_eq_of_eq_add h3.symm

/-- At `s = 1` the R-matrix is the identity. -/
theorem rMatrix_one (X Y : WeightModuleB ((1 : kˣ) ^ 2)) : rMatrix X Y = 1 := by
  have h1 : cartan X Y = 1 := by
    rw [cartan, ← Matrix.diagonal_one]
    simp
  have h2 : theta X Y = 1 := by
    rcases isEmpty_or_nonempty X.ι with h | h
    · exact Subsingleton.elim _ _
    · have h0 : ((((1 : kˣ) ^ 2 : kˣ) : k) - (((((1 : kˣ) ^ 2)⁻¹ : kˣ)) : k)) = 0 := by simp
      have hc : 1 ≤ Fintype.card X.ι := Fintype.card_pos
      have hz : (0 : Matrix (X.ι × Y.ι) (X.ι × Y.ι) k) ^ 1 = 0 := pow_one 0
      rw [theta, h0, zero_smul, qExp_eq_of_pow_eq_zero hc hz, qExp_one]
  rw [rMatrix, h1, h2, Matrix.one_mul]

/-- At `s = 1` a crossing is the flip of the two factors. -/
theorem colouredCrossing_one (positive : Bool) (X Y : WeightModuleB ((1 : kˣ) ^ 2)) :
    colouredCrossing positive X Y = Matrix.of fun p r => if p.1 = r.2 ∧ p.2 = r.1 then 1 else 0 := by
  cases positive
  · have h : colouredCrossing false X Y = braidingInvMatrix Y X := rfl
    rw [h, braidingInvMatrix, rMatrix_one, inv_one]
    ext ⟨i, j⟩ ⟨a, b⟩
    simp [Matrix.one_apply]
  · have h : colouredCrossing true X Y = braidingMatrix X Y := rfl
    rw [h, braidingMatrix, rMatrix_one]
    ext ⟨i, j⟩ ⟨a, b⟩
    simp [Matrix.one_apply, and_comm]

end Published3.ColouredCrossingTest

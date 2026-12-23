/-
Tests for the matrices of the half twists on the skeins with four ends.
-/
import Canon.Lemmas.TemperleyLieb.Models
import Canon.Published3.Skein.HalfTwistMatrix
import Canon.QuantumRep.SphereFour
import Canon.Skein.Braid.Representation

/-!
# Tests for `Published3.Skein.halfTwistMatrix`
-/

namespace Published3.Skein

open TemperleyLieb

variable {R : Type} [CommRing R] (A : Rˣ)

/-- The half twists satisfy the braid relation. -/
theorem halfTwistMatrix_braid :
    halfTwistMatrix A false * halfTwistMatrix A true * halfTwistMatrix A false =
      halfTwistMatrix A true * halfTwistMatrix A false * halfTwistMatrix A true := by
  have h := A.mul_inv
  simp only [halfTwistMatrix]
  generalize (A : R) = a at *
  generalize ((A⁻¹ : Rˣ) : R) = b at *
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (b ^ 5 + a * b ^ 2) * h
  · linear_combination -b ^ 3 * h
  · linear_combination b ^ 3 * h
  · linear_combination -(b ^ 5 + a * b ^ 2) * h

/-- The half twist in the other direction is the inverse, and has `A⁻¹` in the place of `A`. -/
theorem halfTwistMatrix_mul_inv (middle : Bool) :
    halfTwistMatrix A middle * halfTwistMatrix A⁻¹ middle = 1 := by
  have h := A.mul_inv
  simp only [halfTwistMatrix, inv_inv]
  generalize (A : R) = a at *
  generalize ((A⁻¹ : Rˣ) : R) = b at *
  cases middle
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h]
  all_goals first
    | linear_combination -b ^ 2 * h
    | linear_combination (a ^ 2 * b ^ 2 + a * b + 1) * h

/-- Kauffman's relation between a half twist and its inverse. -/
theorem halfTwistMatrix_skein (middle : Bool) :
    (A : R) • halfTwistMatrix A middle - ((A⁻¹ : Rˣ) : R) • halfTwistMatrix A⁻¹ middle =
      ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  have h := A.mul_inv
  simp only [halfTwistMatrix, inv_inv]
  generalize (A : R) = a at *
  generalize ((A⁻¹ : Rˣ) : R) = b at *
  cases middle
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  all_goals first
    | ring1
    | linear_combination (a ^ 2 - b ^ 2) * h

/-- Over a field these are the matrices from which the quantum representation of the four-punctured
sphere is built. -/
theorem halfTwistMatrix_eq_sphereFour {K : Type} [Field K] (A : Kˣ) (middle : Bool) :
    halfTwistMatrix A middle =
      QuantumRep.SphereFour.halfTwistMatrix (A : K) (if middle then 1 else 0) := by
  have h : (A : K) ≠ 0 := A.ne_zero
  ext i j
  cases middle <;> fin_cases i <;> fin_cases j <;>
    simp [halfTwistMatrix, QuantumRep.SphereFour.halfTwistMatrix, QuantumRep.SphereFour.cupCap,
      QuantumRep.peripheralValue] <;> field_simp <;> ring

/-- The two crossingless diagrams with four end points, in the module `V^4_0` of the
Temperley–Lieb algebra. -/
def cupDiagram (j : Fin 2) : StandardModule R (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) 4 2 :=
  Submodule.Quotient.mk (if j = 0 then 1 else e R _ 4 ⟨1, by norm_num⟩)

/-- On the two crossingless diagrams the braid generators `σ₁` and `σ₂` act by the matrices of the
half twists. -/
theorem standardRep_cupDiagram (middle : Bool) (j : Fin 2) :
    standardRep 4 A 2 (BraidGroup.sigma (bif middle then ⟨1, by norm_num⟩ else ⟨0, by norm_num⟩))
        (cupDiagram A j) =
      ∑ i, halfTwistMatrix A middle i j • cupDiagram A i := by
  set δ : R := -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 with hδ
  have hA : (A : R) + ((A⁻¹ : Rˣ) : R) * δ = -((A⁻¹ : Rˣ) : R) ^ 3 := by
    linear_combination (-(A : R)) * A.mul_inv
  have hmk {x y : TemperleyLieb R δ 4}
      (h : x * (e R δ 4 ⟨0, by norm_num⟩ * e R δ 4 ⟨2, by norm_num⟩) =
        y * (e R δ 4 ⟨0, by norm_num⟩ * e R δ 4 ⟨2, by norm_num⟩)) :
      (Submodule.Quotient.mk x : StandardModule R δ 4 2) = Submodule.Quotient.mk y := by
    have hc : cupCap R δ 4 2 = e R δ 4 ⟨0, by norm_num⟩ * e R δ 4 ⟨2, by norm_num⟩ := by
      simp [cupCap]
    refine (Submodule.Quotient.eq _).2 ?_
    change (x - y) * cupCap R δ 4 2 ∈ Submodule.span (TemperleyLieb R δ 4) _
    rw [hc, sub_mul, h, sub_self]
    exact Submodule.zero_mem _
  have hact (i : Fin (4 - 1)) (x : TemperleyLieb R δ 4) :
      standardRep 4 A 2 (BraidGroup.sigma i) (Submodule.Quotient.mk x) =
        (Submodule.Quotient.mk ((A : R) • x + ((A⁻¹ : Rˣ) : R) • (e R δ 4 i * x)) :
          StandardModule R δ 4 2) := by
    have hg : braidRep 4 A (BraidGroup.sigma i) = braidGenerator 4 A i :=
      PresentedGroup.toGroup.of _
    change (Submodule.Quotient.mk ((braidRep 4 A (BraidGroup.sigma i)).val * x) :
      StandardModule R δ 4 2) = _
    rw [hg]
    congr 1
    change ((A : R) • 1 + ((A⁻¹ : Rˣ) : R) • e R δ 4 i) * x = _
    rw [add_mul, smul_mul_assoc, one_mul, smul_mul_assoc]
  have hsum (a b : R) : a • cupDiagram A 0 + b • cupDiagram A 1 =
      (Submodule.Quotient.mk (a • 1 + b • e R δ 4 ⟨1, by norm_num⟩) : StandardModule R δ 4 2) :=
    rfl
  have h₀ : e R δ 4 ⟨0, by norm_num⟩ * (e R δ 4 ⟨0, by norm_num⟩ * e R δ 4 ⟨2, by norm_num⟩) =
      δ • (e R δ 4 ⟨0, by norm_num⟩ * e R δ 4 ⟨2, by norm_num⟩) := by
    rw [← mul_assoc, Model.e_mul_self, smul_mul_assoc]
  have h₁ : e R δ 4 ⟨0, by norm_num⟩ * e R δ 4 ⟨1, by norm_num⟩ *
      (e R δ 4 ⟨0, by norm_num⟩ * e R δ 4 ⟨2, by norm_num⟩) =
        e R δ 4 ⟨0, by norm_num⟩ * e R δ 4 ⟨2, by norm_num⟩ := by
    rw [← mul_assoc, Model.e_mul_e_mul_e δ 4 _ _ (Or.inl rfl)]
  rw [Fin.sum_univ_two, hsum]
  cases middle <;> fin_cases j <;> refine (hact _ _).trans (hmk ?_)
  · change ((A : R) • 1 + ((A⁻¹ : Rˣ) : R) • (e R δ 4 ⟨0, _⟩ * 1)) * _ =
      (-((A⁻¹ : Rˣ) : R) ^ 3 • 1 + (0 : R) • e R δ 4 ⟨1, _⟩) * _
    rw [mul_one, add_mul, smul_mul_assoc, smul_mul_assoc, h₀, one_mul, smul_smul, ← add_smul, hA,
      zero_smul, add_zero, smul_mul_assoc, one_mul]
  · change ((A : R) • e R δ 4 ⟨1, _⟩ + ((A⁻¹ : Rˣ) : R) • (e R δ 4 ⟨0, _⟩ * e R δ 4 ⟨1, _⟩)) * _ =
      (((A⁻¹ : Rˣ) : R) • 1 + (A : R) • e R δ 4 ⟨1, _⟩) * _
    rw [add_mul, add_mul, smul_mul_assoc _ (_ * _), h₁, smul_mul_assoc _ 1, one_mul, add_comm]
  · change ((A : R) • 1 + ((A⁻¹ : Rˣ) : R) • (e R δ 4 ⟨1, _⟩ * 1)) * _ =
      ((A : R) • 1 + ((A⁻¹ : Rˣ) : R) • e R δ 4 ⟨1, _⟩) * _
    rw [mul_one]
  · change ((A : R) • e R δ 4 ⟨1, _⟩ + ((A⁻¹ : Rˣ) : R) • (e R δ 4 ⟨1, _⟩ * e R δ 4 ⟨1, _⟩)) * _ =
      ((0 : R) • 1 + -((A⁻¹ : Rˣ) : R) ^ 3 • e R δ 4 ⟨1, _⟩) * _
    rw [Model.e_mul_self, smul_smul, ← add_smul, hA, zero_smul, zero_add]

end Published3.Skein

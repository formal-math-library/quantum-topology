/-
Tests for the isotropic vector of a spinor.
-/
import Canon.Published2.Spinor.IsotropicVector
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the isotropic vector of a spinor

* The vectors of the spinors `(1, 0)`, `(0, 1)` and `(2, 1)`.
* The vectors of spinors are the isotropic vectors, and two spinors have the same vector exactly if
  they are equal or opposite.
* The matrix of the vector of `ξ` in the Pauli matrices annihilates `ξ`.  A matrix `A` of
  determinant one that acts on spinors acts on these matrices by conjugation: the vector is turned
  by a rotation while the spinor is multiplied by `A`.
* The real and the imaginary part of the vector are orthogonal and have the length `|ξ₀|² + |ξ₁|²`.
-/

namespace Published2.Spinor.Sanity

open Matrix

/-! ### Values -/

theorem isotropicVector_one_zero : isotropicVector ![1, 0] = ![1, Complex.I, 0] := by
  ext k
  fin_cases k <;> simp [isotropicVector]

theorem isotropicVector_zero_one : isotropicVector ![0, 1] = ![-1, Complex.I, 0] := by
  ext k
  fin_cases k <;> simp [isotropicVector]

theorem isotropicVector_two_one : isotropicVector ![2, 1] = ![3, 5 * Complex.I, -4] := by
  ext k
  fin_cases k <;> simp [isotropicVector] <;> norm_num
  ring

/-- Multiplying a spinor by a number multiplies its vector by the square of the number. -/
theorem isotropicVector_smul (c : ℂ) (ξ : Fin 2 → ℂ) :
    isotropicVector (c • ξ) = c ^ 2 • isotropicVector ξ := by
  ext k
  fin_cases k <;> simp [isotropicVector] <;> ring

/-! ### The parametrisation of the isotropic vectors -/

/-- The vector of a spinor is isotropic. -/
theorem dotProduct_isotropicVector (ξ : Fin 2 → ℂ) :
    isotropicVector ξ ⬝ᵥ isotropicVector ξ = 0 := by
  simp only [isotropicVector, vec3_dotProduct, cons_val]
  linear_combination (ξ 0 ^ 2 + ξ 1 ^ 2) ^ 2 * Complex.I_sq

/-- Every isotropic vector is the vector of a spinor. -/
theorem exists_isotropicVector_eq {x : Fin 3 → ℂ} (hx : x ⬝ᵥ x = 0) :
    ∃ ξ, isotropicVector ξ = x := by
  rw [vec3_dotProduct] at hx
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq ((x 0 - Complex.I * x 1) / 2) two_pos
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (-(x 0 + Complex.I * x 1) / 2) two_pos
  have h : x 2 ^ 2 = (-2 * a * b) ^ 2 := by
    linear_combination hx - 4 * b ^ 2 * ha - 2 * (x 0 - Complex.I * x 1) * hb -
      x 1 ^ 2 * Complex.I_sq
  obtain ⟨c, hc, hab⟩ : ∃ c, c ^ 2 = b ^ 2 ∧ x 2 = -2 * a * c := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
    · exact ⟨b, rfl, h⟩
    · exact ⟨-b, by ring, by rw [h]; ring⟩
  refine ⟨![a, c], funext fun k => ?_⟩
  fin_cases k
  · simp only [isotropicVector, cons_val, Fin.zero_eta]
    linear_combination ha - hc - hb
  · simp only [isotropicVector, cons_val, Fin.mk_one]
    linear_combination Complex.I * (ha + hc + hb) - x 1 * Complex.I_sq
  · simpa [isotropicVector] using hab.symm

/-- Two spinors have the same vector exactly if they are equal or opposite. -/
theorem isotropicVector_eq_iff {ξ η : Fin 2 → ℂ} :
    isotropicVector ξ = isotropicVector η ↔ ξ = η ∨ ξ = -η := by
  constructor
  · intro h
    have h0 : ξ 0 ^ 2 - ξ 1 ^ 2 = η 0 ^ 2 - η 1 ^ 2 := congrFun h 0
    have h1 : Complex.I * (ξ 0 ^ 2 + ξ 1 ^ 2) = Complex.I * (η 0 ^ 2 + η 1 ^ 2) := congrFun h 1
    have h2 : -2 * ξ 0 * ξ 1 = -2 * η 0 * η 1 := congrFun h 2
    have h1 := mul_left_cancel₀ Complex.I_ne_zero h1
    have e0 : ξ 0 ^ 2 = η 0 ^ 2 := by linear_combination (h0 + h1) / 2
    have e1 : ξ 1 ^ 2 = η 1 ^ 2 := by linear_combination (h1 - h0) / 2
    have e2 : ξ 0 * ξ 1 = η 0 * η 1 := by linear_combination -h2 / 2
    have ext' : ∀ ε : ℂ, ξ 0 = ε * η 0 → ξ 1 = ε * η 1 → ξ = ε • η := fun ε h h' =>
      funext fun k => by fin_cases k <;> assumption
    suffices ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ξ 0 = ε * η 0 ∧ ξ 1 = ε * η 1 by
      obtain ⟨ε, rfl | rfl, h, h'⟩ := this
      · exact .inl (by rw [ext' 1 h h', one_smul])
      · exact .inr (by rw [ext' (-1) h h', neg_one_smul])
    by_cases hη : η 0 = 0
    · have hξ : ξ 0 = 0 := by simpa [hη] using e0
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 e1 with h | h
      · exact ⟨1, .inl rfl, by rw [hη, hξ, mul_zero], by rw [h, one_mul]⟩
      · exact ⟨-1, .inr rfl, by rw [hη, hξ, mul_zero], by rw [h, neg_one_mul]⟩
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 e0 with h | h
      · exact ⟨1, .inl rfl, by rw [h, one_mul], mul_left_cancel₀ hη (by rw [← h, e2, h, one_mul])⟩
      · refine ⟨-1, .inr rfl, by rw [h, neg_one_mul], mul_left_cancel₀ hη ?_⟩
        linear_combination -e2 + ξ 1 * h
  · rintro (rfl | rfl)
    · rfl
    · rw [← neg_one_smul ℂ, isotropicVector_smul, neg_one_sq, one_smul]

/-! ### Rotations -/

/-- The matrix `x₀ σ₁ + x₁ σ₂ + x₂ σ₃` of a vector in the Pauli matrices. -/
def pauli (x : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![x 2, x 0 - Complex.I * x 1; x 0 + Complex.I * x 1, -x 2]

/-- The matrix of the vector of a spinor annihilates the spinor. -/
theorem pauli_mulVec (ξ : Fin 2 → ℂ) : pauli (isotropicVector ξ) *ᵥ ξ = 0 := by
  ext k
  fin_cases k
  · simp only [pauli, isotropicVector, mulVec, vec2_dotProduct, of_apply, cons_val, Fin.zero_eta,
      Pi.zero_apply]
    linear_combination -(ξ 0 ^ 2 + ξ 1 ^ 2) * ξ 1 * Complex.I_sq
  · simp only [pauli, isotropicVector, mulVec, vec2_dotProduct, of_apply, cons_val, Fin.mk_one,
      Pi.zero_apply]
    linear_combination (ξ 0 ^ 2 + ξ 1 ^ 2) * ξ 0 * Complex.I_sq

/-- If a matrix of determinant one acts on a spinor, the matrix of the vector of the spinor is
conjugated by it. -/
theorem pauli_isotropicVector_mulVec (A : SpecialLinearGroup (Fin 2) ℂ) (ξ : Fin 2 → ℂ) :
    pauli (isotropicVector ((A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ξ)) =
      (A : Matrix (Fin 2) (Fin 2) ℂ) * pauli (isotropicVector ξ) *
        ((A⁻¹ : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
  have key (ζ : Fin 2 → ℂ) : pauli (isotropicVector ζ) =
      !![-2 * ζ 0 * ζ 1, 2 * ζ 0 ^ 2; -2 * ζ 1 ^ 2, 2 * ζ 0 * ζ 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauli, isotropicVector]
    · linear_combination -(ζ 0 ^ 2 + ζ 1 ^ 2) * Complex.I_sq
    · linear_combination (ζ 0 ^ 2 + ζ 1 ^ 2) * Complex.I_sq
  rw [key, key, SpecialLinearGroup.coe_inv, adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mul_apply, mulVec, vec2_dotProduct, Fin.sum_univ_two] <;> ring

/-! ### Lengths -/

/-- The real part of the vector of a spinor `ξ` has the length `|ξ₀|² + |ξ₁|²`. -/
theorem sum_re_sq (ξ : Fin 2 → ℂ) :
    ∑ k, (isotropicVector ξ k).re ^ 2 = (Complex.normSq (ξ 0) + Complex.normSq (ξ 1)) ^ 2 := by
  simp [Fin.sum_univ_three, isotropicVector, Complex.normSq_apply, pow_two]
  ring

/-- The imaginary part of the vector of a spinor `ξ` has the length `|ξ₀|² + |ξ₁|²`. -/
theorem sum_im_sq (ξ : Fin 2 → ℂ) :
    ∑ k, (isotropicVector ξ k).im ^ 2 = (Complex.normSq (ξ 0) + Complex.normSq (ξ 1)) ^ 2 := by
  simp [Fin.sum_univ_three, isotropicVector, Complex.normSq_apply, pow_two]
  ring

/-- The real and the imaginary part of the vector of a spinor are orthogonal. -/
theorem sum_re_mul_im (ξ : Fin 2 → ℂ) :
    ∑ k, (isotropicVector ξ k).re * (isotropicVector ξ k).im = 0 := by
  simp [Fin.sum_univ_three, isotropicVector, pow_two]
  ring

end Published2.Spinor.Sanity

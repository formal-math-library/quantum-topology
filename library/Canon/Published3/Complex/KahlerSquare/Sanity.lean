import Canon.Lemmas.Links3.Algebra.WedgeTwoForms
import Canon.Manifold3.Brieskorn
import Canon.Published3.Complex.KahlerSquare
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Tests for the square of the Kähler form
-/

namespace Published3

open Complex EmbeddedKahler
open scoped InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F]

/-- The value on four vectors. -/
theorem kahlerSquare_apply (u : Fin 4 → E) :
    kahlerSquare E u = 2 * (symplecticForm (u 0) (u 1) * symplecticForm (u 2) (u 3) -
      symplecticForm (u 0) (u 2) * symplecticForm (u 1) (u 3) +
      symplecticForm (u 0) (u 3) * symplecticForm (u 1) (u 2)) :=
  Links.WedgeTwoForms.wedgeAt_self_apply (kahlerForm E) u

/-- On `ℂ³` half the square is the function by which the library orients complex surfaces. -/
theorem kahlerSquare_eq_two_mul (u : Fin 4 → EuclideanSpace ℂ (Fin 3)) :
    kahlerSquare (EuclideanSpace ℂ (Fin 3)) u = 2 * Manifold3.kahlerSquare u :=
  kahlerSquare_apply u

/-- **Wirtinger's formula.**  On the real basis `v, i v, w, i w` of a complex plane the value is
`2 (‖v‖² ‖w‖² - |⟪v, w⟫|²)`, which is positive. -/
theorem kahlerSquare_complex_basis (v w : E) :
    kahlerSquare E ![v, I • v, w, I • w] = 2 * (‖v‖ ^ 2 * ‖w‖ ^ 2 - ‖⟪v, w⟫_ℂ‖ ^ 2) := by
  have h : ∀ x : E, ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [kahlerSquare_apply, Complex.sq_norm, Complex.normSq_apply]
  simp only [symplecticForm, Matrix.cons_val, inner_smul_left, inner_smul_right, h, conj_I]
  simp only [Complex.mul_im, Complex.mul_re, Complex.neg_im, Complex.neg_re, I_re, I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Unitary maps preserve the form. -/
theorem kahlerSquare_comp (f : E →ₗᵢ[ℂ] F) (u : Fin 4 → E) :
    kahlerSquare F (f ∘ u) = kahlerSquare E u := by
  simp only [kahlerSquare_apply, symplecticForm, Function.comp_apply, f.inner_map_map]

/-- On the complex line the form vanishes. -/
theorem kahlerSquare_line : kahlerSquare ℂ = 0 := by
  refine ContinuousAlternatingMap.ext fun u => ?_
  refine (kahlerSquare ℂ).toAlternatingMap.map_linearDependent u fun h => ?_
  have := h.fintype_card_le_finrank
  rw [Complex.finrank_real_complex, Fintype.card_fin] at this
  omega

/-- On `ℂ²` the value at the standard real basis is `2`. -/
theorem kahlerSquare_standard_basis :
    kahlerSquare (EuclideanSpace ℂ (Fin 2)) ![EuclideanSpace.single 0 1,
      I • EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
      I • EuclideanSpace.single 1 1] = 2 := by
  rw [kahlerSquare_complex_basis, EuclideanSpace.inner_single_left]
  simp

end Published3

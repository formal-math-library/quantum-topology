import Canon.KnotResurgence.OneLoopInvariant.Sanity
import Canon.Published2.FlatteningMonomial
import Canon.Published2.OneLoopFactors
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# Tests for the Jacobian matrix of the gluing equations
-/

namespace Published2.OneLoopFactors.Sanity

open TuraevViro UpperHalfSpace Matrix GluedTetrahedra.FigureEightCusp

/-- The logarithmic derivative of a monomial in the three parameters of a tetrahedron. -/
theorem hasDerivAt_monomial {z : ℂ} (h₀ : z ≠ 0) (h₁ : z ≠ 1) (n : Fin 3 → ℤ) :
    HasDerivAt (fun w ↦ ∏ j, edgeParameters w j ^ n j) ((∏ j, edgeParameters z j ^ n j) *
      (n 0 * (1 / z) + n 1 * (1 / (1 - z)) + n 2 * (1 / (z * (z - 1))))) z := by
  have h₁' : 1 - z ≠ 0 := sub_ne_zero.2 h₁.symm
  have h₁'' : z - 1 ≠ 0 := sub_ne_zero.2 h₁
  have h₂ : 1 - z⁻¹ ≠ 0 := by
    rw [sub_ne_zero, ne_comm, Ne, inv_eq_one]
    exact h₁
  have d₀ := hasDerivAt_zpow (n 0) z (.inl h₀)
  have d₁ := (hasDerivAt_zpow (n 1) (1 - z)⁻¹ (.inl (inv_ne_zero h₁'))).comp z
    (((hasDerivAt_id z).const_sub 1).inv h₁')
  have d₂ := (hasDerivAt_zpow (n 2) (1 - z⁻¹) (.inl h₂)).comp z ((hasDerivAt_inv h₀).const_sub 1)
  have h (w : ℂ) : ∏ j, edgeParameters w j ^ n j = w ^ n 0 * (1 - w)⁻¹ ^ n 1 * (1 - w⁻¹) ^ n 2 := by
    simp only [edgeParameters, Fin.prod_univ_three, cons_val, one_div]
  simp only [h]
  refine ((d₀.mul d₁).mul d₂).congr_deriv ?_
  simp only [Pi.mul_apply, Function.comp_apply, Pi.inv_apply, id, zpow_sub_one₀ h₀,
    zpow_sub_one₀ (inv_ne_zero h₁'), zpow_sub_one₀ h₂]
  field_simp

variable {M ι : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {e : T.Tet ≃ T.Edge} {r : ι ↪ T.Tet}
  {L : ι → T.CuspLoop} {z : T.Tet → ℂ}

open Classical in
/-- The entries of the matrix are the partial derivatives of the logarithms of the products of the
parameters whose values the gluing equations prescribe. -/
theorem hasDerivAt_gluingJacobian {i t : T.Tet} (h₀ : z t ≠ 0) (h₁ : z t ≠ 1) :
    HasDerivAt (fun w ↦ ∏ s, ∏ j, edgeParameters (Function.update z t w s) j ^ T.gluingMatrix e r L j i s)
      ((∏ s, ∏ j, edgeParameters (z s) j ^ T.gluingMatrix e r L j i s) *
        gluingJacobian T e r L z i t) (z t) := by
  have h (w : ℂ) : ∏ s, ∏ j, edgeParameters (Function.update z t w s) j ^ T.gluingMatrix e r L j i s =
      (∏ j, edgeParameters w j ^ T.gluingMatrix e r L j i t) *
        ∏ s ∈ Finset.univ.erase t, ∏ j, edgeParameters (z s) j ^ T.gluingMatrix e r L j i s := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun s hs ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
  have h' := h (z t)
  rw [Function.update_eq_self] at h'
  simp only [h]
  rw [h']
  refine ((hasDerivAt_monomial h₀ h₁ fun j ↦ T.gluingMatrix e r L j i t).mul_const _).congr_deriv ?_
  simp only [gluingJacobian, of_apply]
  ring

open Classical in
/-- The one-loop invariant is half the product of the determinant of the Jacobian matrix, of the
numbers `z - 1` and of the monomial. -/
theorem oneLoopInvariant_eq (h : ∀ t, z t ≠ 0 ∧ z t ≠ 1) (f : T.Tet → Fin 3 → ℤ) :
    T.oneLoopInvariant e r L z f =
      (gluingJacobian T e r L z).det * (∏ t, (z t - 1)) * flatteningMonomial z f / 2 := by
  rw [← det_diagonal, ← det_mul]
  simp only [GluedTetrahedra.oneLoopInvariant, flatteningMonomial, one_div]
  congr 3
  ext i t
  have h₀ := (h t).1
  have h₁ : 1 - z t ≠ 0 := sub_ne_zero.2 (h t).2.symm
  have h₂ : z t - 1 ≠ 0 := sub_ne_zero.2 (h t).2
  simp only [Matrix.add_apply, mul_diagonal, map_apply, Matrix.sub_apply, gluingJacobian, of_apply,
    Int.cast_sub]
  field_simp
  ring

/-- The matrix of the figure-eight knot complement, with the equation of one edge and the
completeness equation of a meridian. -/
theorem gluingJacobian_figureEight (x y : ℂ) (i t : Bool) :
    gluingJacobian IdealExamples.figureEight edgeRows secondRow (fun _ ↦ shortLoop)
        (fun t ↦ if t then y else x) i t =
      if i then (if t then 1 / (1 - y) else -(1 / x))
        else (if t then 1 / y + 2 * (1 / (y * (y - 1))) else 2 * (1 / x) + 1 / (1 - x)) := by
  simp only [gluingJacobian, of_apply, GluedTetrahedra.OneLoopSanity.gluingMatrix_replaced]
  cases i <;> cases t <;> simp

end Published2.OneLoopFactors.Sanity

import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedBoundary

/-!
# The longitude and the meridian determine the peripheral loop

When `A² - A⁻²` is a unit, the diagonal of the punctured torus is a combination of the two
products of longitude and meridian, and the peripheral loop is a polynomial in the three curves.
So homomorphisms of the skein algebra that agree on longitude and meridian, in either order, agree
on the peripheral loop.

## Main results

* `Canon.Skein.Torus.map_boundaryLoop_eq`
* `Canon.Skein.Torus.map_boundaryLoop_eq_of_swap`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.Skein.Torus

variable {R : Type*} [CommRing R] {A : Rˣ} {B : Type*} [Ring B] [Algebra R B]

/-- Homomorphisms that agree on the longitude and the meridian agree on the peripheral loop. -/
theorem map_boundaryLoop_eq (E E' : SkeinAlgebra puncturedOrientation R A →ₐ[R] B)
    (hA : IsUnit ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2))
    (h₁ : E (puncturedClass A x₁) = E' (puncturedClass A x₁))
    (h₂ : E (puncturedClass A x₂) = E' (puncturedClass A x₂)) :
    E (puncturedClass A boundaryLoop) = E' (puncturedClass A boundaryLoop) := by
  have key : ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) • puncturedClass A x₃ =
      (A : R) • (puncturedClass A x₁ * puncturedClass A x₂) -
        (↑A⁻¹ : R) • (puncturedClass A x₂ * puncturedClass A x₁) := by
    rw [x₁_mul_x₂, x₂_mul_x₁, ← otherResolution]
    match_scalars <;> simp
    ring
  have h₃ : E (puncturedClass A x₃) = E' (puncturedClass A x₃) := by
    have e := congrArg E key
    have e' := congrArg E' key
    simp only [map_smul, map_sub, map_mul, h₁, h₂] at e e'
    exact hA.smul_left_cancel.1 (e.trans e'.symm)
  have h := congrArg E (longRelation (R := R) A)
  have h' := congrArg E' (longRelation (R := R) A)
  simp only [map_add, map_sub, map_neg, map_smul, map_mul, map_pow, map_one, h₁, h₂, h₃] at h h'
  exact add_right_cancel (neg_injective (h.symm.trans h'))

/-- The same when the longitude and the meridian are exchanged. -/
theorem map_boundaryLoop_eq_of_swap (E E' : SkeinAlgebra puncturedOrientation R A →ₐ[R] B)
    (hA : IsUnit ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2))
    (h₁ : E (puncturedClass A x₁) = E' (puncturedClass A x₂))
    (h₂ : E (puncturedClass A x₂) = E' (puncturedClass A x₁)) :
    E (puncturedClass A boundaryLoop) = E' (puncturedClass A boundaryLoop) := by
  refine (map_boundaryLoop_eq E (E'.comp (quarterTurnSymmetry A)) hA ?_ ?_).trans ?_
  · rw [AlgHom.comp_apply, quarterTurnSymmetry_x₁, h₁]
  · rw [AlgHom.comp_apply, quarterTurnSymmetry_x₂, h₂]
  · rw [AlgHom.comp_apply, quarterTurnSymmetry_boundaryLoop]

end Canon.Skein.Torus

end

/-
The standard orientation of real projective space of odd dimension.
-/
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.ProjectiveSpaceCover

/-!
# The orientation of real projective space

## Main definitions

* `Published2.ProjectiveSpace.orientation n hn`: the standard orientation of `ℝPⁿ`, for `n` odd.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.ProjectiveSpace

open FinRealProjectiveSpace Module

variable {n : ℕ}

/-- In odd dimension the covering of real projective space by the sphere carries the orientation of
the sphere at two opposite points to the same orientation of projective space. -/
private theorem carriesOrientation_proj (hn : Odd n)
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (hxy : proj n x = proj n y)
    (w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))))
    (hw : Manifold.CarriesOrientation (E := EuclideanSpace ℝ (Fin n))
      (E' := EuclideanSpace ℝ (Fin n)) ((Manifold.sphereOrientation n).toFun x) w
      (mfderiv (𝓡 n) (𝓡 n) (proj n) x)) :
    Manifold.CarriesOrientation (E := EuclideanSpace ℝ (Fin n))
      (E' := EuclideanSpace ℝ (Fin n)) ((Manifold.sphereOrientation n).toFun y) w
      (mfderiv (𝓡 n) (𝓡 n) (proj n) y) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hneg : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      proj n (-z) = proj n z := fun z => proj_eq_proj_iff.2 (Or.inr rfl)
  rcases proj_eq_proj_iff.1 hxy with rfl | rfl
  · exact hw
  · rw [← neg_neg y]
    exact Manifold.Orientation.carriesOrientation_mfderiv_of_eventually_comp_eq
      (Filter.Eventually.of_forall hneg)
      ((contMDiff_neg_sphere (m := 1) (-y)).mdifferentiableAt one_ne_zero)
      ((contMDiff_proj _).mdifferentiableAt (by simp))
      ((Manifold.preserves_neg_sphereOrientation_iff n).2 hn (-y)) hw

/-- The **standard orientation** of the real projective space `ℝPⁿ` of odd dimension `n`, the space
of the lines through the origin of `ℝⁿ⁺¹`: the one for which the double covering of `ℝPⁿ` by the
unit sphere, which sends a point to the line through it, preserves orientation.

See more: standard textbooks -/
def orientation (n : ℕ) (hn : Odd n) : Manifold.Orientation (𝓡 n) (FinRealProjectiveSpace n) :=
  (Manifold.sphereOrientation n).descend (proj n) (contMDiff_proj.of_le (by simp))
    isLocalDiffeomorph_proj.isOpenMap (surjective_proj n)
    (fun x => (isLocalDiffeomorph_proj x).bijective_mfderiv (by simp)) (carriesOrientation_proj hn)

end Published2.ProjectiveSpace

/-
The round metric of the unit sphere.
-/
import Canon.Lemmas.Links3.Riemannian.InducedMetric
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# The round metric of the unit sphere

## Main definition

* `Published3.Riemannian.roundMetric n`: the metric of the unit sphere of `ℝⁿ⁺¹` induced by the
  inner product of `ℝⁿ⁺¹`.
-/

open Metric Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace Published3.Riemannian

/-- The derivative of the inclusion of the sphere is injective, so the squared norm of the image of
a non-zero tangent vector is positive. -/
private theorem inner_mvfderiv_coe_pos {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : ℕ} [Fact (finrank ℝ V = n + 1)] (x : sphere (0 : V) 1) {v : TangentSpace (𝓡 n) x}
    (hv : v ≠ 0) : 0 < ⟪mvfderiv (𝓡 n) ((↑) : sphere (0 : V) 1 → V) x v,
      mvfderiv (𝓡 n) ((↑) : sphere (0 : V) 1 → V) x v⟫ :=
  real_inner_self_pos.2 fun h =>
    hv (injective_mvfderiv_subtypeVal_sphere x (h.trans (map_zero _).symm))

/-- The **round metric** of the unit sphere `Sⁿ` of `ℝⁿ⁺¹`: the inner product of two tangent vectors
is that of their images in `ℝⁿ⁺¹` by the derivative of the inclusion.

See more: standard notion (Bär, Differential Geometry (lecture notes, Summer Term 2013), Example 2.2.10;
Nicolaescu, Lectures on the Geometry of Manifolds) -/
noncomputable def roundMetric (n : ℕ) :
    Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => TangentSpace (𝓡 n) x) :=
  haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  { inner x :=
      let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
        mvfderiv (𝓡 n) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → _) x
      let B : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
        innerSL ℝ
      (B.bilinearComp A A :)
    symm _ _ _ := real_inner_comm (F := EuclideanSpace ℝ (Fin (n + 1))) _ _
    pos x _ hv := inner_mvfderiv_coe_pos x hv
    isVonNBounded x := isVonNBounded_setOf_posDef_lt_one (F := EuclideanSpace ℝ (Fin n)) _
      fun _ hv => inner_mvfderiv_coe_pos x hv
    contMDiff := contMDiff_of_eq_inner_mvfderiv contMDiff_coe_sphere fun _ _ _ => rfl }

end Published3.Riemannian

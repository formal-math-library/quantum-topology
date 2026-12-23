import Canon.Manifold.SolidAngle
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The global angular form of a bundle of rank three

An oriented Euclidean vector bundle `E` of rank three with a metric connection has a closed two-form
on its nonzero vectors that restricts to the solid angle form of every fibre. At a vector `x` of `E`
the tangent space of `E` is the sum of the tangent space of the base, lifted horizontally, and the
fibre, so that the form is given by the curvature of the connection at the point below `x`.

## Main definition

* `Published3.globalAngularForm F x`: the form at the vector `x` for the curvature `F`.
-/

noncomputable section

namespace Published3

/-- The **global angular form** of an oriented Euclidean bundle of rank three with a metric
connection, at a nonzero vector `x` of the bundle. A tangent vector at `x` is the pair `(v, ξ)` of
the vector `v` of the base below it and of its vertical part `ξ`, both the fibre and the skew
endomorphisms being `ℝ³` in a positive orthonormal frame. For the curvature `F` of the connection at
the point below `x` the value of the form on `(v, ξ)` and `(v', ξ')` is
`(det (x, ξ, ξ') / ‖x‖³ - ⟨x, F (v, v')⟩ / ‖x‖) / 4π`.

See more: axelrod-singer-chern-simons-perturbation p.12
Convention: minus the form of Axelrod and Singer, so that a fibre's unit sphere has integral one; it is pulled back from the unit vectors `x / ‖x‖`; the vector `a` is the endomorphism `y ↦ a × y`; at `x = 0`, where the source has no form, the value is zero. -/
def globalAngularForm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : W [⋀^Fin 2]→L[ℝ] EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    (W × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ :=
  (Manifold.solidAngleForm x).compContinuousLinearMap (ContinuousLinearMap.snd ℝ W _) -
    (4 * Real.pi * ‖x‖)⁻¹ • ((innerSL ℝ x).compContinuousAlternatingMap F).compContinuousLinearMap
      (ContinuousLinearMap.fst ℝ W _)

end Published3

end

/-
The framed link of the 3-sphere given by a framed link of Euclidean 3-space.
-/
import Canon.Knot.Framed
import Canon.Knot.Stereographic
import Canon.Lasagna.FramedLink
import Canon.Lemmas.Links3.Knot.SphereFraming

/-!
# Framed links of `ℝ³` in the 3-sphere

The space `ℝ³` lies in the 3-sphere, the unit sphere of `ℝ⁴`, as the complement of the pole
`(0, 0, 0, 1)`, by the inverse stereographic projection `Knot.stereoInv`.  A framed link of `ℝ³`
becomes a framed link of the 3-sphere: its points are carried over by this map, and its directions
and framing vectors by the differential of this map.

## Main definitions

* `Published3.FramedLink.toSphere L`: the framed link of the 3-sphere given by the framed link `L`
  of `ℝ³`.
-/

open scoped Manifold

noncomputable section

namespace Published3.FramedLink

/-- A framed link `L` of `ℝ³` seen as a framed link of the 3-sphere `S³ = ℝ³ ∪ {∞}`.  Let `σ` be
the inverse stereographic projection from `ℝ³` to the unit sphere of `ℝ⁴`.  The directions of the
new link are the images of the positive multiples of the velocities of `L` under the differential
of `σ`, and its framing vectors are the images of the vectors of the field of `L` under the same
differential.  So the new link runs through the points `σ x`, for the points `x` of `L`, in the
direction carried over from `L`.

See more: lyubashenko-invariants-mcg p.52
See more: standard textbooks
Convention: the second source carries the points and the orientations of a link to the sphere by `σ`, from the pole `(0, 0, 0, 1)`; a framing is a nowhere tangent field, carried over by the differential of `σ`; the link of the sphere is kept without numbering and parametrisation. -/
def toSphere {n : ℕ} (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) : Lasagna.SphereLink where
  tangents := {w | ∃ i t, ∃ a : ℝ, 0 < a ∧
    w = tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨L.toFun i t, a • deriv (L.toFun i) t⟩}
  framing := {w | ∃ i t,
    w = tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨L.toFun i t, L.framing i t⟩}
  exists_parametrization' := exists_sphere_parametrization L

end Published3.FramedLink

end

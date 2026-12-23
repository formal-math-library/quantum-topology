import Canon.FloerAnalysis.Domain

/-!
# Embedded polygons of two families of curves

A domain of two families of curves on a surface is an embedded polygon when its coefficients are
zero and one and the regions of coefficient one make up a closed disc all of whose corners are
convex.  The empty embedded polygons of Heegaard Floer homology, `FloerAnalysis.IsEmptyPolygon`, are
the embedded polygons that join two generators and contain no basepoint and no point of a generator.

A domain is given by the function `f : S → ℤ` of its coefficients, of which only the values off the
curves matter.
-/

namespace Published2.EmbeddedPolygon

open FloerAnalysis

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- The point `p` is a *convex corner* of the domain `f` with coefficients zero and one: a crossing
of the two families of curves `a`, `b` at which the mean of the four coefficients around it is one
quarter.  So exactly one of the four quarters at `p` belongs to the domain, and the angle of the
domain at `p` is a right angle.

See more: sarkar-wang-algorithm-heegaard-floer p.5
Convention: the condition on the mean is written for every function `f`; only for coefficients zero and one does it single out the corners with one quarter in the domain. -/
def IsConvexCorner (a b : Fin d → Set S) (f : S → ℤ) (p : S) : Prop :=
  IsCrossing a b p ∧ pointMeasureAt a b f p = 1 / 4

/-- The domain `f` is an *embedded `2n`-gon* of the two families of curves `a`, `b`: it is a
combination of regions with coefficients zero and one, the closure of the regions of coefficient one
is an embedded closed disc with `2n` convex corners, and no crossing is a concave corner, one with
three of its quarters in the disc.  For `n = 1` these are the embedded lunes.

See more: standard notion (polygons with convex corners of two families of curves; for n = 1 the embedded lunes of V. de Silva, J. W. Robbin and D. A. Salamon, Combinatorial Floer Homology)
See more: sarkar-wang-algorithm-heegaard-floer p.5
Convention: the page defines the empty embedded polygons, which moreover join two generators and contain no basepoint and no point of a generator; these are `FloerAnalysis.IsEmptyPolygon`. -/
def IsEmbeddedPolygon (a b : Fin d → Set S) (n : ℕ) (f : S → ℤ) : Prop :=
  (∀ R ∈ regions a b, ∀ p ∈ R, ∀ q ∈ R, f p = f q) ∧
    (∀ p ∈ offCurves a b, f p = 0 ∨ f p = 1) ∧
    Nonempty (↥(closure {p ∈ offCurves a b | f p = 1}) ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧
    {p | IsConvexCorner a b f p}.encard = (2 * n : ℕ) ∧
    ∀ p, IsCrossing a b p → pointMeasureAt a b f p ≠ 3 / 4

end Published2.EmbeddedPolygon

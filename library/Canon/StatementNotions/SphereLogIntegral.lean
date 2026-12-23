/-
The logarithm of the Kontsevich integral of a knot in the 3-sphere.
-/
import Canon.Knot.Sphere
import Canon.Kontsevich.LoopExpansion
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# The logarithm of the Kontsevich integral in the 3-sphere

The Kontsevich integral is computed on knots of `ℝ³ = ℂ × ℝ`.  A knot of the 3-sphere
`S³ = ℝ³ ∪ {∞}` can be moved off the point at infinity, and the knots of `ℝ³` that come out are
isotopic there.  So the integral and its logarithm are invariants of knots of the 3-sphere.

## Main definitions

* `StatementNotions.sphereLogIntegral K`: the logarithm `log Z(K)` of the Kontsevich integral of a
  knot `K` of the 3-sphere.
-/

open scoped Manifold

noncomputable section

namespace StatementNotions

/-- The logarithm `log Z(K)` of the Kontsevich integral of a knot `K` of the 3-sphere
`S³ = ℝ³ ∪ {∞}` with framing zero, a series of open Jacobi diagrams: the series
`Kontsevich.openLogIntegral k` of a knot `k` of `ℝ³` whose image `Knot.Link.toSphere` in the
sphere is isotopic to `K`.  There is such a knot of `ℝ³` (`Knot.Link.exists_isotopic_toSphere`),
two of them are isotopic in `ℝ³` (`Knot.Link.isotopic_of_isotopic_toSphere_both`), and isotopic
knots have the same series, so the value does not depend on the knot chosen.

See more: garoufalidis-rozansky-loop-expansion-kontsevich p.6
See more: garoufalidis-rozansky-loop-expansion-kontsevich p.4
Convention: the integral is that of knots of the 3-sphere, with value `1` on the unknot, as additivity needs; the framing is zero and the coefficients are complex; the 3-sphere is oriented as the boundary of the unit ball, so that the inverse stereographic projection from `ℝ³` preserves orientation. -/
def sphereLogIntegral (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    GradedCompletion (Jacobi.TangleSpace.degreePart ℂ fun _ : Unit => Jacobi.SiteKind.asterisk) :=
  have h : ∃ k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, K.IsotopicB k.toSphere :=
    K.exists_isotopic_toSphere
  Kontsevich.openLogIntegral h.choose

end StatementNotions

end

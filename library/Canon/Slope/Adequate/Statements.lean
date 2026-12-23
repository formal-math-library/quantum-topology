/-
Jones slopes of knots with adequate diagrams.
-/
import Canon.LinkPoly.ColoredJonesRatio
import Canon.Slope.JonesSlope
import Canon.Slope.BoundarySlope
import Canon.Diagram.Presents
import Canon.Diagram.Adequate
import Canon.Knot.Standard
import Canon.Manifold.Orientation.Sphere

/-!
# Jones slopes of adequate knots

For a knot with an `A`-adequate diagram the sequence `4 j*(n) / n²` of lowest degrees of the
reduced coloured Jones polynomials converges to a boundary slope of the knot, and for a
`B`-adequate diagram the sequence `4 j(n) / n²` of highest degrees does.  A non-trivial knot with
an adequate diagram has exactly two Jones slopes, both integers and both boundary slopes.
-/

open scoped Manifold Topology
open Filter

namespace Slope

/-- Let `(D, o)` be a diagram of a knot `K` in the 3-sphere and let `j*(n)` and `j(n)` be the
lowest and the highest power of `q` in the reduced coloured Jones polynomial of colour `n`.  If
`D` is `A`-adequate, the sequence `4 * j*(n) / n ^ 2` converges and its limit is a boundary slope
of `K`.  If `D` is `B`-adequate, the sequence `4 * j(n) / n ^ 2` converges and its limit is a
boundary slope of `K`.

Catalogue: qt-thm-slope-conjecture-for-a-adequate-and-b-adequate-diagrams
First proved or stated (we believe): Futer, Kalfagianni, Purcell (2010), Slopes and colored Jones polynomials of adequate knots; Garoufalidis (2009), The Jones slopes of a knot [earlier, alternating knots]. -/
theorem tendsto_qDegree_of_adequate
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (D : Diagram.PD) (o : D.Orientation) (hD : D.IsDiagramOfSphere o K) :
    (D.IsAAdequate → ∃ a b : ℤ, b ≠ 0 ∧
      Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K a b ∧
      Tendsto (fun n : ℕ =>
        4 * ((LinkPoly.minQDegree (LinkPoly.coloredJonesRatio D o n) : ℚ) : ℝ) / (n : ℝ) ^ 2)
        atTop (𝓝 ((a : ℝ) / b))) ∧
    (D.IsBAdequate → ∃ a b : ℤ, b ≠ 0 ∧
      Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K a b ∧
      Tendsto (fun n : ℕ =>
        4 * ((LinkPoly.maxQDegree (LinkPoly.coloredJonesRatio D o n) : ℚ) : ℝ) / (n : ℝ) ^ 2)
        atTop (𝓝 ((a : ℝ) / b))) := sorry

/-- Let `K` be a knot in the 3-sphere that is not trivial and has an adequate diagram, and let
`j(n)` and `j*(n)` be the highest and the lowest power of `q` in its reduced coloured Jones
polynomial of colour `n`, computed from a diagram `(D, o)` of `K`.  Then the Jones slopes of `K`,
the cluster points of `4 * j(n) / n ^ 2` together with those of `4 * j*(n) / n ^ 2`, are exactly
two numbers, both are integers and both are boundary slopes of `K`.  Replacing the colour `n` by
`n + 1` does not change either set of cluster points.

Catalogue: qt-cor-nontrivial-adequate-knot-has-two-integer-jones-slopes
First proved or stated (we believe): Futer, Kalfagianni, Purcell (2011), Slopes and colored Jones polynomials of adequate knots. -/
theorem jonesSlopes_of_adequate_knot
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : ¬ K.IsotopicB Knot.unknot.toSphere)
    (hA : ∃ (D₀ : Diagram.PD) (o₀ : D₀.Orientation), D₀.IsDiagramOfSphere o₀ K ∧ D₀.IsAdequate)
    (D : Diagram.PD) (o : D.Orientation) (hD : D.IsDiagramOfSphere o K) :
    (∃ s t : ℤ, s ≠ t ∧
      jonesSlopes D o ∪ lowerJonesSlopes D o = {(s : ℝ), (t : ℝ)} ∧
      Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K s 1 ∧
      Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K t 1) ∧
    {x : ℝ | MapClusterPt x atTop fun n : ℕ =>
        4 * ((LinkPoly.maxQDegree (LinkPoly.coloredJonesRatio D o (n + 1)) : ℚ) : ℝ) /
          (n : ℝ) ^ 2} = jonesSlopes D o ∧
    {x : ℝ | MapClusterPt x atTop fun n : ℕ =>
        4 * ((LinkPoly.minQDegree (LinkPoly.coloredJonesRatio D o (n + 1)) : ℚ) : ℝ) /
          (n : ℝ) ^ 2} = lowerJonesSlopes D o := sorry

end Slope

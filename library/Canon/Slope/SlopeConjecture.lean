/-
The slope conjecture for a knot.
-/
import Canon.LinkPoly.ColoredJones
import Canon.LinkPoly.QDegree
import Canon.Slope.BoundarySlope
import Canon.Diagram.Presents
import Canon.Manifold.Orientation.Sphere
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# The slope conjecture for a knot

The coloured Jones polynomials of a knot `K` of the 3-sphere, with the value `[n]` on the unknot,
have a highest and a lowest power of `q`, which grow at most quadratically with the colour `n`.
Dividing them by `n ^ 2 / 4` and taking cluster points gives two sets of real numbers, the Jones
slopes of `K`.  The knot satisfies the slope conjecture when all these numbers are boundary slopes
of `K`.

The polynomials are computed from an oriented diagram of the knot, and the condition is asked of
every diagram of `K`.

## Main definitions

* `Slope.degreeSlopes`, `Slope.lowerDegreeSlopes`: the two sets of Jones slopes read off an
  oriented diagram, from the coloured Jones polynomials with the value `[n]` on the unknot.
* `Knot.SatisfiesSlopeConjecture`: the knot satisfies the slope conjecture.
-/

open scoped Manifold

namespace Slope

/-- The cluster points of the sequence `4 / n ^ 2 * δ(n)`, where `δ(n)` is the highest power of
`q` in the `n`-th coloured Jones polynomial of the oriented diagram `(D, o)`, the polynomial with
the value `[n]` on the round circle. -/
def degreeSlopes (D : Diagram.PD) (o : D.Orientation) : Set ℝ :=
  {x | MapClusterPt x Filter.atTop fun n : ℕ =>
    4 / (n : ℝ) ^ 2 *
      ((LinkPoly.maxQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) : ℚ) : ℝ)}

/-- The cluster points of the sequence `4 / n ^ 2 * δ*(n)`, where `δ*(n)` is the lowest power of
`q` in the `n`-th coloured Jones polynomial of the oriented diagram `(D, o)`, the polynomial with
the value `[n]` on the round circle. -/
def lowerDegreeSlopes (D : Diagram.PD) (o : D.Orientation) : Set ℝ :=
  {x | MapClusterPt x Filter.atTop fun n : ℕ =>
    4 / (n : ℝ) ^ 2 *
      ((LinkPoly.minQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) : ℚ) : ℝ)}

end Slope

namespace Knot

/-- The knot `K` of the 3-sphere, with its standard orientation, satisfies the slope conjecture.

For an oriented diagram `(D, o)` of `K` and a colour `n`, let `J(n)` be the `n`-th coloured Jones
polynomial, with the value `[n]` on the unknot, and let `δ(n)` and `δ*(n)` be the highest and the
lowest power of `q` in it.  The set `js` consists of the cluster points of the real sequence
`4 / n ^ 2 * δ(n)`, and the set `js*` of those of `4 / n ^ 2 * δ*(n)`.  The condition is that
every element `x` of `js` and every element `x` of `js*` is a boundary slope of `K`: it is a
fraction `a / b` of integers with `b ≠ 0` such that `a / b` is a boundary slope of `K`, the
slope of the boundary circles of an essential surface in the exterior of `K`, with the
coefficient of the meridian above that of the longitude.  This is asked of every oriented
diagram of `K`.

See more: kalfagianni-tran-knot-cabling p.2
See more: motegi-takata-slope-graph-knots p.2
See more: kalfagianni-tran-knot-cabling p.1
See more: kalfagianni-tran-knot-cabling p.2
Convention: the polynomial of `K` is computed from an oriented diagram of `K`; it is the same for all of them and every knot has one, so the condition for all diagrams is the condition for one; the sequences have the term `0` at `n = 0`, which does not change their cluster points; the slope `a / b` has the meridian coefficient `a` above the longitude coefficient `b`, and `b ≠ 0` since a real number is a finite slope. -/
def SatisfiesSlopeConjecture
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o K →
    ∀ x ∈ Slope.degreeSlopes D o ∪ Slope.lowerDegreeSlopes D o,
      ∃ a b : ℤ, b ≠ 0 ∧ x = (a : ℝ) / (b : ℝ) ∧
        IsBoundarySlope (Manifold.sphereOrientation 3) K a b

end Knot

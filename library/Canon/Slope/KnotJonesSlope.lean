/-
The Jones slopes of a knot in 3-space.
-/
import Canon.LinkPoly.ColoredJonesRatio
import Canon.Diagram.Presents
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# The Jones slopes of a knot

For a knot `K` in 3-space let `J_{K,n}` be its coloured Jones polynomial for the representation
of dimension `n + 1`, with the value `1` on the unknot, and let `δ_K(n)` be the highest power of
`q` in it.  The Jones slopes of `K` are the cluster points of the sequence `2 δ_K(n) / n²`.

## Main definition

* `Knot.jonesSlopes K`: the set `js_K` of Jones slopes of the knot `K`.
-/

open scoped Manifold

namespace Knot

/-- The set `js_K ⊆ ℝ` of Jones slopes of a knot `K` in 3-space: the cluster points of the
sequence `x_n = 2 δ_K(n) / n²`, where `δ_K(n)` is the highest power of `q` in the coloured Jones
polynomial `J_{K,n}` of `K`, the polynomial of the representation of dimension `n + 1` that has
the value `1` on the unknot, so that `J_{K,1}` is the Jones polynomial.  The polynomials are read
off an oriented diagram of `K`: a real number belongs to the set when it is a cluster point of
the sequence computed from some diagram of `K`.

See more: garoufalidis-jones-slopes p.2
See more: garoufalidis-jones-slopes p.3
Convention: `J_{K,n}` is the reduced coloured Jones polynomial of colour `n + 1` of a diagram of `K`, with `q = A ^ (-4)` for the variable `A` of the bracket; the term `x_0` is `0` and plays no role; all diagrams of `K` give the same polynomials. -/
def jonesSlopes (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) : Set ℝ :=
  {x | ∃ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o K ∧
    MapClusterPt x Filter.atTop fun n : ℕ =>
      2 * ((LinkPoly.maxQDegree (LinkPoly.coloredJonesRatio D o (n + 1)) : ℚ) : ℝ) / (n : ℝ) ^ 2}

end Knot

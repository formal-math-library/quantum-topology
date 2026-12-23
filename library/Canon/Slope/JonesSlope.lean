/-
The Jones slopes of a knot, from a diagram.
-/
import Canon.LinkPoly.ColoredJonesRatio
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Jones slopes

The highest and the lowest power of `q` in the `n`-th coloured Jones polynomial of a knot grow
quadratically in `n`.  The Jones slopes of the knot are the cluster points of these degrees
divided by `n ^ 2 / 4`: one set `js_K` for the highest degrees and one set `js*_K` for the lowest.

## Main definitions

* `Slope.jonesSlopes`: the set `js_K`, from the highest degrees.
* `Slope.lowerJonesSlopes`: the set `js*_K`, from the lowest degrees.
-/

namespace Slope

/-- The set `js_K` of Jones slopes of a knot `K`, read off an oriented diagram `D` of `K`: the
cluster points of the sequence `4 * δ(n) / n ^ 2`, where `δ(n)` is the highest power of `q` in
the coloured Jones polynomial of `K` of colour `n`, the polynomial with the value `1` on the
unknot that is the Jones polynomial for `n = 2`.

See more: motegi-takata-slope-graph-knots p.1
See more: kalfagianni-tran-knot-cabling p.2
Convention: `n` is the dimension of the colour and the unknot has value `1`, as in Motegi–Takata; the set is the same for Kalfagianni–Tran's unknot value, the quantum integer of `n`, which changes `δ(n)` by a term linear in `n`, and for the colour shifted by one; Garoufalidis's `js_K` is the set of its halves -/
def jonesSlopes (D : Diagram.PD) (o : D.Orientation) : Set ℝ :=
  {x | MapClusterPt x Filter.atTop fun n : ℕ =>
    4 * ((LinkPoly.maxQDegree (LinkPoly.coloredJonesRatio D o n) : ℚ) : ℝ) / (n : ℝ) ^ 2}

/-- The set `js*_K` of Jones slopes of a knot `K`, read off an oriented diagram `D` of `K`: the
cluster points of the sequence `4 * δ*(n) / n ^ 2`, where `δ*(n)` is the lowest power of `q` in
the coloured Jones polynomial of `K` of colour `n`, the polynomial with the value `1` on the
unknot that is the Jones polynomial for `n = 2`.

See more: motegi-takata-slope-graph-knots p.1
See more: kalfagianni-tran-knot-cabling p.2
Convention: `n` is the dimension of the colour and the unknot has value `1`, as in Motegi–Takata; the set is the same for Kalfagianni–Tran's unknot value, the quantum integer of `n`, which changes `δ*(n)` by a term linear in `n`, and for the colour shifted by one; Garoufalidis's `js*_K` is the set of its halves -/
def lowerJonesSlopes (D : Diagram.PD) (o : D.Orientation) : Set ℝ :=
  {x | MapClusterPt x Filter.atTop fun n : ℕ =>
    4 * ((LinkPoly.minQDegree (LinkPoly.coloredJonesRatio D o n) : ℚ) : ℝ) / (n : ℝ) ^ 2}

end Slope

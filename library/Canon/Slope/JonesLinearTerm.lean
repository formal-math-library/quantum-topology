/-
The linear terms of the highest degrees of the coloured Jones polynomials of a knot.
-/
import Canon.LinkPoly.ColoredJones
import Canon.LinkPoly.QDegree
import Canon.Slope.QuasiPolynomial
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# The linear Jones terms

For large colours `n` the highest power of `q` in the coloured Jones polynomial of a knot is a
quadratic quasi-polynomial `a(n) n² + b(n) n + c(n)`.  The numbers `4 a(n)` are its Jones slopes.
Kalfagianni and Tran call `jx_K` the set of cluster points of the numbers `2 b(n)`, which the
strong slope conjecture compares with Euler characteristics of essential surfaces.

## Main definition

* `Slope.jonesLinearTerms D o`: the set `jx_K`, read off an oriented diagram of `K`.
-/

namespace Slope

/-- The set `jx_K` of linear Jones terms of a knot `K`, read off an oriented diagram `(D, o)` of
`K`.  Let `δ(n)` be the highest power of `q` in the `n`-th coloured Jones polynomial, with the
value `[n]` on the unknot, and let `a(n) * n ^ 2 + b(n) * n + c(n)` be a quadratic quasi-polynomial
that equals `δ(n)` for large `n`.  The set consists of the cluster points of the sequence
`2 * b(n)`; as `b` is periodic, these are its values.

See more: kalfagianni-tran-knot-cabling p.3
Convention: `n` is the dimension of the colour and the unknot has the value `[n]`, which matters for the linear term; the polynomial is that of the diagram; the set is empty if the degrees are not eventually a quadratic quasi-polynomial, which by Garoufalidis happens for no knot. -/
def jonesLinearTerms (D : Diagram.PD) (o : D.Orientation) : Set ℝ :=
  {x | ∃ P : QuadraticQuasiPolynomial,
    (∀ᶠ n : ℕ in Filter.atTop,
      LinkPoly.maxQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = P.eval n) ∧
    MapClusterPt x Filter.atTop fun n : ℕ => ((2 * P.b n : ℚ) : ℝ)}

end Slope

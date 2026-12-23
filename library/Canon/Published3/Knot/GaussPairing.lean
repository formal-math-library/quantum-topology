/-
The linking integral of Gauss for chains of curves.
-/
import Canon.Published3.Knot.GaussLinkingIntegral

/-!
# The pairing of Gauss on chains of curves

The linking integral of Gauss extends to formal sums of curves with integer coefficients. On cycles,
sums of closed curves, it gives their linking number; a closed curve may also be written as the sum
of the arcs into which it is cut.

## Main definitions

* `Published3.gaussLinkingPairing c d`: the value of the pairing on the chains `c` and `d`.
-/

noncomputable section

namespace Published3

/-- The pairing of Gauss of two chains of curves in `ℝ³`, formal sums `∑ m_i A_i` and `∑ n_j B_j` of
curves defined on the unit interval with integer coefficients: the real number
`∑ m_i n_j lk(A_i, B_j)`, where `lk` is the linking integral of Gauss. It is the bilinear extension
of the linking integral.

Original citation: Rolfsen, Knots and Links.
See more: Bright, Anosova, Kurlin, A formula for the linking number in terms of isometry invariants of
straight line segments, arXiv:2011.04631, Definition 1; Sossinsky, Topology-2, 10.5; Chmutov,
Duzhin, Mostovoy, Introduction to Vassiliev Knot Invariants, arXiv:1103.5628
Convention: a curve is a map of `ℝ` of which the integral uses the values on the unit interval; it need not be closed; the pairing is meant for continuously differentiable curves, those of `c` disjoint from those of `d`. -/
def gaussLinkingPairing (c d : (ℝ → EuclideanSpace ℝ (Fin 3)) →₀ ℤ) : ℝ :=
  c.sum fun A m => d.sum fun B n => m * n * gaussLinkingIntegral A B

end Published3

end

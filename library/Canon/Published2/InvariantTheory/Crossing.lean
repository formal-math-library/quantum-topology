/-
Crossings of a perfect matching of linearly ordered points.
-/
import Canon.Published2.InvariantTheory.Contraction

/-!
# Crossings of a perfect matching

A perfect matching of points on a line is drawn by arcs on one side of the line.  Two arcs cross
when their ends alternate.  The number of crossings gives the sign of the matching in the expansion
of a Pfaffian.

## Main definition

* `Published2.InvariantTheory.PerfectMatching.IsCrossing σ a b`: the edges of `a` and `b` cross.
-/

namespace Published2.InvariantTheory.PerfectMatching

/-- Two edges of the perfect matching `σ` of linearly ordered points **cross**, and `a` and `b` are
their smaller ends, in this order: the four ends come in the order `a < b < σ a < σ b`.

See more: standard notion (J. R. Stembridge, Nonintersecting paths, pfaffians, and plane partitions, 1990)
Convention: each crossing is counted for one ordered pair `(a, b)` only. -/
def IsCrossing {ι : Type*} [LinearOrder ι] (σ : PerfectMatching ι) (a b : ι) : Prop :=
  a < b ∧ b < σ.partner a ∧ σ.partner a < σ.partner b

end Published2.InvariantTheory.PerfectMatching

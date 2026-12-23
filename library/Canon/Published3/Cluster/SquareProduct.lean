/-
The square product of two alternating quivers.
-/
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The square product of quivers

A finite quiver without loops and oriented 2-cycles is given by its exchange matrix `B`: the entry
`B i j` is the number of arrows from `i` to `j` minus the number of arrows from `j` to `i`.  The
quiver is *alternating* when each of its vertices is a source or a sink.

## Main definition

* `Published3.Cluster.squareProduct B C`: the square product of two alternating quivers.
-/

namespace Published3.Cluster

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The **square product** `Q □ Q'` of two alternating quivers, as an exchange matrix on the pairs
of their vertices.  Take a copy `{i} × Q'` of `Q'` for every vertex `i` of `Q` and a copy `Q × {a}`
of `Q` for every vertex `a` of `Q'`, and reverse the arrows of `{i} × Q'` when `i` is a sink and
those of `Q × {a}` when `a` is a source.  Then every square given by an arrow of `Q` and an arrow
of `Q'` is an oriented cycle.  This is the product of Dynkin quivers of Fomin, Shapiro and
Thurston.

See more: fomin-shapiro-thurston-triangulated-surfaces p.47
See more: standard notion (square product; Keller, The periodicity conjecture for pairs of Dynkin diagrams)
Convention: stated for all square integer matrices; a vertex without arrows counts as a sink of the first factor and as a source of the second. -/
def squareProduct (B : Matrix V V ℤ) (C : Matrix W W ℤ) : Matrix (V × W) (V × W) ℤ :=
  Matrix.of fun p r =>
    if p.1 = r.1 then (if ∀ j, B p.1 j ≤ 0 then -C p.2 r.2 else C p.2 r.2)
    else if p.2 = r.2 then (if ∀ b, 0 ≤ C p.2 b then -B p.1 r.1 else B p.1 r.1)
    else 0

end Published3.Cluster

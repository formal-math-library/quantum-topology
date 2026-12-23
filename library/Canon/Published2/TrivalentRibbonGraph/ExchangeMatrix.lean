/-
The exchange matrix of a trivalent ribbon graph.
-/
import Canon.FockGoncharov.RibbonGraph
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The exchange matrix of a trivalent ribbon graph

The trivalent ribbon graphs of an open surface are seeds of a cluster ensemble. Their edges are the
indices, and the exchange matrix records which edge follows which at the vertices.

## Main definition

* `Published2.TrivalentRibbonGraph.exchangeMatrix Γ`: the exchange matrix of `Γ`.
-/

namespace Published2

namespace TrivalentRibbonGraph

variable {E : Type*} [DecidableEq E]

/-- The *exchange matrix* `ε` of a trivalent ribbon graph `Γ`, with rows and columns indexed by the
edges. The entry at the edges `e` and `f` counts the pairs of an end of `e` and an end of `f` at a
common vertex: with the sign `+` those in which the end of `f` comes right after the end of `e` in
the cyclic order of the vertex, with the sign `-` those in which it comes right before it.

So the row of `e` is `1` at the edges that follow the two ends of `e` and `-1` at those that precede
them, with repetitions added up.

See more: fock-goncharov-cluster-ensembles p.27
See more: fock-goncharov-cluster-ensembles p.28
Convention: `Γ.rot` is the orientation of the surface; both ends of a loop are counted; infinite graphs are allowed, as for the tree on p.30. -/
def exchangeMatrix (Γ : FockGoncharov.TrivalentRibbonGraph E) : Matrix E E ℤ :=
  Matrix.of fun e f => ∑ b,
    ((if (Γ.rot (e, b)).1 = f then 1 else 0) - if (Γ.rot.symm (e, b)).1 = f then 1 else 0)

end TrivalentRibbonGraph

end Published2

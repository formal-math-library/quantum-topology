import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Set.Card

/-!
# Spoke graphs

A spoke graph, also called a starlike tree or a spider, is a tree in which at most one vertex, the
centre, has more than two neighbours. It consists of the centre and of paths, its arms, which start
there. The Dynkin diagrams of type `A`, `D` and `E`, their extended forms of type `E` and many
principal graphs of subfactors of small index are spoke graphs.

## Main definitions

* `Published3.spokeGraph a`: the graph `S(a₁, a₂, …)` with a centre and an arm of `a i` edges for
  each index `i`.
* `Published3.IsSpokeGraph G c`: the graph `G` is a spoke graph with centre `c`.
-/

namespace Published3

/-- The vertices of the spoke graph with arms of `a i` edges: the centre `none` and, for each arm
`i` and each `k < a i`, the vertex `⟨i, k⟩` at distance `k + 1` from the centre. -/
abbrev SpokeVertex {ι : Type*} (a : ι → ℕ∞) :=
  Option (Σ i, {k : ℕ // (k : ℕ∞) < a i})

/-- The spoke graph `S(a₁, a₂, …)` with one arm for each index `i`, of `a i` edges. The centre
`none` is joined to the first vertex `⟨i, 0⟩` of each arm, and the vertex `⟨i, k⟩` at distance
`k + 1` from the centre to the next vertex `⟨i, k + 1⟩` of its arm.

See more: amp-classification-subfactors-index p.69
Convention: any number of arms in place of four, and arms may be infinite; an arm without edges has no vertex besides the centre. -/
def spokeGraph {ι : Type*} (a : ι → ℕ∞) : SimpleGraph (SpokeVertex a) :=
  SimpleGraph.fromRel fun v w => ∃ q, w = some q ∧
    ((v = none ∧ q.2.1 = 0) ∨ ∃ p, v = some p ∧ p.1 = q.1 ∧ p.2.1 + 1 = q.2.1)

/-- The graph `G` is a spoke graph with centre `c`: it is a tree, and every vertex other than `c`
has at most two neighbours. The neighbours of `c` are the first vertices of the arms.

See more: amp-classification-subfactors-index p.69
Convention: the centre may have any number of neighbours in place of four, also fewer than three, so that a path is a spoke graph about each of its vertices; the graph may be infinite. -/
def IsSpokeGraph {V : Type*} (G : SimpleGraph V) (c : V) : Prop :=
  G.IsTree ∧ ∀ v, v ≠ c → (G.neighborSet v).encard ≤ 2

end Published3

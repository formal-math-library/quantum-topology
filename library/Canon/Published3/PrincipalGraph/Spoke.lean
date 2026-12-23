/-
Spoke graphs as principal graphs, and the principal graph of the subfactor `3^(ℤ/4ℤ)`.
-/
import Canon.Lemmas.Links3.Graph.SpokeGraph
import Canon.PrincipalGraph.Pointed

/-!
# Spoke graphs as principal graphs

Many principal graphs of subfactors of small index are spoke graphs with finite arms, pointed at the
end of an arm, and are named by the lengths of the arms, such as `3333` and `4442`, both of index
`3 + √5`.

## Main definitions

* `Published3.pointedSpokeGraph a i`: the spoke graph with arms of `a j` edges, pointed at the end
  of the arm `i`.
* `Published3.izumiCyclicGraph`: the principal graph of Izumi's subfactor `3^(ℤ/4ℤ)` that is not a
  spoke graph; its partner is `3333`.
-/

namespace Published3

variable {ι : Type*} [DecidableEq ι]

/-- The vertices of a spoke graph with finite arms, numbered along the arms. -/
def spokeVertex (a : ι → ℕ) : Option (Σ j, Fin (a j)) → SpokeVertex fun j => (a j : ℕ∞) :=
  Option.map fun v => ⟨v.1, v.2, Nat.cast_lt.2 v.2.2⟩

instance (a : ι → ℕ) :
    DecidableRel ((spokeGraph fun j => (a j : ℕ∞)).comap (spokeVertex a)).Adj := fun v w =>
  match v, w, SpokeGraph.spokeGraph_adj _ (spokeVertex a v) (spokeVertex a w) with
  | none, none, _ => isFalse (SimpleGraph.irrefl _)
  | none, some w, h => decidable_of_iff (w.2.val = 0) h.symm
  | some v, none, h => decidable_of_iff (v.2.val = 0) h.symm
  | some v, some w, h =>
    decidable_of_iff (v.1 = w.1 ∧ (v.2.val + 1 = w.2.val ∨ w.2.val + 1 = v.2.val)) h.symm

/-- The spoke graph with a finite arm of `a j` edges for every index `j`, pointed at the end of the
arm `i`, which is a longest one if it is a principal graph.  The centre is `none`, and `⟨j, k⟩` is
the vertex of the arm `j` at distance `k + 1` from the centre.

See more: amp-classification-subfactors-index p.69
Convention: any number of arms is allowed, and an arm may have no edges; the source has four arms with at least one edge each. -/
def pointedSpokeGraph (a : ι → ℕ) (i : ι) : PointedGraph (Option (Σ j, Fin (a j))) :=
  PointedGraph.ofSimpleGraph ((spokeGraph fun j => (a j : ℕ∞)).comap (spokeVertex a))
    (if h : a i = 0 then none else some ⟨i, ⟨a i - 1, Nat.sub_one_lt h⟩⟩)

/-- The principal graph of Izumi's subfactor `3^(ℤ/4ℤ)` of index `3 + √5` that is not a spoke
graph.  It has eleven vertices: the path `0 - 1 - ⋯ - 6`, a leaf `7` joined to `3`, and a vertex
`8` joined to `3` and to the two leaves `9` and `10`.  The base vertex is `0`.  The other graph of
the pair is the spoke graph `3333`.

See more: amp-classification-subfactors-index p.71 -/
def izumiCyclicGraph : PointedGraph (Fin 11) :=
  PointedGraph.ofSimpleGraph (SimpleGraph.fromRel fun v w : Fin 11 =>
    (v, w) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (3, 7), (3, 8), (8, 9), (8, 10)]) 0

end Published3

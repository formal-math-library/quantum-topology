import Canon.Published3.PrincipalGraph.GraphPair
import Canon.Published3.PrincipalGraph.Spoke

/-!
# The graph pair of the 4442 subfactor

## Main definition

* `Published3.Subfactor.pair4442`: two copies of the spoke graph `4442` with their duality data.
-/

namespace Published3.Subfactor

/-- The vertices of the spoke graph `4442`: the centre, and those of the four arms. -/
abbrev Vertex4442 : Type :=
  Option (Σ i, Fin ((![4, 4, 4, 2] : Fin 4 → ℕ) i))

/-- The symmetry of the spoke graph `4442` that exchanges the two arms of four edges without the
base vertex. -/
def exchangeArms : Vertex4442 → Vertex4442
  | some ⟨1, k⟩ => some ⟨2, k⟩
  | some ⟨2, k⟩ => some ⟨1, k⟩
  | v => v

/-- The **graph pair of the 4442 subfactor** of index `3 + √5`, with its duality data. Both graphs
are the spoke graph `4442`. The dual of a vertex at even distance from the centre is its image
under the exchange of two arms of four edges, and lies in the same graph; the dual of a vertex at
odd distance is the same vertex of the other graph.

See more: amp-classification-subfactors-index p.76
See more: amp-classification-subfactors-index p.13 -/
def pair4442 : GraphPair fun _ => Vertex4442 where
  graph _ := pointedSpokeGraph ![4, 4, 4, 2] 0
  depth _ v := v.elim 4 fun p => if p.1 = 0 then 3 - p.2 else 5 + p.2
  dual x := if x.2.all fun p => p.2.val % 2 = 1 then ⟨x.1, exchangeArms x.2⟩ else ⟨!x.1, x.2⟩
  depth_eq_zero := by decide +kernel
  depth_adj := by decide +kernel
  exists_lower := by decide +kernel
  dual_dual := by decide +kernel
  depth_dual := by decide +kernel
  dual_fst := by decide +kernel

end Published3.Subfactor

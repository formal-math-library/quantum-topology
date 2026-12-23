import Canon.Published3.PrincipalGraph.GraphPair
import Canon.Published3.Subfactor.TwoDTwoGraph

/-!
# The graph pair of the 2D2 subfactor

## Main definition

* `Published3.Subfactor.twoDTwoPair`: the two principal graphs with their duality data.
-/

namespace Published3.Subfactor

/-- The **graph pair of the 2D2 subfactor** of index `3 + √5`, with its duality data. In the graph
with ten vertices, the two vertices of depth four and valence two are dual to each other, and all
other vertices of even depth are self-dual, in both graphs. The vertices of odd depth are dual to
those of the same depth in the other graph, in the order of their numbers.

See more: amp-classification-subfactors-index p.73 -/
def twoDTwoPair : GraphPair fun s => Fin (cond s 9 7 + 1) where
  graph
    | true => twoDTwoGraph
    | false => twoDTwoDualGraph
  depth
    | true => ![0, 1, 2, 3, 3, 4, 4, 4, 4, 5]
    | false => ![0, 1, 2, 3, 3, 4, 5, 6]
  dual
    | ⟨true, v⟩ => ![⟨true, 0⟩, ⟨false, 1⟩, ⟨true, 2⟩, ⟨false, 3⟩, ⟨false, 4⟩, ⟨true, 5⟩, ⟨true, 7⟩,
        ⟨true, 6⟩, ⟨true, 8⟩, ⟨false, 6⟩] v
    | ⟨false, v⟩ => ![⟨false, 0⟩, ⟨true, 1⟩, ⟨false, 2⟩, ⟨true, 3⟩, ⟨true, 4⟩, ⟨false, 5⟩,
        ⟨true, 9⟩, ⟨false, 7⟩] v
  depth_eq_zero := by decide
  depth_adj := by decide
  exists_lower := by decide
  dual_dual := by decide
  depth_dual := by decide
  dual_fst := by decide

end Published3.Subfactor

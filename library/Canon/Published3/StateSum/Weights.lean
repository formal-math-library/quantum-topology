/-
Weights for state sums on triangulated 3-manifolds.
-/
import Mathlib.Tactic.TypeStar

/-!
# Weights for state sums

A state sum on a triangulated 3-manifold is a sum over the colourings of the edges.  A colouring
contributes the product of the weights of the coloured edges, triangles and tetrahedra.

## Main definition

* `Published3.StateSumWeights K J`: weights in `K` for edges coloured by the elements of `J`.
-/

namespace Published3

/-- Weights for a state sum on triangulated 3-manifolds with colours in `J` on the edges: an
element of `K` for every coloured edge, every triangle with coloured edges and every tetrahedron
with coloured edges.  The weights of triangles and tetrahedra do not depend on the order of the
vertices.

See more: standard textbooks -/
structure StateSumWeights (K J : Type*) where
  /-- The weight of an edge of the colour `i`. -/
  edge (i : J) : K
  /-- The weight of a triangle whose edges have the colours `i`, `j` and `k`. -/
  triangle (i j k : J) : K
  /-- The weight `|i j k; l m n|` of a tetrahedron: the edges of one face have the colours `i`, `j`
  and `k`, and the edges opposite to these the colours `l`, `m` and `n`. -/
  tetrahedron (i j k l m n : J) : K
  /-- The weight of a triangle does not change when its first two edges are exchanged. -/
  triangle_swap (i j k : J) : triangle j i k = triangle i j k
  /-- The weight of a triangle does not change when its last two edges are exchanged. -/
  triangle_swap' (i j k : J) : triangle i k j = triangle i j k
  /-- The weight of a tetrahedron does not change when the first two edges of the chosen face are
  exchanged. -/
  tetrahedron_swap (i j k l m n : J) : tetrahedron j i k m l n = tetrahedron i j k l m n
  /-- The weight of a tetrahedron does not change when the last two edges of the chosen face are
  exchanged. -/
  tetrahedron_swap' (i j k l m n : J) : tetrahedron i k j l n m = tetrahedron i j k l m n
  /-- The weight of a tetrahedron does not change when another face is chosen. -/
  tetrahedron_flip (i j k l m n : J) : tetrahedron i m n l j k = tetrahedron i j k l m n

end Published3

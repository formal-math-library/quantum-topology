/-
Square complexes, and those with horizontal and vertical edges.
-/
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Square complexes

A square complex is made of points, edges and squares.  The two ends of every edge are attached to
points, and the boundary of every square is attached to a closed path of four edges.

## Main definitions

* `Published3.SquareComplex P E Q`: a square complex with vertices `P`, edges `E` and squares `Q`.
* `Published3.SquareComplex.IsNonpositivelyCurved X`: the links of the vertices have no short
  circuits.
* `Published3.SquareComplex.IsVH X vertical`: the sides of each square are in turn vertical and
  horizontal.
-/

namespace Published3

/-- A **square complex** with the vertices `P`, the edges `E` and the squares `Q`: a complex of
dimension at most two, whose two-cells are attached along closed paths of four edges.

The edge `e` has the two ends `(e, false)` and `(e, true)`, attached to the vertices `ends e false`
and `ends e true`, which may be equal.  The four sides of the square `q` follow one another around
its boundary.  The side `side q i = (e, b)` is the edge `e`, run through from its end `(e, b)` to
its other end.

See more: standard textbooks -/
structure SquareComplex (P E Q : Type*) where
  /-- The vertices at the two ends of an edge. -/
  ends : E → Bool → P
  /-- The four sides of a square: an edge and the end at which it begins. -/
  side : Q → ZMod 4 → E × Bool
  /-- Each side of a square begins where the side before it ends. -/
  ends_side : ∀ q i, ends (side q (i + 1)).1 (side q (i + 1)).2 = ends (side q i).1 !(side q i).2

namespace SquareComplex

variable {P E Q : Type*} (X : SquareComplex P E Q)

/-- The **links of the vertices** of a square complex, as one graph.  Its vertices are the ends of
the edges; its edges are the corners of the squares, and each corner joins the two ends that meet
there.  The corner `(q, i)` lies between the sides `i` and `i + 1` of the square `q`.  The link of
the vertex `p` is the part of the graph that has the ends attached to `p`. -/
def link : Graph (E × Bool) (Q × ZMod 4) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink c a b := s(a, b) = s(((X.side c.1 c.2).1, !(X.side c.1 c.2).2), X.side c.1 (c.2 + 1))
  isLink_symm _ _ := ⟨fun _ _ h => Sym2.eq_swap.trans h⟩
  eq_or_eq_of_isLink_of_isLink _ x y v w h h' := by
    have := h.trans h'.symm
    rw [Sym2.eq_iff] at this
    exact this.imp And.left And.left
  edge_mem_iff_exists_isLink c := ⟨fun _ => ⟨_, _, rfl⟩, fun _ => Set.mem_univ c⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- The square complex is **nonpositively curved**, when its squares are Euclidean squares: every
circuit in the link of a vertex has at least four edges.  So no two edges of the link join the same
ends, and no closed path in it has three edges, which excludes loops as well as triangles.

See more: standard textbooks -/
def IsNonpositivelyCurved : Prop :=
  (∀ c c' a b, X.link.IsLink c a b → X.link.IsLink c' a b → c = c') ∧
    ∀ c c' c'' x y z, X.link.IsLink c x y → X.link.IsLink c' y z → ¬ X.link.IsLink c'' z x

/-- The square complex, with its edges divided into vertical and horizontal ones, is a
**VH-complex**: at every corner of a square a vertical and a horizontal edge meet, so that along the
boundary of each square vertical and horizontal edges alternate.

See more: standard textbooks -/
def IsVH (vertical : E → Prop) : Prop :=
  ∀ c a b, X.link.IsLink c a b → (vertical a.1 ↔ ¬ vertical b.1)

end SquareComplex

end Published3

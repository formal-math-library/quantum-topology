/-
Flat connections on the dual complex of a triangulated three-manifold.
-/
import Canon.Published2.EdgeDegree
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Flat connections on the dual complex of a triangulation

The dual complex of a triangulated three-manifold has a vertex in every tetrahedron, an edge across
every triangle and a disc across every edge of the triangulation.  A connection with values in a
group gives an element of the group to every directed edge of the dual complex, and it is flat if
these elements multiply to the unit around every disc.  The triangulations here may have infinitely
many tetrahedra, as those of universal coverings do.

## Main definition

* `Published2.IsFlatConnection g w`: the elements `w` are a flat connection on the dual complex of
  the triangulation `g`.
-/

namespace Published2

open EdgeDegree

/-- The elements `w f` of the group `G`, one for each face `f` of each tetrahedron, are a **flat
connection** on the dual complex of the triangulation `g`: the element for crossing a triangle in
the opposite direction is the inverse, and the elements for the triangles that are crossed on a
closed way around an edge multiply to the unit.

See more: standard notion (R. Dijkgraaf and E. Witten, Topological gauge theories and group cohomology)
Convention: the elements on a path are multiplied from left to right; there is no condition at an edge with infinitely many tetrahedra. -/
structure IsFlatConnection {τ G : Type*} [Group G] (g : TetrahedralGluing τ) (w : τ × Fin 4 → G) :
    Prop where
  /-- The element for the opposite direction is the inverse. -/
  apply_partner (f : τ × Fin 4) : w (g.partner f) = (w f)⁻¹
  /-- The elements on a closed way around an edge multiply to the unit. -/
  prod_eq_one (x : Corner τ) (n : ℕ) (hx : (next g)^[n] x = x) :
    ((List.range n).map fun i => w (((next g)^[i] x).1.1, ((next g)^[i] x).1.2.2)).prod = 1

end Published2

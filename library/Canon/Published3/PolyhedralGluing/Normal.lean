/-
Normal surfaces in a gluing of polyhedra.
-/
import Canon.Published3.PolyhedralGluing.Weight

/-!
# Normal surfaces

A surface is normal with respect to a decomposition of a 3-manifold into polyhedra if it meets the
polyhedra in discs whose boundary curves are as simple as possible. In a tetrahedron these discs are
triangles and squares.

* `Published3.PolyhedralGluing.DiscSystem.IsNormal`: disjoint discs in the polyhedra are normal. The
  surface `S` is normal when `S.toDiscSystem.IsNormal`.
-/

namespace Published3.PolyhedralGluing.DiscSystem

/-- The discs are **normal**. This means for the boundary curve of a disc that it

* meets every edge of the polyhedron at most once,
* has no arc with both ends on the same edge,
* has no arc in a glued face that joins an edge between two glued faces to an adjacent edge of a
  face in the boundary, and
* meets every face in the boundary at most once.

See more: purcell-hyperbolic-knot-theory p.168
See more: purcell-hyperbolic-knot-theory p.169
Convention: in an ideal polyhedron with truncated vertices the faces in the boundary are the new ones; here they may be any faces that are not glued. -/
structure IsNormal {D : Type*} [Finite D] {G : PolyhedralGluing D} (A : G.DiscSystem) : Prop where
  eq_of_disc_eq (p q : Crossing A.count) : p.1 = q.1 → A.disc p = A.disc q → p = q
  arc_ne_flip (p : Crossing A.count) : (A.arc p).1 ≠ G.flip p.1
  not_adjacent (p : Crossing A.count) : G.glue p.1 ≠ p.1 → G.glue (G.flip p.1) ≠ G.flip p.1 →
    G.glue (G.flip (A.arc p).1) = G.flip (A.arc p).1 →
    (A.arc p).1 ≠ G.next p.1 ∧ G.next (A.arc p).1 ≠ p.1
  eq_or_eq_arc (p q : Crossing A.count) : G.glue p.1 = p.1 → G.next.SameCycle p.1 q.1 →
    A.disc p = A.disc q → q = p ∨ q = A.arc p

end Published3.PolyhedralGluing.DiscSystem

/-
Faces, edge invariants and dihedral angles of ideal tetrahedra of hyperbolic 3-space.
-/
import Canon.Geometry.Hyperbolic.TetrahedronShape
import Canon.Hyperbolic.IdealSimplex

/-!
# Faces, edge invariants and dihedral angles of ideal tetrahedra

An ideal tetrahedron of hyperbolic 3-space is given by its four vertices at infinity. A face is
named by the vertex opposite to it, and an edge by the two faces that meet in it.

## Main definitions

* `Published2.IdealTetrahedron.face v a`: the face opposite the vertex `v a`.
* `Published2.IdealTetrahedron.edgeInvariant v a b`: the complex number that describes the
  tetrahedron as it is seen from an edge.
* `Published2.IdealTetrahedron.dihedralAngle v a b`: the dihedral angle at an edge.
-/

noncomputable section

namespace Published2.IdealTetrahedron

open Hyperbolic
open scoped OnePoint

/-- The face opposite the vertex `v a` of the ideal tetrahedron with the vertices `v 0, …, v 3`: the
ideal triangle with the three other vertices. It consists of the points of the tetrahedron whose
Hermitian matrix is a combination of the null matrices of these three vertices.

See more: purcell-hyperbolic-knot-theory p.50 -/
def face (v : Fin 4 → OnePoint ℂ) (a : Fin 4) : Set Hyperbolic.UpperHalfSpace :=
  {p | ∃ c : Fin 4 → ℝ, (∀ i, 0 ≤ c i) ∧ c a = 0 ∧
    HalfSpaceAux.herm p.z p.t = ∑ i, c i • idealPointMatrix (v i)}

/-- The edge invariant of the ideal tetrahedron with the vertices `v 0, …, v 3` at the edge in which
the faces opposite `v a` and `v b` meet. An isometry carries the ends of the edge to `0` and `∞`,
one of the vertices `v a`, `v b` to `1` and the other one to the edge invariant, a complex number
with positive imaginary part.

See more: purcell-hyperbolic-knot-theory p.81
Convention: the edge is named by the two faces `a ≠ b` that contain it; its ends are the vertices with the two other labels, here `c` and `d`. The value has no meaning for `a = b` or for vertices that span no tetrahedron. -/
def edgeInvariant (v : Fin 4 → OnePoint ℂ) (a b : Fin 4) : ℂ :=
  let c : Fin 4 := if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2
  let d : Fin 4 := if a ≠ 3 ∧ b ≠ 3 then 3 else if a ≠ 2 ∧ b ≠ 2 then 2 else 1
  let z := _root_.UpperHalfSpace.shapeParameter (v c) (v d) (v a) (v b)
  if 0 < z.im then z else z⁻¹

/-- The dihedral angle between the faces opposite `v a` and `v b` of the ideal tetrahedron with the
vertices `v 0, …, v 3`. The tetrahedron fills the sector between two half-planes at the common edge
of the faces, and its angle is the argument of the edge invariant.

See more: purcell-hyperbolic-knot-theory p.83
Convention: the angle is between `0` and `π`, for `a ≠ b` and vertices that span a tetrahedron. -/
def dihedralAngle (v : Fin 4 → OnePoint ℂ) (a b : Fin 4) : ℝ :=
  (edgeInvariant v a b).arg

end Published2.IdealTetrahedron

/-
The hyperbolic structure of the truncated tetrahedron with dihedral angles zero.
-/
import Canon.Geometry.Hyperbolic.TruncatedTetrahedron.Volume
import Canon.Published2.ShadowBlock

/-!
# The truncated tetrahedron with dihedral angles zero

The complement of a fundamental shadow link is made of truncated tetrahedra without their edges.  In
its hyperbolic structure each of them is the truncated tetrahedron of hyperbolic space whose
dihedral angles are zero, a regular ideal octahedron: the six edges become the six ideal vertices,
and the faces and truncation faces become the eight faces.

## Main definitions

* `Published2.ShadowOctahedron.IsIdealStructure`: a homeomorphism is the hyperbolic structure with
  dihedral angles zero on the truncated tetrahedron without its edges.
-/

namespace Published2.ShadowOctahedron

open ShadowBlock

/-- The homeomorphism `φ` of the hyperbolic truncated tetrahedron `T` onto the truncated tetrahedron
without its edges is the **hyperbolic structure with dihedral angles zero** of the latter: all
dihedral angles of `T` are zero, so that `T` is a regular ideal octahedron, and the faces and
truncation faces of `T` go to the faces and truncation faces.

See more: costantino-6j-hyperbolic-volume p.4
Convention: the truncated tetrahedron that carries the structure is Euclidean, in barycentric coordinates. -/
def IsIdealStructure (T : UpperHalfSpace.TruncatedTetrahedron) (φ : ↥T.toSet ≃ₜ openPiece) : Prop :=
  (T.HasDihedralAngles fun _ => 0) ∧ ∀ i x, ((φ x).1 ∈ hexagon i ↔ x.1 ∈ T.face i) ∧
    ((φ x).1 ∈ triangle i ↔ x.1 ∈ T.truncationFace i)

end Published2.ShadowOctahedron

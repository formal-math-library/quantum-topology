import Canon.Geometry.Hyperbolic.TruncatedTetrahedron

/-!
# The unit normals of the faces of a truncated tetrahedron

A truncated tetrahedron of hyperbolic space is given in Minkowski space by the outward normals of
its four faces, up to positive factors. Here the normals are scaled to unit vectors, whose mutual
pairings are the cosines of the dihedral angles.

## Main definitions

* `Published3.faceUnitNormal`: the outward unit normal of a face.
-/

noncomputable section

open UpperHalfSpace

namespace Published3

/-- The **outward unit normal** of the face `i` of a truncated tetrahedron in Minkowski space: the
vector of square `-1` that is orthogonal to the face and points out of the tetrahedron, which means
that it pairs non-negatively with the points of the tetrahedron.

See more: Ushijima, A volume formula for generalised hyperbolic tetrahedra (2006)
Original citation: Vinberg, Geometry II.
See more: Ushijima, A volume formula for generalized hyperbolic tetrahedra, arXiv:math/0309216, Section
3; Purcell, Hyperbolic Knot Theory, arXiv:2002.12652
Convention: the form has the signature `(+, -, -, -)`, so the square of a unit normal is `-1` and the pairing of two of them is the cosine of the interior dihedral angle; with the opposite signature, or with one inward normal, the sign changes. -/
def faceUnitNormal (T : TruncatedTetrahedron) (i : Fin 4) : Fin 4 → ℝ :=
  (√(-minkowskiPairing (T.normal i) (T.normal i)))⁻¹ • T.normal i

end Published3

end

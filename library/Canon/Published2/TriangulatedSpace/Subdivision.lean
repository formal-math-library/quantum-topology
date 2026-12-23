import Canon.Published2.Triangulation.Carrier
import Canon.Triangulation.TwistedBoundary

/-!
# Linear subdivisions of a triangulated space

A triangulation `A` of a space `X` is a linear subdivision of a triangulation `T` of `X` when every
simplex of `A` lies in a simplex of `T` and has there linear barycentric coordinates.

## Main definitions

* `Published2.TriangulatedSpace.IsLinearSubdivision A T`: the triangulation `A` is a linear
  subdivision of the triangulation `T` of the same space.
* `Published2.TriangulatedSpace.carrier A T s`: the vertices of the smallest simplex of `T` that
  contains the simplex `s` of a linear subdivision `A`.
-/

open Published2.Triangulation

noncomputable section

namespace Published2.TriangulatedSpace

variable {X : Type*} [TopologicalSpace X]

/-- A triangulation `A` of a space `X` is a **linear subdivision** of a triangulation `T` of `X` if
the homeomorphism between the underlying spaces of the two complexes, given by the identity of `X`,
is linear on simplices: every simplex `s` of `A` lies in some simplex `t` of `T`, and the
barycentric coordinates with respect to `T` of the points of `s` are given by an affine map of those
with respect to `A`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.59
See more: douglas-reutter-fusion-2-categories-4-manifolds p.59 -/
def IsLinearSubdivision (A T : TriangulationB X) : Prop :=
  ∀ s ∈ A.faces, ∃ t ∈ T.faces, A.simplex s ⊆ T.simplex t ∧
    ∃ f : (Fin A.numVertices → ℝ) →ᵃ[ℝ] (Fin T.numVertices → ℝ),
      ∀ x ∈ A.simplex s, barycentricCoord T x = f (barycentricCoord A x)

/-- The **carrier** in the triangulation `T` of a simplex `s` of a triangulation `A` of the same
space: the vertices of `T` with respect to which some vertex of `s` has a nonzero barycentric
coordinate.  If `A` is a linear subdivision of `T`, they are the vertices of the smallest simplex of
`T` that contains `s`.

Original citation: Spanier, Algebraic Topology.
See more: Athanasiadis, A survey of subdivisions and local h-vectors, arXiv:1403.7144, Definition 2.1
and text after Remark 2.2; Gutev, Constructing selections stepwise over skeletons of nerves of
covers, arXiv:1809.07745 -/
def carrier (A T : TriangulationB X) (s : Finset (Fin A.numVertices)) :
    Finset (Fin T.numVertices) :=
  s.biUnion fun w => Triangulation.carrier T (A.vertex w)

end Published2.TriangulatedSpace

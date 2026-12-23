/-
Ideal triangulations as gluings of truncated Euclidean tetrahedra.
-/
import Canon.TopManifold.Basic
import Canon.TopManifold.Boundary
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Homeomorph.Defs

/-!
# Ideal triangulations by truncated Euclidean tetrahedra

Take some tetrahedra in `ℝ³`, cut off their corners, and glue every hexagonal face that is left to
one other by an affine map.  The triangles at the corners stay free.  When the space that results is
a 3-manifold `M`, they cover its boundary, and the gluing is an ideal triangulation of `M`.

## Main definitions

* `ComparisonTheorems.IdealTriangulation M`: the ideal triangulations of `M`.
-/

namespace ComparisonTheorems

/-- The set `P` is a **truncated Euclidean tetrahedron**: it is what is left of the tetrahedron in
`ℝ³` with the vertices `v` when a small neighbourhood of each vertex is cut off by a plane, so
that a small triangle replaces the vertex.

The plane that cuts off the vertex `a` consists of the zeros of the affine function `cut a`, which
is negative at the vertex.  The corners cut off at two vertices are disjoint, also with the
triangles along which they are cut off. -/
def IdealTriangulation.IsTruncatedTetrahedron
    (v : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)))
    (P : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ cut : Fin 4 → EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ,
    (∀ a, cut a (v a) < 0) ∧
    (∀ a b, a ≠ b → ∀ x ∈ convexHull ℝ (Set.range v), cut a x ≤ 0 → 0 < cut b x) ∧
    P = {x | x ∈ convexHull ℝ (Set.range v) ∧ ∀ a, 0 ≤ cut a x}

/-- The hexagonal face `s = (t, a)` of a family of truncated tetrahedra: what is left of the face of
the tetrahedron `t` opposite to its vertex `a`, on which the barycentric coordinate at `a`
vanishes. -/
def IdealTriangulation.hexagon {Tet : Type}
    (vertex : Tet → AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)))
    (piece : Tet → Set (EuclideanSpace ℝ (Fin 3))) (s : Tet × Fin 4) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x ∈ piece s.1 ∧ (vertex s.1).coord s.2 x = 0}

/-- One identification on the disjoint union of truncated tetrahedra whose hexagonal faces are glued
in pairs: a point `u` of the first face of a pair is identified with its image in the second. -/
def IdealTriangulation.Glued {Tet Pair : Type}
    {vertex : Tet → AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3))}
    {piece : Tet → Set (EuclideanSpace ℝ (Fin 3))} {first second : Pair → Tet × Fin 4}
    (glue : ∀ i, hexagon vertex piece (first i) ≃ₜ hexagon vertex piece (second i))
    (x y : Σ t, piece t) : Prop :=
  ∃ (i : Pair) (u : hexagon vertex piece (first i)),
    x = ⟨(first i).1, u, u.2.1⟩ ∧ y = ⟨(second i).1, glue i u, (glue i u).2.1⟩

/-- An **ideal triangulation** of `M`, a 3-manifold whose boundary is not empty, builds `M` from
finitely many tetrahedra in `ℝ³` with their corners cut off.  Each hexagonal face is glued to one
other by an affine homeomorphism, nothing is glued to the triangles at the corners, and `M` is the
quotient space.

* `piece t` is the truncated tetrahedron `t`, what is left of the tetrahedron with the vertices
  `vertex t`.
* `first i` and `second i` are the two hexagonal faces of the pair `i`; every hexagonal face belongs
  to exactly one pair, and the two faces of a pair are different.
* `glue i` is the affine homeomorphism by which the two faces are identified.
* `proj` is the projection from the disjoint union of the truncated tetrahedra onto `M`: a quotient
  map that takes two points to the same point of `M` exactly when the gluings identify them.

See more: detcherry-kalfagianni-yang-tv-volume p.9
See more: detcherry-kalfagianni-yang-tv-volume p.9
Convention: the affine maps carry the vertices of one face of a tetrahedron to those of the other, so that sides cut off at vertices are glued to such sides (a turned regular hexagon would not do); the corners are cut off by any four planes that make them disjoint; the empty manifold is admitted. -/
structure IdealTriangulation (M : Type*) [TopologicalSpace M] where
  /-- The indices of the tetrahedra. -/
  Tet : Type
  [finite_tet : Finite Tet]
  /-- The four vertices of a tetrahedron. -/
  vertex : Tet → AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3))
  /-- The truncated tetrahedra. -/
  piece : Tet → Set (EuclideanSpace ℝ (Fin 3))
  /-- What is left of each tetrahedron when its corners are cut off. -/
  isTruncatedTetrahedron : ∀ t, IdealTriangulation.IsTruncatedTetrahedron (vertex t) (piece t)
  /-- The indices of the pairs of hexagonal faces. -/
  Pair : Type
  /-- The first face of a pair. -/
  first : Pair → Tet × Fin 4
  /-- The second face of a pair. -/
  second : Pair → Tet × Fin 4
  /-- Every hexagonal face is a face of exactly one pair, and only once. -/
  bijective_face : Function.Bijective (Sum.elim first second)
  /-- The homeomorphism of the first face of a pair onto the second. -/
  glue : ∀ i, IdealTriangulation.hexagon vertex piece (first i) ≃ₜ
    IdealTriangulation.hexagon vertex piece (second i)
  /-- The homeomorphisms are affine, and match the vertices of the faces of the tetrahedra. -/
  isAffine_glue : ∀ i, ∃ A : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3),
    (∀ x, (glue i x : EuclideanSpace ℝ (Fin 3)) = A x) ∧
      ∀ b ≠ (first i).2, ∃ c, A (vertex (first i).1 b) = vertex (second i).1 c
  /-- The projection of the truncated tetrahedra to `M`. -/
  proj : (Σ t, piece t) → M
  /-- The space `M` has the quotient topology. -/
  isQuotientMap_proj : Topology.IsQuotientMap proj
  /-- Two points become the same point of `M` exactly when the gluings identify them. -/
  proj_eq_proj_iff : ∀ x y,
    proj x = proj y ↔ Relation.EqvGen (IdealTriangulation.Glued glue) x y
  /-- The space `M` is a 3-manifold, possibly with boundary. -/
  isManifold : TopManifold.IsTopologicalManifold 3 M
  /-- The boundary of `M` is not empty, unless `M` itself is. -/
  boundary_nonempty : Nonempty M → (TopManifold.boundary 3 M).Nonempty

end ComparisonTheorems

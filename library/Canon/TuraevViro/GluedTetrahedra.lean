/-
Triangulations of a space by tetrahedra glued along pairs of sides.
-/
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finite.Prod
import Mathlib.Algebra.Group.End
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Constructions

/-!
# Triangulations by glued tetrahedra

In 3-manifold topology a triangulation of a space `M` is usually not a simplicial complex: it is a
finite family of tetrahedra whose triangular sides are glued in pairs, each gluing being the affine
map given by a bijection between the vertices of the two triangles, together with a homeomorphism
from the space so obtained onto `M`.  Two sides of one tetrahedron may be glued to each other, and
several vertices or edges of a tetrahedron may be identified.  The vertices, edges and faces of the
triangulation are the classes of vertices, edges and sides of the tetrahedra under the
identifications made by the gluings.

A vertex may be declared ideal: the tetrahedra are then truncated there, and the truncation
triangles, which are glued to nothing, form a boundary surface.  A triangulation without ideal
vertices is an ordinary triangulation, one all of whose vertices are ideal is an ideal
triangulation, and the mixed case is a partially ideal triangulation.

State sums of Barrett–Westbury type on simplicial complexes are a different model, in
`Canon.StateSum`.

## Main definitions

* `TuraevViro.GluedSpace`: the space obtained by gluing tetrahedra along pairs of sides.
* `TuraevViro.GluedTetrahedra`: a triangulation of a space `M` by glued tetrahedra.
* `TuraevViro.GluedTetrahedra.Edge`: the edges of the triangulation.
* `TuraevViro.GluedTetrahedra.Vertex`: the vertices of the triangulation that are not ideal.
-/

namespace TuraevViro

/-- The six edges of a tetrahedron with vertices `0, 1, 2, 3`: the sets of two vertices. -/
abbrev TetEdge : Type := {s : Finset (Fin 4) // s.card = 2}

/-- The tetrahedron truncated at the vertices `a` with `I a`: the points `x` of the standard
tetrahedron, in barycentric coordinates `x 0 + x 1 + x 2 + x 3 = 1`, `x a ≥ 0`, with `x a ≤ 2 / 3`
for every vertex `a` with `I a`.  The corner `x a > 2 / 3` at such a vertex is cut off, leaving
the truncation triangle `x a = 2 / 3`; the cuts at different vertices do not meet, and the side
`x a = 0` opposite to any vertex is a triangle with its marked corners cut off. -/
def truncatedTetrahedron (I : Fin 4 → Prop) : Set (Fin 4 → ℝ) :=
  {x | x ∈ stdSimplex ℝ (Fin 4) ∧ ∀ a, I a → x a ≤ 2 / 3}

/-- One gluing step on the points of tetrahedra, truncated at their ideal vertices, whose sides
are glued in pairs: if the face `f` has sides `(t, a)` and `(t', a')`, a point `x` of the side
`x a = 0` of `t` is glued to the point of `t'` with the same barycentric coordinates at the glued
vertices, whose coordinate at `perm f b` is `x b`. -/
def GlueStep {Tet Face : Type} (side : Face × Bool ≃ Tet × Fin 4)
    (perm : Face → Equiv.Perm (Fin 4)) (ideal : Tet → Fin 4 → Prop)
    (p q : Σ t : Tet, truncatedTetrahedron (ideal t)) : Prop :=
  ∃ f : Face, p.1 = (side (f, false)).1 ∧ (p.2 : Fin 4 → ℝ) (side (f, false)).2 = 0 ∧
    q.1 = (side (f, true)).1 ∧ (q.2 : Fin 4 → ℝ) = (p.2 : Fin 4 → ℝ) ∘ (perm f).symm

/-- The space obtained by gluing tetrahedra along pairs of sides: the quotient of the disjoint
union of the tetrahedra, truncated at their ideal vertices (`truncatedTetrahedron`), by the
identifications of the two sides of each face (`GlueStep`), the gluing map of a face being the
affine map that extends the gluing of the vertices.  The truncation triangles are not glued to
anything.  Without ideal vertices this is the usual space obtained by gluing tetrahedra along
their faces. -/
def GluedSpace {Tet Face : Type} (side : Face × Bool ≃ Tet × Fin 4)
    (perm : Face → Equiv.Perm (Fin 4)) (ideal : Tet → Fin 4 → Prop) : Type :=
  Quot (GlueStep side perm ideal)

instance {Tet Face : Type} (side : Face × Bool ≃ Tet × Fin 4) (perm : Face → Equiv.Perm (Fin 4))
    (ideal : Tet → Fin 4 → Prop) : TopologicalSpace (GluedSpace side perm ideal) :=
  inferInstanceAs (TopologicalSpace (Quot (GlueStep side perm ideal)))

/-- A triangulation of the space `M` by glued tetrahedra, possibly ideal or partially ideal:
finitely many tetrahedra whose sides are glued in pairs by affine maps, some of the vertices being
marked ideal, together with a homeomorphism from the space obtained by the gluing, with the
tetrahedra truncated at their ideal vertices, onto `M`.  The truncation triangles are glued to
nothing, so for a manifold `M` they triangulate its boundary.

Each tetrahedron has the vertices `0, 1, 2, 3`, and its side `(t, a)` is the triangle of `t`
opposite to its vertex `a`.

* `side (f, false)` and `side (f, true)` are the two sides forming the face `f`; every side of
  every tetrahedron belongs to exactly one face.
* `perm f` is the gluing map of the face `f`: with `side (f, false) = (t, a)` and
  `side (f, true) = (t', a')`, the vertex `b ≠ a` of `t` is glued to the vertex `perm f b` of `t'`,
  and `perm f a = a'`.
* `ideal t a` says that the vertex `a` of `t` is ideal (cut off); glued vertices are ideal
  together.
* `homeo` is the homeomorphism from the space obtained by the gluing onto `M`.

See more: detcherry-kalfagianni-yang-tv-volume p.9
See more: detcherry-kalfagianni-gromov-norm p.7
Convention: the space `M` is any topological space, a 3-manifold in the sources; the two sides of a face are listed in an order, the gluing map going from the first to the second; the corner at an ideal vertex `a` is cut along `x a = 2 / 3` in barycentric coordinates. -/
structure GluedTetrahedra (M : Type*) [TopologicalSpace M] where
  /-- The tetrahedra. -/
  Tet : Type
  /-- The faces: the pairs of sides of tetrahedra that are glued. -/
  Face : Type
  [fintypeTet : Fintype Tet]
  [fintypeFace : Fintype Face]
  /-- The two sides of each face; every side of every tetrahedron occurs exactly once. -/
  side : Face × Bool ≃ Tet × Fin 4
  /-- The gluing of the first side of a face onto its second side, as a map of vertices. -/
  perm : Face → Equiv.Perm (Fin 4)
  /-- The gluing map sends the vertex opposite to the first side to the vertex opposite to the
  second side, hence the first triangle onto the second. -/
  perm_apex : ∀ f, perm f (side (f, false)).2 = (side (f, true)).2
  /-- The ideal vertices of the tetrahedra. -/
  ideal : Tet → Fin 4 → Prop
  /-- Vertices that are glued are ideal together. -/
  ideal_perm : ∀ f b, b ≠ (side (f, false)).2 →
    (ideal (side (f, true)).1 (perm f b) ↔ ideal (side (f, false)).1 b)
  /-- The homeomorphism from the space obtained by the gluing onto `M`. -/
  homeo : GluedSpace side perm ideal ≃ₜ M

namespace GluedTetrahedra

instance {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) : Fintype T.Tet :=
  T.fintypeTet

instance {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) : Fintype T.Face :=
  T.fintypeFace

/-- One gluing step on the edges of the tetrahedra: if the face `f` has sides `(t, a)` and
`(t', a')`, an edge `s` of `t` that does not contain `a` is glued to the edge of `t'` that is the
image of `s` under `perm f`. -/
def EdgeStep {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) (x y : T.Tet × TetEdge) :
    Prop :=
  ∃ f : T.Face, x.1 = (T.side (f, false)).1 ∧ (T.side (f, false)).2 ∉ x.2.1 ∧
    y.1 = (T.side (f, true)).1 ∧ y.2.1 = x.2.1.image (T.perm f)

/-- The edges of a triangulation by glued tetrahedra: the edges of its tetrahedra up to the
identifications made by the gluings of the faces.  For an ideal or partially ideal triangulation
these are the edges coming from the edges of the tetrahedra, not those of the truncation triangles.

See more: detcherry-kalfagianni-yang-tv-volume p.9
See more: detcherry-kalfagianni-yang-tv-volume p.10 -/
def Edge {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) : Type :=
  Quot T.EdgeStep

/-- The edge of the triangulation carried by the edge `s` of the tetrahedron `t`. -/
def edge {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) (t : T.Tet) (s : TetEdge) :
    T.Edge :=
  Quot.mk _ (t, s)

instance {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) : Finite T.Edge :=
  inferInstanceAs (Finite (Quot T.EdgeStep))

noncomputable instance {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) :
    Fintype T.Edge :=
  Fintype.ofFinite _

/-- One gluing step on the vertices of the tetrahedra: if the face `f` has sides `(t, a)` and
`(t', a')`, a vertex `b ≠ a` of `t` is glued to the vertex `perm f b` of `t'`. -/
def VertexStep {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) (x y : T.Tet × Fin 4) :
    Prop :=
  ∃ f : T.Face, x.1 = (T.side (f, false)).1 ∧ x.2 ≠ (T.side (f, false)).2 ∧
    y = ((T.side (f, true)).1, T.perm f x.2)

/-- The vertices of a triangulation by glued tetrahedra that are not ideal (its interior
vertices): the vertices of its tetrahedra that are not ideal, up to the identifications made by the
gluings of the faces.  For an ideal triangulation there are none.

See more: detcherry-kalfagianni-yang-tv-volume p.10
See more: detcherry-kalfagianni-gromov-norm p.7 -/
def Vertex {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) : Type :=
  Quot fun x y : {x : T.Tet × Fin 4 // ¬ T.ideal x.1 x.2} => T.VertexStep x.1 y.1

instance {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) : Finite T.Vertex :=
  inferInstanceAs (Finite (Quot _))

end GluedTetrahedra

end TuraevViro

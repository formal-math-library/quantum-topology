import Canon.Other.Proofs.Manifold.Topological
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Sym.Sym2
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Glued triangulations of 3-manifolds

A gluing is a finite family of tetrahedra whose faces are paired by affine maps, with some of the
corners marked for truncation. A triangulation of a compact 3-manifold `M` is a gluing
with a homeomorphism of the glued space to `M` under which the triangles left by the truncations
make up the boundary of `M`. This covers triangulations of closed 3-manifolds, ideal
triangulations and partially ideal triangulations of 3-manifolds with boundary.

A tetrahedron has vertices `0, 1, 2, 3`; its face number `i` is the one opposite to the vertex `i`.

## Main definitions

* `TetrahedralGluing`: the combinatorial data, with the simplices after gluing and
  `TetrahedralGluing.GluedSpace`, the glued space.
* `GluedTriangulation M`: a triangulation of the manifold `M`.
* `GluedTriangulation.Edge`, `GluedTriangulation.Face`, `GluedTriangulation.numInteriorVertices`:
  the simplices of a triangulation that enter state sums.
-/

namespace Canon

/-- A gluing of finitely many tetrahedra by affine maps between pairs of faces. Every face is
glued to another face by a bijection of vertices, and some corners are marked to be truncated,
compatibly with the gluings.



-/
structure TetrahedralGluing where
  /-- The type of tetrahedra. -/
  Tetrahedron : Type
  /-- There are finitely many tetrahedra. -/
  [fintype : Fintype Tetrahedron]
  /-- The face to which a face is glued. -/
  partner : Tetrahedron × Fin 4 → Tetrahedron × Fin 4
  /-- The affine gluing of a face onto its partner, as a map of vertices. -/
  vertexMap : Tetrahedron × Fin 4 → Equiv.Perm (Fin 4)
  /-- Gluing is mutual. -/
  partner_partner : ∀ f, partner (partner f) = f
  /-- No face is glued to itself. -/
  partner_ne : ∀ f, partner f ≠ f
  /-- The gluing of a face sends its opposite vertex to that of the partner. -/
  vertexMap_opposite : ∀ f, vertexMap f f.2 = (partner f).2
  /-- The gluings of a face and of its partner are inverse. -/
  vertexMap_partner : ∀ f, vertexMap (partner f) = (vertexMap f).symm
  /-- Whether a corner of a tetrahedron is truncated. -/
  IsIdealCorner : Tetrahedron → Fin 4 → Prop
  /-- Glued corners are truncated together. -/
  isIdealCorner_glue : ∀ (f : Tetrahedron × Fin 4) (v : Fin 4), v ≠ f.2 →
    (IsIdealCorner f.1 v ↔ IsIdealCorner (partner f).1 (vertexMap f v))

namespace TetrahedralGluing

variable (T : TetrahedralGluing)

instance : Fintype T.Tetrahedron := T.fintype

/-- Two corners are adjacent when a face gluing takes one to the other. -/
def VertexRel (a b : T.Tetrahedron × Fin 4) : Prop :=
  ∃ i, i ≠ a.2 ∧ b = ((T.partner (a.1, i)).1, T.vertexMap (a.1, i) a.2)

/-- A vertex of the glued complex, truncated or not: corners of tetrahedra, identified by the
face gluings. -/
def Vertex : Type := Quot T.VertexRel

/-- The vertex at a corner of a tetrahedron. -/
def vertex (t : T.Tetrahedron) (v : Fin 4) : T.Vertex := Quot.mk _ (t, v)

/-- A vertex is ideal when it has a truncated corner; all its corners are then truncated. -/
def Vertex.IsIdeal {T : TetrahedralGluing} (x : T.Vertex) : Prop :=
  ∃ t v, T.vertex t v = x ∧ T.IsIdealCorner t v

/-- An interior vertex: one that is not truncated. -/
def InteriorVertex : Type := {v : T.Vertex // ¬ v.IsIdeal}

/-- An edge of a single tetrahedron: an unordered pair of distinct vertices. -/
abbrev LocalEdge : Type := {z : Sym2 (Fin 4) // ¬ z.IsDiag}

/-- Two edges of tetrahedra are adjacent when a face gluing takes one to the other. -/
def EdgeRel (a b : T.Tetrahedron × LocalEdge) : Prop :=
  ∃ i, i ∉ a.2.1 ∧ b.1 = (T.partner (a.1, i)).1 ∧ b.2.1 = a.2.1.map (T.vertexMap (a.1, i))

/-- An edge of the glued complex: edges of tetrahedra, identified by the face gluings. -/
def Edge : Type := Quot T.EdgeRel

/-- The edge joining two distinct vertices of a tetrahedron. -/
def edge (t : T.Tetrahedron) (a b : Fin 4) (h : a ≠ b := by decide) : T.Edge :=
  Quot.mk _ (t, ⟨s(a, b), by simpa using h⟩)

/-- A face of the glued complex: a pair of faces of tetrahedra that are glued together. -/
def Face : Type := Quot fun f g : T.Tetrahedron × Fin 4 => g = T.partner f

/-- The face of the glued complex given by the face opposite to vertex `f.2` of `f.1`. -/
def face (f : T.Tetrahedron × Fin 4) : T.Face := Quot.mk _ f

/-- The edge of the face opposite to vertex `i` of `t` which misses the `l`-th vertex of that
face, the vertices of the face being listed in increasing order. -/
def faceEdge (f : T.Tetrahedron × Fin 4) (l : Fin 3) : T.Edge :=
  T.edge f.1 (f.2.succAbove (l.succAbove 0)) (f.2.succAbove (l.succAbove 1)) fun h =>
    absurd (Fin.succAbove_right_injective (Fin.succAbove_right_injective h)) (by decide)

instance : Finite T.Vertex := inferInstanceAs (Finite (Quot _))

instance : Finite T.InteriorVertex := inferInstanceAs (Finite (Subtype _))

instance : Finite T.Edge := inferInstanceAs (Finite (Quot _))

instance : Finite T.Face := inferInstanceAs (Finite (Quot _))

noncomputable instance : Fintype T.Edge := Fintype.ofFinite _

noncomputable instance : Fintype T.Face := Fintype.ofFinite _

/-- A point of a tetrahedron survives truncation: at every ideal corner its barycentric
coordinate is at most `2/3`. -/
def IsUntruncated (t : T.Tetrahedron) (x : Fin 4 → ℝ) : Prop :=
  ∀ v, T.IsIdealCorner t v → x v ≤ 2 / 3

/-- The disjoint union of the tetrahedra, each with its ideal corners cut off. -/
abbrev TruncatedPieces : Type :=
  {p : Σ _ : T.Tetrahedron, stdSimplex ℝ (Fin 4) // T.IsUntruncated p.1 p.2}

/-- Two points are glued when they lie on partner faces and correspond under the affine map. -/
def PointRel (p q : T.TruncatedPieces) : Prop :=
  ∃ i, (p.1.2 : Fin 4 → ℝ) i = 0 ∧ q.1.1 = (T.partner (p.1.1, i)).1 ∧
    ∀ v, (q.1.2 : Fin 4 → ℝ) (T.vertexMap (p.1.1, i) v) = (p.1.2 : Fin 4 → ℝ) v

/-- The space obtained from the tetrahedra, truncated at the ideal corners, by the affine
gluings of faces, with the quotient topology.



-/
def GluedSpace : Type := Quot T.PointRel

instance : TopologicalSpace T.GluedSpace := inferInstanceAs (TopologicalSpace (Quot _))

/-- The union in the glued space of the triangles along which the ideal corners are cut off. -/
def truncationTriangles : Set T.GluedSpace :=
  {x | ∃ p : T.TruncatedPieces, Quot.mk T.PointRel p = x ∧
    ∃ v, T.IsIdealCorner p.1.1 v ∧ (p.1.2 : Fin 4 → ℝ) v = 2 / 3}

end TetrahedralGluing

/-- A triangulation of a compact 3-manifold `M` with or without boundary, possibly ideal or
partially ideal: a gluing of tetrahedra, some corners of which are truncated, with a homeomorphism
of the glued space to `M` that takes the triangles left by the truncations exactly onto the
boundary of `M`. In particular nothing is truncated when `M` is closed, and `M` is compact.



-/
structure GluedTriangulation (M : Type*) [TopologicalSpace M] extends TetrahedralGluing where
  /-- A homeomorphism of the glued space to `M`, where `M` is a 3-manifold with
  boundary, that takes the truncation triangles exactly onto the boundary. -/
  boundaryHomeomorph : {e : toTetrahedralGluing.GluedSpace ≃ₜ M //
    IsTopologicalManifoldWithBoundary 3 M ∧
      e '' toTetrahedralGluing.truncationTriangles = manifoldBoundary 3 M}

namespace GluedTriangulation

variable {M : Type*} [TopologicalSpace M] (T : GluedTriangulation M)

/-- The identification of the glued space with `M`. -/
def homeomorph : T.GluedSpace ≃ₜ M := T.boundaryHomeomorph.1

/-- The number of interior vertices of a triangulation of `M`, that is, of the vertices which are
not truncated and so do not lie on the boundary.


-/
noncomputable def numInteriorVertices : ℕ := Nat.card T.InteriorVertex

/-- An edge of a triangulation of `M`: edges of the tetrahedra, identified by the face gluings.
The edges created by truncation are not counted.

-/
abbrev Edge : Type := T.toTetrahedralGluing.Edge

/-- A face of a triangulation of `M`: two faces of tetrahedra that are glued together. The
truncation triangles are not counted.

-/
abbrev Face : Type := T.toTetrahedralGluing.Face

end GluedTriangulation

end Canon

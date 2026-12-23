/-
Closed normal surfaces in ideal triangulations and 1-efficiency.
-/
import Canon.ThreeDIndex.CuspTriangulation
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Normal surfaces in ideal triangulations and 1-efficiency

A closed normal surface in an ideal triangulation is given by the numbers of its normal discs of
each of the seven types in each tetrahedron: the triangles cutting off a vertex and the
quadrilaterals separating two opposite edges, at most one type of quadrilateral in a tetrahedron,
with equally many arcs of each type on the two sides of every face.  The discs of one type are
parallel, and their boundary arcs meet across each face in the order of their distances from the
corner; this determines the surface up to normal isotopy.

## Main definitions

* `TuraevViro.GluedTetrahedra.NormalSurface`: closed normal surfaces.
* `NormalSurface.eulerChar`, `NormalSurface.IsConnected`, `NormalSurface.IsVertexLink`.
* `TuraevViro.GluedTetrahedra.IsOneEfficient`: 1-efficient triangulations.
-/

noncomputable section

open Finset Equiv

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The type of the pair of opposite edges to which the edge `{a, c}` belongs. -/
def pairType (a c : Fin 4) : Fin 3 :=
  if h : a = c then 0 else TetEdge.parameterIndex ⟨{a, c}, Finset.card_pair h⟩

/-- The number of normal arcs around the corner `c` of the face opposite to `b`: the triangles at
`c` and the quadrilaterals that separate `{b, c}` from the other two vertices. -/
def faceArcs (tri : T.Tet → Fin 4 → ℕ) (quad : T.Tet → Fin 3 → ℕ) (t : T.Tet) (b c : Fin 4) : ℕ :=
  tri t c + quad t (pairType b c)

variable (T)

/-- A **closed normal surface** in an ideal triangulation: numbers of normal triangles at each
vertex and of normal quadrilaterals of each of the three types in each tetrahedron, with at most
one type of quadrilateral in a tetrahedron, satisfying the compatibility equations on every face.

See more: ghrs-1-efficient-triangulations p.8
Convention: surfaces are taken up to normal isotopy through their coordinate vectors, by the correspondence stated on that page; the quadrilateral type `j` separates the two edges of type `j`; the empty surface is included. -/
@[ext]
structure NormalSurface where
  /-- The number of triangles cutting off each vertex. -/
  tri : T.Tet → Fin 4 → ℕ
  /-- The number of quadrilaterals of each type. -/
  quad : T.Tet → Fin 3 → ℕ
  /-- At most one type of quadrilateral in each tetrahedron. -/
  admissible : ∀ t i j, quad t i ≠ 0 → quad t j ≠ 0 → i = j
  /-- The compatibility equations. -/
  matching : ∀ f c, c ≠ (T.side (f, false)).2 →
    faceArcs tri quad (T.side (f, true)).1 (T.side (f, true)).2 (T.perm f c) =
      faceArcs tri quad (T.side (f, false)).1 (T.side (f, false)).2 c

variable {T}

namespace NormalSurface

variable (S : T.NormalSurface)

/-- The number of points in which the surface meets the edge `s` of the tetrahedron `t`: the
triangles at its two ends and the quadrilaterals of the two types that do not miss it. -/
def weightAt (t : T.Tet) (s : TetEdge) : ℕ :=
  ∑ a ∈ s.1, S.tri t a + ∑ j with j ≠ s.parameterIndex, S.quad t j

theorem weightAt_eq_faceArcs (t : T.Tet) (s : TetEdge) (b : Fin 4) (hb : b ∉ s.1) :
    S.weightAt t s = ∑ c ∈ s.1, faceArcs S.tri S.quad t b c := by
  have h : ∀ (s : TetEdge) (b : Fin 4), b ∉ s.1 →
      (univ.filter fun j => j ≠ s.parameterIndex) = s.1.image (pairType b) ∧
        Set.InjOn (pairType b) s.1 := by
    unfold pairType Set.InjOn
    decide +kernel
  simp only [weightAt, faceArcs, sum_add_distrib, add_right_inj]
  rw [(h s b hb).1, sum_image (h s b hb).2]

/-- The number of points in which the surface meets an edge of the triangulation. -/
def edgeWeight (e : T.Edge) : ℕ :=
  Quot.lift (fun x : T.Tet × TetEdge => S.weightAt x.1 x.2)
    (fun x y ⟨f, hx, hs, hy, hy'⟩ => by
      have hb : (T.side (f, true)).2 ∉ y.2.1 := by
        rw [hy', ← T.perm_apex f, Finset.mem_image]
        rintro ⟨c, hc, he⟩
        exact hs ((T.perm f).injective he ▸ hc)
      show S.weightAt x.1 x.2 = S.weightAt y.1 y.2
      rw [S.weightAt_eq_faceArcs x.1 x.2 _ hs, S.weightAt_eq_faceArcs y.1 y.2 _ hb, hy',
        sum_image (T.perm f).injective.injOn, hx, hy]
      exact sum_congr rfl fun c hc => (S.matching f c fun h => hs (h ▸ hc)).symm) e

/-- The **Euler characteristic** of a normal surface: the points on the edges, less the arcs in
the faces, plus the discs.

See more: ghrs-1-efficient-triangulations p.13 -/
def eulerChar : ℤ :=
  (∑ e, (S.edgeWeight e : ℤ)) -
    (∑ f, ∑ c with c ≠ (T.side (f, false)).2,
      (faceArcs S.tri S.quad (T.side (f, false)).1 (T.side (f, false)).2 c : ℤ)) +
    ∑ t, ((∑ a, (S.tri t a : ℤ)) + ∑ j, (S.quad t j : ℤ))

/-- A name for a disc: its tetrahedron, its type and its position among the parallel discs,
counted from the vertex for a triangle and from the edge at the vertex `0` for a quadrilateral. -/
abbrev Disc (T : GluedTetrahedra M) : Type :=
  T.Tet × (Fin 4 ⊕ Fin 3) × ℕ

/-- Whether the name is that of a disc of the surface. -/
def HasDisc (x : Disc T) : Prop :=
  match x.2.1 with
  | .inl a => x.2.2 < S.tri x.1 a
  | .inr j => x.2.2 < S.quad x.1 j

/-- The discs with an arc around the corner `c` of the face opposite to `b`, in order from the
corner. -/
def arcDiscs (t : T.Tet) (b c : Fin 4) : List (Disc T) :=
  (List.range (S.tri t c)).map (fun i => (t, .inl c, i)) ++
    (if b = 0 ∨ c = 0 then List.range (S.quad t (pairType b c))
      else (List.range (S.quad t (pairType b c))).reverse).map
        fun i => (t, .inr (pairType b c), i)

/-- Two discs have a common arc in a face. -/
def DiscLink (x y : Disc T) : Prop :=
  ∃ f c, c ≠ (T.side (f, false)).2 ∧
    (x, y) ∈ List.zip (S.arcDiscs (T.side (f, false)).1 (T.side (f, false)).2 c)
      (S.arcDiscs (T.side (f, true)).1 (T.side (f, true)).2 (T.perm f c))

/-- A normal surface is **connected**: it is not empty, and any two of its discs are joined by a
chain of discs that meet along arcs.

See more: ghrs-1-efficient-triangulations p.8 -/
def IsConnected : Prop :=
  (∃ x, S.HasDisc x) ∧ ∀ x y, S.HasDisc x → S.HasDisc y → Relation.EqvGen S.DiscLink x y

open Classical in
/-- The surface is the **vertex link** of the cusp `h`: one triangle at each vertex at that cusp
and no other disc.

See more: ghrs-1-efficient-triangulations p.13 -/
def IsVertexLink (h : T.Cusp) : Prop :=
  (∀ t a, S.tri t a = if T.cuspAt t a = h then 1 else 0) ∧ ∀ t j, S.quad t j = 0

end NormalSurface

variable (T)

/-- The triangulation is **1-efficient**: every connected closed normal surface of non-negative
Euler characteristic is a vertex-linking torus.  So there are no normal spheres and projective
planes, no normal Klein bottles, and no normal tori other than the vertex links.  For oriented ideal
triangulations this is the condition on the normal surfaces embedded in `M`, by
`ComparisonTheorems.NormalEfficiency.isOneEfficient_iff`.

See more: ghrs-1-efficient-triangulations p.8
Convention: by the classification of surfaces (not proved here) these are the spheres, projective planes, tori and Klein bottles; the manifolds of the source are orientable, so there the links of Euler characteristic zero are tori; the condition is stated for every gluing. -/
def IsOneEfficient : Prop :=
  ∀ S : T.NormalSurface, S.IsConnected → 0 ≤ S.eulerChar →
    S.eulerChar = 0 ∧ ∃ h, S.IsVertexLink h

end TuraevViro.GluedTetrahedra

end

/-
The double of a triangulated surface with boundary.
-/
import Canon.Surface.IdealTriangulation
import Mathlib.Data.Finite.Sum

/-!
# The double of an ideal triangulation

The double of a surface `S` with boundary is the surface made of `S` and its mirror image, glued
along their common boundary.  When `S` has an ideal triangulation, its boundary consists of the
boundary edges, and the triangles of `S` and their mirror images triangulate the double.

* `Published.Surface.mirrorEdge T e`: the mirror image of an edge of `S` in the double.
* `Published.Surface.doubleSide T`: the labelling of the sides of the triangles and of their mirror
  images which glues them to the double.
* `Published.Surface.doubleTriangulation T`: the double, with its ideal triangulation.
-/

namespace Published.Surface

variable {S F E : Type*} [TopologicalSpace S] (T : Surface.IdealTriangulation S F E)

open Classical in
/-- The mirror image of an edge in the double of a triangulated surface.  The edges of the double
are the edges of the surface and a second copy of those that are not boundary edges.  A boundary
edge is its own mirror image; the mirror image of any other edge is its second copy. -/
noncomputable def mirrorEdge (e : E) : E ⊕ {e : E // ¬ T.IsBoundaryEdge e} :=
  if h : T.IsBoundaryEdge e then .inl e else .inr ⟨e, h⟩

/-- The edges on which the sides of the triangles lie in the double of a triangulated surface.  The
triangles `.inl f` are those of the surface, and their sides lie on the edges of the surface.  The
triangle `.inr f` is the mirror image of the triangle `f`: its sides lie on the mirror images of the
edges of `f`, in the opposite cyclic order. -/
noncomputable def doubleSide : F ⊕ F → Fin 3 → E ⊕ {e : E // ¬ T.IsBoundaryEdge e}
  | .inl f, k => .inl (T.side f k)
  | .inr f, k => mirrorEdge T (T.side f (-k))

variable {T}

/-- Only a boundary edge is the mirror image of an edge of the surface, namely of itself. -/
theorem mirrorEdge_eq_inl {e e' : E} (h : mirrorEdge T e = .inl e') :
    T.IsBoundaryEdge e ∧ e = e' := by
  unfold mirrorEdge at h
  split_ifs at h with hb
  exact ⟨hb, Sum.inl_injective h⟩

/-- Different edges have different mirror images. -/
theorem mirrorEdge_injective : Function.Injective (mirrorEdge T) := by
  intro e e' h
  unfold mirrorEdge at h
  split_ifs at h <;> simpa using h

/-- A side of a triangle and a side of a mirror image lie on the same edge of the double only if
they are the two copies of one side, which lies on a boundary edge. -/
theorem doubleSide_inl_eq_inr {f g : F} {k l : Fin 3}
    (h : doubleSide T (.inl f) k = doubleSide T (.inr g) l) :
    T.IsBoundaryEdge (T.side f k) ∧ (f, k) = (g, -l) := by
  obtain ⟨hb, he⟩ := mirrorEdge_eq_inl h.symm
  exact ⟨he ▸ hb, hb.unique he.symm rfl⟩

/-- No three sides lie on one edge of the double. -/
theorem doubleSide_le_two (p q r : (F ⊕ F) × Fin 3)
    (hpq : doubleSide T p.1 p.2 = doubleSide T q.1 q.2)
    (hqr : doubleSide T q.1 q.2 = doubleSide T r.1 r.2) : p = q ∨ q = r ∨ p = r := by
  have hpr := hpq.trans hqr
  obtain ⟨f | f, k⟩ := p <;> obtain ⟨g | g, l⟩ := q <;> obtain ⟨h | h, m⟩ := r
  · simpa using T.side_le_two (f, k) (g, l) (h, m) (Sum.inl_injective hpq) (Sum.inl_injective hqr)
  · have := doubleSide_inl_eq_inr hpr
    have := doubleSide_inl_eq_inr hqr
    simp_all
  · have := doubleSide_inl_eq_inr hpq
    have := doubleSide_inl_eq_inr hqr.symm
    simp_all
  · have := doubleSide_inl_eq_inr hpq
    have := doubleSide_inl_eq_inr hpr
    simp_all
  · have := doubleSide_inl_eq_inr hpq.symm
    have := doubleSide_inl_eq_inr hpr.symm
    simp_all
  · have := doubleSide_inl_eq_inr hpq.symm
    have := doubleSide_inl_eq_inr hqr
    simp_all
  · have := doubleSide_inl_eq_inr hpr.symm
    have := doubleSide_inl_eq_inr hqr.symm
    simp_all
  · simpa using T.side_le_two (f, -k) (g, -l) (h, -m) (mirrorEdge_injective hpq)
      (mirrorEdge_injective hqr)

variable (T)

/-- The *double* of a surface `S` with boundary, for `S` given with an ideal triangulation: the
surface glued from the triangles of `S` and their mirror images, with these triangles.  Each
triangle is glued to its mirror image along its boundary edges, and the mirror images are glued to
each other as the triangles are.  So every boundary edge of `S` becomes one edge of the double and
every other edge becomes two.

See more: fock-goncharov-quantum-dilogarithm p.11
See more: thurston-gt3m-notes p.220 ; fock-goncharov-moduli-local-systems p.112
Convention: the surface is given with an ideal triangulation, and the double carries the triangulation by the triangles and their mirror images; the boundary along which the two copies are glued is the union of the boundary edges. -/
noncomputable def doubleTriangulation :
    Surface.IdealTriangulation (Surface.IdealRealization (doubleSide T)) (F ⊕ F)
      (E ⊕ {e : E // ¬ T.IsBoundaryEdge e}) where
  side := doubleSide T
  finite_faces := by
    have := T.finite_faces
    infer_instance
  side_surjective := by
    rintro (e | ⟨e, he⟩)
    · obtain ⟨f, k, rfl⟩ := T.side_surjective e
      exact ⟨.inl f, k, rfl⟩
    · obtain ⟨f, k, rfl⟩ := T.side_surjective e
      exact ⟨.inr f, -k, by simp [doubleSide, mirrorEdge, he]⟩
  side_le_two := doubleSide_le_two
  toHomeomorph := Homeomorph.refl _

end Published.Surface

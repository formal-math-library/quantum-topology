/-
The fat graph dual to an ideal triangulation.
-/
import Canon.Lemmas.Surface.IdealRealization.CuspChart
import Canon.Skein.Teichmuller.Fock.RibbonGraph

/-!
# The fat graph dual to an ideal triangulation

An ideal triangulation of a punctured surface, possibly with boundary, has a dual fat graph.  It has
a vertex in every triangle and an edge across every edge of the triangulation.  The edges across the
boundary edges are legs that end on the boundary of the surface.

## Main definitions

* `Published5.dualFatGraph T`: the dual fat graph.
-/

noncomputable section

open Surface Surface.IdealRealization

namespace Published5

variable {S : Type*} [TopologicalSpace S] {F : Type} {E : Type*} (T : IdealTriangulation S F E)

namespace dualFatGraph

open Classical in
/-- The other half-edge of an edge of the dual fat graph.  The half-edge across the side of a
triangle belongs to the half-edge across the side that is glued to it, and across a boundary side to
the end on the boundary. -/
def opposite : (F × Fin 3) ⊕ {h : F × Fin 3 // IsBoundarySide T.side h.1 h.2} →
    (F × Fin 3) ⊕ {h : F × Fin 3 // IsBoundarySide T.side h.1 h.2}
  | .inl h =>
    if hb : IsBoundarySide T.side h.1 h.2 then .inr ⟨h, hb⟩ else .inl (partner T.side h.1 h.2)
  | .inr h => .inl h

variable {T}

theorem opposite_inl_of_isBoundarySide {h : F × Fin 3} (hb : IsBoundarySide T.side h.1 h.2) :
    opposite T (.inl h) = .inr ⟨h, hb⟩ :=
  dif_pos hb

theorem opposite_inl {h : F × Fin 3} (hb : ¬ IsBoundarySide T.side h.1 h.2) :
    opposite T (.inl h) = .inl (partner T.side h.1 h.2) :=
  dif_neg hb

theorem opposite_opposite (h) : opposite T (opposite T h) = h := by
  rcases h with h | h
  · by_cases hb : IsBoundarySide T.side h.1 h.2
    · rw [opposite_inl_of_isBoundarySide hb]
      rfl
    · obtain ⟨h1, h2⟩ := partner_spec hb
      rw [opposite_inl hb, opposite_inl fun h' => h1 (h' h h2.symm).symm]
      exact congrArg _ (eq_partner T.sideLeTwo (g := h.1) (j := h.2) h1.symm h2.symm).symm
  · exact opposite_inl_of_isBoundarySide h.2

theorem opposite_ne (h) : opposite T h ≠ h := by
  rcases h with h | h
  · by_cases hb : IsBoundarySide T.side h.1 h.2
    · simp [opposite_inl_of_isBoundarySide hb]
    · simpa [opposite_inl hb] using (partner_spec hb).1
  · exact Sum.inl_ne_inr

end dualFatGraph

/-- The **fat graph dual to an ideal triangulation**.  It has one vertex in every triangle, whose
half-edges are the sides of the triangle in the cyclic order given by the orientation of the
surface.  The half-edges across two sides that are glued together form an internal edge.  The
half-edge across a boundary side forms an external edge together with its end on the boundary, which
is a half-edge on its own.

Convention: the end of an external edge on the boundary counts as a vertex of valence one; the vertices in the triangles have valence three.
Convention: the surface has the orientation in which the sides `0, 1, 2` of every triangle follow each other counterclockwise; an ideal triangulation lists them so, and glued sides have opposite directions, so that the orientations of the triangles agree.

See more: standard; fock-goncharov-moduli-local-systems p.46 -/
def dualFatGraph : CombinatorialMap where
  H := (F × Fin 3) ⊕ {h : F × Fin 3 // IsBoundarySide T.side h.1 h.2}
  fintype := have := T.finite_faces; Fintype.ofFinite _
  decEq := Classical.decEq _
  rot := Equiv.sumCongr (Equiv.prodCongrRight fun _ => Equiv.addRight 1) (Equiv.refl _)
  opp := Function.Involutive.toPerm _ (dualFatGraph.opposite_opposite (T := T))
  opp_opp := dualFatGraph.opposite_opposite
  opp_ne := dualFatGraph.opposite_ne

end Published5

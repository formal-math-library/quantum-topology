import Canon.Other.Proofs.Lemmas.Skein.BandModel.Layout

/-!
# Paths along lists of edges

A path that follows the edges of a band graph is homotopic to the concatenation of a list of edges,
each with a direction.
-/

noncomputable section

open Set

namespace Canon.Skein.BandModel.BandData

variable {F : Type*} [TopologicalSpace F] {G : BandData F}

/-- The path is homotopic to the edges of the list run through one after the other, an edge with
`true` from its first square to its last. -/
inductive IsEdgeWalk (G : BandData F) :
    ∀ {v w : Fin G.numVertices}, List (Fin G.numEdges × Bool) →
      Path (G.center v) (G.center w) → Prop
  | nil {v : Fin G.numVertices} (γ : Path (G.center v) (G.center v))
      (h : γ.Homotopic (Path.refl _)) : IsEdgeWalk G [] γ
  | cons (s : Fin G.numEdges × Bool) {w : Fin G.numVertices}
      (α : Path (G.center (G.sideSquare (s.1, !s.2))) (G.center (G.sideSquare (s.1, s.2))))
      (hα : ∀ t : unitInterval,
        α t = G.edgePoint s.1 (-1 + (G.length s.1 + 2) * bif s.2 then (t : ℝ) else 1 - t))
      {L : List (Fin G.numEdges × Bool)}
      {δ : Path (G.center (G.sideSquare (s.1, s.2))) (G.center w)} (hδ : IsEdgeWalk G L δ)
      {ε : Path (G.center (G.sideSquare (s.1, !s.2))) (G.center w)}
      (h : ε.Homotopic (α.trans δ)) : IsEdgeWalk G (s :: L) ε

namespace IsEdgeWalk

variable {u v w : Fin G.numVertices} {L L' : List (Fin G.numEdges × Bool)}

/-- A path homotopic to one along a list of edges runs along it. -/
lemma of_homotopic {γ δ : Path (G.center v) (G.center w)} (h : G.IsEdgeWalk L γ)
    (hh : δ.Homotopic γ) : G.IsEdgeWalk L δ := by
  cases h with
  | nil _ h => exact .nil δ (hh.trans h)
  | cons s α hα hδ h => exact .cons s α hα hδ (hh.trans h)

/-- Concatenated paths run along the concatenated lists. -/
lemma trans {γ : Path (G.center u) (G.center v)} {δ : Path (G.center v) (G.center w)}
    (hγ : G.IsEdgeWalk L γ) (hδ : G.IsEdgeWalk L' δ) :
    G.IsEdgeWalk (L ++ L') (γ.trans δ) := by
  induction hγ with
  | nil γ h =>
    exact hδ.of_homotopic ((h.hcomp (.refl _)).trans ⟨Path.Homotopy.reflTrans δ⟩)
  | cons s α hα hδ' h ih =>
    exact .cons s α hα (ih hδ) ((h.hcomp (.refl _)).trans ⟨Path.Homotopy.transAssoc _ _ _⟩)

/-- An edge runs along itself. -/
lemma single (s : Fin G.numEdges × Bool)
    (α : Path (G.center (G.sideSquare (s.1, !s.2))) (G.center (G.sideSquare (s.1, s.2))))
    (hα : ∀ t : unitInterval,
      α t = G.edgePoint s.1 (-1 + (G.length s.1 + 2) * bif s.2 then (t : ℝ) else 1 - t)) :
    G.IsEdgeWalk [s] α :=
  .cons s α hα (.nil (Path.refl _) (.refl _)) ⟨(Path.Homotopy.transRefl α).symm⟩

/-- A reversed path runs along some list of edges. -/
lemma exists_symm {γ : Path (G.center v) (G.center w)} (h : G.IsEdgeWalk L γ) :
    ∃ L', G.IsEdgeWalk L' γ.symm := by
  induction h with
  | nil γ h => exact ⟨[], .nil _ (by simpa using h.symm₂)⟩
  | cons s α hα hδ h ih =>
    obtain ⟨L', hL'⟩ := ih
    obtain ⟨e, b⟩ := s
    refine ⟨L' ++ [(e, !b)], (hL'.trans ?_).of_homotopic (by simpa using h.symm₂)⟩
    cases b
    · refine single (e, true) α.symm fun t => ?_
      rw [Path.symm_apply, Function.comp_apply, hα]
      simp [unitInterval.symm]
    · refine single (e, false) α.symm fun t => ?_
      rw [Path.symm_apply, Function.comp_apply, hα]
      simp [unitInterval.symm]

end IsEdgeWalk

/-- A path that follows the edges runs along a list of edges. -/
theorem Follows.exists_isEdgeWalk {v w : Fin G.numVertices} {γ : Path (G.center v) (G.center w)}
    (h : G.Follows γ) : ∃ L, G.IsEdgeWalk L γ := by
  induction h with
  | refl γ h => exact ⟨[], .nil γ h⟩
  | edge e γ h => exact ⟨[(e, true)], .single (e, true) γ h⟩
  | symm _ ih =>
    obtain ⟨L, hL⟩ := ih
    exact hL.exists_symm
  | trans _ _ h ihγ ihδ =>
    obtain ⟨L, hL⟩ := ihγ
    obtain ⟨L', hL'⟩ := ihδ
    exact ⟨L ++ L', (hL.trans hL').of_homotopic h⟩

end Canon.Skein.BandModel.BandData

import Canon.Published2.FatGraph.Corner
import Mathlib.Tactic.FinCases

/-!
# Tests for the corners of the faces of a fat graph
-/

namespace Published2.FatGraph.CornerSanity

variable {V L : Type*} (Γ : FatGraph V L)

/-- The end of a link is a corner of the face on its left. -/
theorem isCorner_target (i : L) : IsCorner Γ (Γ.target i) (faceOf Γ i) :=
  Or.inl ⟨i, rfl, rfl⟩

/-- The start of a link is a corner of the face on its left too: the boundary walk arrives
there before it runs along the link. -/
theorem isCorner_source (i : L) : IsCorner Γ (Γ.source i) (faceOf Γ i) := by
  refine Or.inl ⟨Γ.facePerm.symm i, ?_, ?_⟩
  · have h : Γ.next (Γ.facePerm.symm i) = Γ.reverse i := by
      have h1 : Γ.reverse (Γ.next (Γ.facePerm.symm i)) = i := Γ.facePerm.apply_symm_apply i
      rw [← h1, Γ.reverse_reverse, h1]
    rw [← Γ.target_next, h]
    rfl
  · refine congrArg Sum.inl (Quotient.sound ?_)
    exact Equiv.Perm.sameCycle_symm_apply_left.2 (Equiv.Perm.SameCycle.refl _ _)

/-- Every vertex is a corner of some face. -/
theorem exists_face (x : V) : ∃ p, IsCorner Γ x p := by
  by_cases h : ∀ i, Γ.target i ≠ x
  · exact ⟨_, Or.inr ⟨h, rfl⟩⟩
  · push Not at h
    obtain ⟨i, rfl⟩ := h
    exact ⟨_, isCorner_target Γ i⟩

/-- Every face has a corner. -/
theorem exists_corner (p : Face Γ) : ∃ x, IsCorner Γ x p := by
  rcases p with q | ⟨x, h⟩
  · obtain ⟨i, rfl⟩ := Quotient.exists_rep q
    exact ⟨_, isCorner_target Γ i⟩
  · exact ⟨x, Or.inr ⟨h, rfl⟩⟩

/-- A vertex without links is the only corner of its face and of no other. -/
theorem isCorner_iff_of_isolated {x : V} (h : ∀ i, Γ.target i ≠ x) :
    (∀ p, IsCorner Γ x p ↔ p = Sum.inr ⟨x, h⟩) ∧ ∀ y, IsCorner Γ y (Sum.inr ⟨x, h⟩) ↔ y = x := by
  refine ⟨fun p => ⟨?_, fun e => Or.inr ⟨h, e.symm⟩⟩, fun y => ⟨?_, fun e => ?_⟩⟩
  · rintro (⟨i, hi, -⟩ | ⟨_, e⟩)
    · exact absurd hi (h i)
    · exact e.symm
  · rintro (⟨i, -, e⟩ | ⟨_, e⟩)
    · exact absurd e Sum.inl_ne_inr
    · exact congrArg Subtype.val (Sum.inr_injective e)
  · subst e
    exact Or.inr ⟨h, rfl⟩

/-- A loop at the vertex `0` with an edge from `0` to the vertex `1` on one side: the links `0`, `1`
are the two directions of the loop, the link `2` points to `0` and its reversal `3` to `1`. -/
def lollipop : FatGraph (Fin 2) (Fin 4) where
  reverse := ![1, 0, 3, 2]
  reverse_reverse := by decide
  reverse_ne := by decide
  target := ![0, 0, 0, 1]
  next := ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩
  target_next := by decide
  sameCycle := by decide
  finite_links := inferInstance
  finite_vertices := inferInstance
  marked := ∅
  marked_face := fun _ => Iff.rfl
  markedVertices := ∅
  target_ne_markedVertices := fun _ _ h => h.elim

/-- Value: the face inside the loop has the one corner `0`, and the end of the edge on the other
side is no corner of it; the face outside has both vertices as corners. -/
theorem lollipop_isCorner :
    (∀ x, IsCorner lollipop x (faceOf lollipop 0) ↔ x = 0) ∧
      ∀ x, IsCorner lollipop x (faceOf lollipop 1) := by
  have h : ∀ x i, IsCorner lollipop x (faceOf lollipop i) ↔
      ∃ j, lollipop.target j = x ∧ lollipop.facePerm.SameCycle j i := by
    intro x i
    constructor
    · rintro (⟨j, hj, e⟩ | ⟨_, e⟩)
      · exact ⟨j, hj, Quotient.exact (Sum.inl_injective e)⟩
      · exact absurd e.symm Sum.inl_ne_inr
    · rintro ⟨j, hj, e⟩
      exact Or.inl ⟨j, hj, congrArg Sum.inl (Quotient.sound e)⟩
  simp only [h]
  decide

end Published2.FatGraph.CornerSanity

/-
Tests for cutting surfaces along graphs.
-/
import Canon.Lemmas.Links3.Surface.FlagSurfacePart
import Canon.Lemmas.Links3.Surface.SmallFlagSurface
import Canon.Published3.Surface.FlagSurfaceBoundary
import Canon.Published3.Surface.FlagSurfaceCut

namespace Published3.FlagSurface.CutAlongSanity

variable {Φ : Type*} (S : FlagSurface Φ)

/-- The sides of the edges in `E` are on the boundary afterwards, and no others. -/
theorem mem_boundary_cutAlong (E : Set (S.Cell 1)) (x : Φ) :
    x ∈ (S.cutAlong E).boundary ↔ x ∈ S.boundary ∨ S.cellOf 1 x ∈ E := by
  change S.cutSwitch E 2 x = x ↔ S.switch 2 x = x ∨ _
  by_cases h : S.cellOf 1 x ∈ E <;> simp [cutSwitch, h]

/-- The faces stay the same. -/
theorem cellOf_cutAlong_two_iff (E : Set (S.Cell 1)) (x y : Φ) :
    (S.cutAlong E).cellOf 2 x = (S.cutAlong E).cellOf 2 y ↔ S.cellOf 2 x = S.cellOf 2 y := by
  rw [cellOf_eq_iff, cellOf_eq_iff]
  have : ∀ a b : Φ, (∃ j ≠ 2, b = (S.cutAlong E).switch j a) ↔ ∃ j ≠ 2, b = S.switch j a :=
    fun a b => exists_congr fun j => and_congr_right fun hj => by
      rw [show (S.cutAlong E).switch j a = S.switch j a from if_neg fun h => hj h.1]
  simp only [this]

/-- Cutting along no edges changes nothing. -/
theorem switch_cutAlong_empty (k : Fin 3) (x : Φ) : (S.cutAlong ∅).switch k x = S.switch k x :=
  if_neg fun h => h.2

/-- When all sides of a polygon with two sides are cut free, a disc is left. -/
theorem isDisc_cutAlong {S : FlagSurface (Bool × Bool)}
    (h : ∀ x y, y = x ∨ y = S.switch 0 x ∨ y = S.switch 1 x ∨ y = S.switch 0 (S.switch 1 x)) :
    (S.cutAlong Set.univ).IsDisc := by
  have h2 : ∀ y, y ∈ (S.cutAlong Set.univ).boundary := fun y =>
    (mem_boundary_cutAlong S _ y).2 (Or.inr trivial)
  have hk : ∀ k ≠ 2, ∀ y, (S.cutAlong Set.univ).switch k y = S.switch k y := fun k hk y =>
    if_neg fun h => hk h.1
  have hx : (S.cutAlong Set.univ).component (true, true) = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    have h0 := MulAction.mem_orbit_self (M := Subgroup.closure
      (Set.range (S.cutAlong Set.univ).switch)) ((true, true) : Bool × Bool)
    obtain rfl | rfl | rfl | rfl := h (true, true) y
    · exact h0
    · exact hk 0 (by decide) _ ▸ switch_mem_component_iff.2 h0
    · exact hk 1 (by decide) _ ▸ switch_mem_component_iff.2 h0
    · rw [← hk 1 (by decide), ← hk 0 (by decide)]
      exact switch_mem_component_iff.2 (switch_mem_component_iff.2 h0)
  exact ⟨⟨_, h2 _, hx⟩, eulerChar_of_polygon h2 hx⟩

/-- **The sphere cut along a segment** is a disc. -/
theorem isDisc_segment : (SmallFlagSurface.segment.cutAlong Set.univ).IsDisc :=
  isDisc_cutAlong (by decide)

/-- **The projective plane cut along a line** is a disc. -/
theorem isDisc_projectivePlane : (SmallFlagSurface.projectivePlane.cutAlong Set.univ).IsDisc :=
  isDisc_cutAlong (by decide)

/-- **The sphere cut along a loop** is not connected. -/
theorem component_loop (x : Bool × Bool) :
    (SmallFlagSurface.loop.cutAlong Set.univ).component x ⊆ {y | y.1 = x.1} := by
  refine component_subset rfl fun k y hy => ?_
  by_cases hk : k = 2
  · subst hk
    rwa [show (SmallFlagSurface.loop.cutAlong Set.univ).switch 2 y = y from if_pos ⟨rfl, trivial⟩]
  · rw [show (SmallFlagSurface.loop.cutAlong Set.univ).switch k y = _ from if_neg fun h => hk h.1]
    have : ∀ k ≠ 2, ∀ y, (SmallFlagSurface.loop.switch k y).1 = y.1 := by decide
    exact (this k hk y).trans hy

end Published3.FlagSurface.CutAlongSanity

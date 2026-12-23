/-
Tests for the state of a link diagram given by heights.
-/
import Canon.Published3.Diagram.HeightState
import Canon.Diagram.Alternating
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.Dart
import Mathlib.Data.ZMod.Basic

/-!
# Tests for `Published3.HeightFunction`

* Every diagram is the state of its plane curves given by some heights, and only the order of the
  heights matters.
* Heights in the opposite order give the mirror image.
* The curve of the trefoil diagram with heights that fall along the knot: one crossing is changed,
  and the diagram is no longer alternating.
* The curves of the Hopf link with one circle above the other: the two crossings have opposite
  signs.
-/

namespace Published3

namespace HeightFunction

open Diagram

variable {D : PD} {α : Type*} [LinearOrder α]

/-- At a crossing the higher strand passes over. -/
theorem isOver_iff (h : HeightFunction D α) (d : D.Dart) :
    h.diagram.isOver d = true ↔ h.height (D.rot d) < h.height d :=
  decide_eq_true_iff

/-- **Every diagram is given by heights**: put the strands that pass over at height `1` and those
that pass under at height `0`. -/
theorem exists_diagram_eq (D : PD) : ∃ h : HeightFunction D ℕ, h.diagram = D := by
  have hrot : ∀ d : D.Dart, D.isOver (D.rot d) = !D.isOver d := fun d => D.isOver_rot d.1 d.2
  refine ⟨⟨fun d => if D.isOver d then 1 else 0, fun d => ?_, fun d => ?_⟩, ?_⟩
  · rw [← D.rot_rot, hrot, hrot, Bool.not_not]
  · rw [hrot]
    cases D.isOver d <;> decide
  · have : (fun d : D.Dart => decide ((if D.isOver (D.rot d) then 1 else 0) <
        if D.isOver d then 1 else 0)) = D.isOver := funext fun d => by
      rw [hrot]
      cases D.isOver d <;> rfl
    obtain ⟨n, e, h1, h2, o, h3, l⟩ := D
    simp only [diagram]
    congr

/-- Only the order of the heights matters. -/
theorem diagram_comp {β : Type*} [LinearOrder β] (h : HeightFunction D α) (f : α → β)
    (hf : StrictMono f) :
    HeightFunction.diagram (D := D) ⟨fun d => f (h.height d), fun d => congrArg f (h.height_opp d),
      fun d => hf.injective.ne (h.height_rot d)⟩ = h.diagram := by
  simp only [diagram, hf.lt_iff_lt]

/-- **The mirror image**: when the heights are turned upside down, over and under are exchanged. -/
theorem diagram_toDual (h : HeightFunction D α) :
    HeightFunction.diagram (D := D) (α := αᵒᵈ) ⟨fun d => OrderDual.toDual (h.height d),
      fun d => congrArg _ (h.height_opp d),
      fun d => OrderDual.toDual.injective.ne (h.height_rot d)⟩ = h.diagram.mirror := by
  simp only [diagram, PD.mirror, OrderDual.toDual_lt_toDual]
  congr 1
  funext d
  rw [← decide_not, decide_eq_decide]
  exact ⟨fun hlt => not_lt.2 hlt.le, fun hlt => lt_of_le_of_ne (not_lt.1 hlt) (h.height_rot d).symm⟩

/-! ### Examples -/

/-- Heights for the curve of the trefoil diagram that fall along the knot.  From a point before the
third crossing on, the curve runs through the crossings `2`, `1`, `0`, `2`, `1`, `0`. -/
def fallingTrefoil : HeightFunction Example.trefoilLeft ℕ where
  height d := match d.1.val, (d.2 = 1 ∨ d.2 = 3 : Bool) with
    | 2, true => 6
    | 1, false => 5
    | 0, true => 4
    | 2, false => 3
    | 1, true => 2
    | _, _ => 1
  height_opp := by decide
  height_rot := by decide

/-- **A descending diagram**: with these heights the second crossing of the left trefoil is changed,
and the diagram is no longer alternating. -/
theorem diagram_fallingTrefoil :
    (∀ c, Example.trefoilLeft.oddOver c = true) ∧
      (∀ c, fallingTrefoil.diagram.oddOver c = decide (c.1 ≠ 1)) ∧
      Example.trefoilLeft.IsAlternating ∧ ¬ fallingTrefoil.diagram.IsAlternating := by
  decide

/-- Heights for the curves of the Hopf link in which one of the two circles lies above the other. -/
def stackedHopf : HeightFunction Example.hopf ℕ where
  height d := if (d.1.val = 0) = (d.2 = 1 ∨ d.2 = 3) then 1 else 0
  height_opp := by decide
  height_rot := by decide

/-- **One circle above the other**: the crossings have opposite signs, so that the linking number is
`0`, while both crossings of the Hopf link are positive. -/
theorem writhe_stackedHopf :
    stackedHopf.diagram.writhe ⟨Example.hopfOrientation.out, Example.hopfOrientation.out_edge,
      Example.hopfOrientation.out_opp, Example.hopfOrientation.loopDir⟩ = 0 ∧
      Example.hopf.writhe Example.hopfOrientation = 2 := by
  decide

end HeightFunction

end Published3

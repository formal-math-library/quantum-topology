import Canon.Published.LinkDiagram.DualState
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.DualState

/-!
# Tests for the dual of a Kauffman state

The dual state is the only state whose new arcs at every crossing differ from those of the given
state. Taking the dual twice gives back the state, the dual of the all-`A` state is the all-`B`
state, and a state resolves the mirror image of a diagram as its dual resolves the diagram. The
dual state lemma bounds the number of circles of a state and its dual. For the left-handed trefoil
the all-`A` state and its dual have `3` and `2` circles, which attains the bound, and a state with
one `B`-smoothing and its dual have `2` and `1` circles, which does not.
-/

namespace Published.LinkDiagram

namespace DualStateSanity

open Diagram

variable {D : PD}

/-- A state and its dual join every end of a strand at a crossing to different ends. -/
theorem smooth_dualState_ne (s : D.State) (d : D.Dart) :
    D.smooth (dualState s) d ≠ D.smooth s d := by
  have key : ∀ j : ZMod 4, j + 1 ≠ j - 1 := by decide
  have hd : D.isOver d = dualState s d.1 ↔ ¬D.isOver d = s d.1 := by
    unfold dualState
    cases s d.1 <;> simp
  unfold PD.smooth
  by_cases h : D.isOver d = s d.1
  · rw [if_neg fun h' => hd.1 h' h, if_pos h]
    exact fun e => key d.2 (congrArg Prod.snd e).symm
  · rw [if_pos (hd.2 h), if_neg h]
    exact fun e => key d.2 (congrArg Prod.snd e)

/-- The dual of a state `s` is the only state that resolves every crossing differently from `s`. -/
theorem eq_dualState_iff (s t : D.State) :
    t = dualState s ↔ ∀ d, D.smooth t d ≠ D.smooth s d := by
  refine ⟨fun h d => h ▸ smooth_dualState_ne s d, fun h => funext fun c => ?_⟩
  by_contra hc
  refine h (c, 0) ?_
  have hc' : t c = s c := by
    unfold dualState at hc
    revert hc
    cases t c <;> cases s c <;> simp
  simp [PD.smooth, hc']

/-- The dual of the dual of a state is the state. -/
theorem dualState_dualState (s : D.State) : dualState (dualState s) = s :=
  funext fun c => Bool.not_not (s c)

/-- The state with the `A`-smoothing at every crossing and the state with the `B`-smoothing at every
crossing are dual to each other. -/
theorem dualState_false_true (D : PD) :
    dualState (fun _ => false : D.State) = (fun _ => true) ∧
      dualState (fun _ => true : D.State) = fun _ => false :=
  ⟨rfl, rfl⟩

/-- The dual state is the complement in the Boolean algebra of the states. -/
theorem dualState_eq_compl (s : D.State) : dualState s = sᶜ := rfl

/-- The mirror image of a diagram is resolved by a state as the diagram by the dual state. -/
theorem smooth_mirror (s : D.State) : D.mirror.smooth s = D.smooth (dualState s) := by
  have key : ∀ a b : Bool, (!a) = b ↔ a = !b := by decide
  exact funext fun d => if_congr (key (D.isOver d) (s d.1)) rfl rfl

/-- The diagram with the crossings changed at which the state `s` has the `B`-smoothing. -/
private def changed (s : D.State) : PD :=
  { D with
    isOver := fun d => D.isOver d ^^ s d.1
    isOver_rot := fun c i => by rw [D.isOver_rot c i, Bool.not_xor] }

/-- **The dual state lemma.** A state of a diagram with `n` crossings and its dual have together at
most `n + 2 k` circles, where `k` is the number of pieces of the diagram. -/
theorem numCircles_add_numCircles_dualState_le (s : D.State) :
    D.numCircles s + D.numCircles (dualState s) ≤
      D.numCrossings + 2 * (D.numPieces + D.loops) := by
  have h0 : (changed s).smooth (fun _ => false) = D.smooth s := by
    have key : ∀ a b : Bool, (a ^^ b) = false ↔ a = b := by decide
    exact funext fun d => if_congr (key (D.isOver d) (s d.1)) rfl rfl
  have h1 : (changed s).smooth (fun _ => true) = D.smooth (dualState s) := by
    have key : ∀ a b : Bool, (a ^^ b) = true ↔ a = !b := by decide
    exact funext fun d => if_congr (key (D.isOver d) (s d.1)) rfl rfl
  have hp : (changed s).numPieces = D.numPieces := by
    rw [← PD.pieceCount_edge, ← PD.pieceCount_edge]
    rfl
  have h := (changed s).numCircles_add_numCircles_le
  have e0 : (changed s).numCircles (fun _ => false) = D.numCircles s := by
    rw [PD.numCircles_eq, PD.numCircles_eq, h0]
    rfl
  have e1 : (changed s).numCircles (fun _ => true) = D.numCircles (dualState s) := by
    rw [PD.numCircles_eq, PD.numCircles_eq, h1]
    rfl
  rw [e0, e1, hp] at h
  exact h

/-- The all-`A` state of the left-handed trefoil has three circles and its dual has two. -/
theorem numCircles_trefoil_allA :
    Example.trefoilLeft.numCircles (fun _ : Fin 3 => false) = 3 ∧
      Example.trefoilLeft.numCircles
        (dualState (D := Example.trefoilLeft) fun _ : Fin 3 => false) = 2 := by
  decide

/-- A state of the left-handed trefoil with one `B`-smoothing has two circles and its dual, which
has two `B`-smoothings, has one. -/
theorem numCircles_trefoil_single (a : Fin 3) :
    Example.trefoilLeft.numCircles (fun c : Fin 3 => decide (c = a)) = 2 ∧
      Example.trefoilLeft.numCircles
        (dualState (D := Example.trefoilLeft) fun c : Fin 3 => decide (c = a)) = 1 := by
  revert a
  decide

end DualStateSanity

end Published.LinkDiagram

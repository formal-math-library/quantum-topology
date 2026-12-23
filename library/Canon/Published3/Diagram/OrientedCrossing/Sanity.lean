/-
Tests for changing and smoothing one crossing of an oriented link diagram.
-/
import Canon.Published3.Diagram.OrientedCrossing
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.SkeinWrithe

namespace Published3

namespace OrientedCrossingSanity

open Diagram Diagram.Example

/-! ### Changing a crossing -/

/-- Changing a crossing reverses its sign. -/
theorem sign_switchCrossing (X : Σ D : PD, D.Orientation) (c : X.1.Crossing) :
    (switchCrossing X c).1.sign (switchCrossing X c).2 c = -X.1.sign X.2 c :=
  PD.sign_crossingChange_self X.1 X.2 c

/-- Changing a crossing twice gives back the oriented diagram. -/
theorem switchCrossing_switchCrossing (X : Σ D : PD, D.Orientation) (c : X.1.Crossing) :
    switchCrossing (switchCrossing X c) c = X :=
  PD.crossingChange_crossingChange X.1 X.2 c

/-- The positive Hopf link with its first crossing changed has one crossing of each sign. -/
theorem sign_switchCrossing_hopf :
    (List.finRange 2).map ((switchCrossing ⟨hopf, hopfOrientation⟩ (0 : Fin 2)).1.sign
      (switchCrossing ⟨hopf, hopfOrientation⟩ (0 : Fin 2)).2) = [-1, 1] := by decide

/-! ### Smoothing a crossing along the orientation -/

theorem isInduced (X : Σ D : PD, D.Orientation) (c : X.1.Crossing) :
    X.2.IsInduced c (X.1.orientedState X.2 c) (smoothCrossing X c).2 :=
  ⟨fun _ => rfl, fun _ h _ => dif_pos h, fun j _ =>
    (dif_neg (Nat.not_lt.2 (Nat.le_add_right _ _))).trans (by rw [Nat.add_sub_cancel_left])⟩

/-- At a positive crossing the diagram, the diagram with the crossing changed and its smoothing form
a skein triple `(L₊, L₋, L₀)`. -/
theorem isSkeinTriple_of_pos (X : Σ D : PD, D.Orientation) (c : X.1.Crossing)
    (h : X.1.sign X.2 c = 1) : PD.IsSkeinTriple X (switchCrossing X c) (smoothCrossing X c) :=
  PD.isSkeinTriple_of_pos X.1 X.2 c _ h rfl _ (isInduced X c)

/-- At a negative crossing the diagram is the diagram `L₋` of a skein triple. -/
theorem isSkeinTriple_of_neg (X : Σ D : PD, D.Orientation) (c : X.1.Crossing)
    (h : X.1.sign X.2 c = -1) :
    PD.IsSkeinTriple (switchCrossing X c) X (smoothCrossing (switchCrossing X c) c) := by
  have h' := isSkeinTriple_of_pos (switchCrossing X c) c
    ((sign_switchCrossing X c).trans (by rw [h]; rfl))
  rwa [switchCrossing_switchCrossing] at h'

/-- Smoothing a crossing removes its sign from the writhe. -/
theorem writhe_smoothCrossing (X : Σ D : PD, D.Orientation) (c : X.1.Crossing) :
    (smoothCrossing X c).1.writhe (smoothCrossing X c).2 = X.1.writhe X.2 - X.1.sign X.2 c :=
  PD.writhe_resolve X.1 X.2 c _ _ (isInduced X c)

/-- A crossing of a knot with itself splits the knot: the trefoil becomes a link with two
components, the positive Hopf link for the right-handed trefoil. -/
theorem smoothCrossing_trefoil :
    (smoothCrossing ⟨trefoilRight, trefoilRightOrientation⟩ (0 : Fin 3)).1.numComponentsB = 2 ∧
      (List.finRange 2).map
        ((smoothCrossing ⟨trefoilRight, trefoilRightOrientation⟩ (0 : Fin 3)).1.sign
          (smoothCrossing ⟨trefoilRight, trefoilRightOrientation⟩ (0 : Fin 3)).2) = [1, 1] := by
  decide

/-- A crossing of two components joins them: both Hopf links become a knot. -/
theorem smoothCrossing_hopf :
    (smoothCrossing ⟨hopf, hopfOrientation⟩ (0 : Fin 2)).1.numComponentsB = 1 ∧
      (smoothCrossing ⟨hopf, hopfOrientationNeg⟩ (0 : Fin 2)).1.numComponentsB = 1 := by decide

/-- The remaining crossing of the positive Hopf link keeps the directions of its four darts. -/
theorem out_smoothCrossing_hopf :
    [0, 1, 2, 3].map (fun i : ZMod 4 => (smoothCrossing ⟨hopf, hopfOrientation⟩ (0 : Fin 2)).2.out
      ((0 : Fin 1), i)) = [0, 1, 2, 3].map (fun i : ZMod 4 => hopfOrientation.out ((1 : Fin 2), i)) := by
  decide

/-- The diagram of the unknot with one crossing falls apart into two circles, one leaving the
crossing at the dart `2` and one arriving there at the dart `0`. -/
theorem smoothCrossing_kink :
    (smoothCrossing ⟨kink, kinkOrientation⟩ (0 : Fin 1)).1.numCrossings = 0 ∧
      (smoothCrossing ⟨kink, kinkOrientation⟩ (0 : Fin 1)).1.loops = 2 ∧
      (List.finRange 2).map (smoothCrossing ⟨kink, kinkOrientation⟩ (0 : Fin 1)).2.loopDir =
        [false, true] := by decide

end OrientedCrossingSanity

end Published3

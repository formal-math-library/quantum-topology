/-
Tests for switching several crossings of an oriented link diagram.
-/
import Canon.Published3.Diagram.SwitchCrossings
import Canon.Published3.Diagram.OrientedCrossing
import Canon.Diagram.Witnesses.Standard

namespace Published3

namespace SwitchCrossingsSanity

open Diagram Diagram.Example

/-- The crossings in `T` have their signs reversed, and the others keep them. -/
theorem sign_switchCrossings (X : Σ D : PD, D.Orientation) (T : Finset X.1.Crossing)
    (c : X.1.Crossing) : (switchCrossings X T).1.sign (switchCrossings X T).2 c =
      if c ∈ T then -X.1.sign X.2 c else X.1.sign X.2 c :=
  PD.sign_crossingChanges X.1 X.2 T c

/-- Every switched crossing changes the writhe by twice its sign. -/
theorem writhe_switchCrossings (X : Σ D : PD, D.Orientation) (T : Finset X.1.Crossing) :
    (switchCrossings X T).1.writhe (switchCrossings X T).2 =
      X.1.writhe X.2 - 2 * ∑ c ∈ T, X.1.sign X.2 c :=
  PD.writhe_crossingChanges X.1 X.2 T

/-- Nothing is switched when the set is empty. -/
theorem switchCrossings_empty (X : Σ D : PD, D.Orientation) : switchCrossings X ∅ = X :=
  PD.sigma_ext rfl (fun _ => rfl) (fun _ => rfl) rfl (fun _ => rfl) fun _ _ _ => rfl

/-- For one crossing this is the crossing change. -/
theorem switchCrossings_singleton (X : Σ D : PD, D.Orientation) (c : X.1.Crossing) :
    switchCrossings X {c} = switchCrossing X c :=
  PD.sigma_ext rfl (fun _ => rfl) (fun (d : X.1.Dart) => by
    show (if d.1 = c then !X.1.isOver d else X.1.isOver d) =
      if d.1 ∈ ({c} : Finset X.1.Crossing) then !X.1.isOver d else X.1.isOver d
    simp only [Finset.mem_singleton]) rfl (fun _ => rfl) fun _ _ _ => rfl

/-- The crossings can be switched one after the other. -/
theorem switchCrossings_insert (X : Σ D : PD, D.Orientation) (T : Finset X.1.Crossing)
    (c : X.1.Crossing) (hc : c ∉ T) :
    switchCrossings X (insert c T) = switchCrossing (switchCrossings X T) c :=
  PD.crossingChanges_insert X.1 X.2 T hc

/-- Switching the crossings in `T` and then those in `U` switches the crossings that lie in exactly
one of the two sets. -/
theorem switchCrossings_switchCrossings (X : Σ D : PD, D.Orientation) (T U : Finset X.1.Crossing) :
    switchCrossings (switchCrossings X T) U = switchCrossings X (symmDiff T U) :=
  PD.sigma_ext rfl (fun _ => rfl) (fun (d : X.1.Dart) => by
    show (if d.1 ∈ symmDiff T U then !X.1.isOver d else X.1.isOver d) =
      if d.1 ∈ U then !(if d.1 ∈ T then !X.1.isOver d else X.1.isOver d)
      else if d.1 ∈ T then !X.1.isOver d else X.1.isOver d
    by_cases h1 : d.1 ∈ T <;> by_cases h2 : d.1 ∈ U <;> simp [Finset.mem_symmDiff, h1, h2]) rfl
    (fun _ => rfl) fun _ _ _ => rfl

/-- Switching all crossings gives the mirror image. -/
theorem switchCrossings_univ (X : Σ D : PD, D.Orientation) :
    (switchCrossings X Finset.univ).1 = X.1.mirror :=
  PD.ext' rfl (fun _ => rfl) (fun (d : X.1.Dart) => by
    show (!X.1.isOver d) = if d.1 ∈ Finset.univ then !X.1.isOver d else X.1.isOver d
    rw [if_pos (Finset.mem_univ _)]) rfl

/-- The right-handed trefoil has three positive crossings; with two of them switched, the third one
alone is positive. -/
theorem sign_switchCrossings_trefoil :
    (List.finRange 3).map ((switchCrossings ⟨trefoilRight, trefoilRightOrientation⟩
      ({0, 1} : Finset (Fin 3))).1.sign (switchCrossings ⟨trefoilRight, trefoilRightOrientation⟩
        ({0, 1} : Finset (Fin 3))).2) = [-1, -1, 1] := by decide

/-- The strands of the trefoil keep their directions. -/
theorem out_switchCrossings_trefoil :
    [0, 1, 2, 3].map (fun i : ZMod 4 => (switchCrossings ⟨trefoilRight, trefoilRightOrientation⟩
      ({0, 1} : Finset (Fin 3))).2.out ((0 : Fin 3), i)) =
      [0, 1, 2, 3].map fun i : ZMod 4 => trefoilRightOrientation.out ((0 : Fin 3), i) := by decide

end SwitchCrossingsSanity

end Published3

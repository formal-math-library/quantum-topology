/-
Tests for the crossing changes of a parenthesised link diagram.
-/
import Canon.Published2.KontsevichIntegral.LinkDiagrams
import Canon.Published2.ParenthesizedDiagram.CrossingChange
import Canon.Published2.ParenthesizedDiagram.CrossingSum

/-!
# Tests for crossing changes

Both crossings of the Hopf link diagram changed give its mirror image, and one crossing changed
gives a diagram of two components with linking number `0`.  Crossing changes keep the components,
the cuts and their directions; made twice they give the diagram back, and at levels without a
crossing they do nothing.
-/

namespace Published2.ParenthesizedDiagram.CrossingChangeSanity

open Kontsevich KontsevichIntegral

variable {k : ℕ}

/-- Two diagrams with the same levels and the same lists of points are equal. -/
theorem ext_slices {D D' : ParenthesizedDiagram k} (h : D.slices = D'.slices)
    (hw : D.walk = D'.walk) : D = D' := by
  cases D
  cases D'
  simp_all

/-- Example: changing both crossings of the diagram of the Hopf link gives its mirror image. -/
theorem changeCrossings_hopf :
    ∀ b, changeCrossings (hopfDiagram b) {3, 4} = hopfDiagram (!b) := by
  intro b
  refine ext_slices ?_ rfl
  cases b <;> rfl

/-- Value: the linking number of the Hopf link is `1`, and after one crossing change it is `0`. -/
theorem crossingSum_changeCrossings_hopf :
    crossingSum (hopfDiagram true) 0 1 = 2 ∧
      crossingSum (changeCrossings (hopfDiagram true) {3}) 0 1 = 0 := by
  constructor <;> decide

/-- The levels without a crossing, here those of a maximum, a minimum or a move of brackets,
stay. -/
theorem changeCrossings_hopf_of_no_crossing :
    ∀ b, changeCrossings (hopfDiagram b) {0, 2, 7} = hopfDiagram b := by
  intro b
  refine ext_slices ?_ rfl
  cases b <;> rfl

/-- Without levels nothing is changed. -/
theorem changeCrossings_empty (D : ParenthesizedDiagram k) : changeCrossings D ∅ = D :=
  ext_slices (List.ext_getElem (by simp [changeCrossings]) fun _ _ _ => by
    simp [changeCrossings]) rfl

theorem changeLevel_changeLevel (l : Level) : changeLevel (changeLevel l) = l := by
  rcases l with ⟨⟨p, t⟩ | l, _, _, _, _, _⟩
  · simp [changeLevel, changeShape]
  · rfl

/-- Crossing changes made twice give the diagram back. -/
theorem changeCrossings_changeCrossings (D : ParenthesizedDiagram k) (S : Finset ℕ) :
    changeCrossings (changeCrossings D S) S = D :=
  ext_slices (List.ext_getElem (by simp [changeCrossings]) fun j _ _ => by
    by_cases hj : j ∈ S <;> simp [changeCrossings, hj, changeLevel_changeLevel]) rfl

/-- The components run through the same points, in the same directions. -/
theorem walk_changeCrossings (D : ParenthesizedDiagram k) (S : Finset ℕ) :
    (changeCrossings D S).walk = D.walk ∧ (changeCrossings D S).dirs = D.dirs := by
  refine ⟨rfl, ?_⟩
  rw [ParenthesizedDiagram.dirs, ParenthesizedDiagram.dirs, Level.dirsOf, Level.dirsOf]
  congr 1
  refine List.ext_getElem (by simp [changeCrossings]) fun j _ _ => ?_
  by_cases hj : j ∈ S <;> simp [changeCrossings, hj, changeLevel]

end Published2.ParenthesizedDiagram.CrossingChangeSanity

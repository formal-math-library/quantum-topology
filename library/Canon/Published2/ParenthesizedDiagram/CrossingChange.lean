/-
Crossing changes of decomposed parenthesised link diagrams.
-/
import Canon.Kontsevich.Combinatorial.Diagram
import Canon.Lemmas.Links2.Diagram.CrossingSwitch

/-!
# Crossing changes of a parenthesised diagram

At some crossings of a link diagram the strand in front is moved behind the other one.  In a
decomposed parenthesised diagram a crossing is a level of its own, so the crossings to be changed
are named by their levels; the cuts with their brackets and directions and the components stay.

## Main definition

* `Published2.ParenthesizedDiagram.changeCrossings D S`: the diagram `D` with the crossings of the
  levels in `S` changed.
-/

open Diagram (Elementary)
open Diagram.Sliced (layer orbit_congr orientedRow_map_switch)

namespace Published2.ParenthesizedDiagram

open Kontsevich

/-- The picture of a level with its crossing changed, if it has one. -/
def changeShape : Level.Shape → Level.Shape
  | .inl (positive, t) => .inl (!positive, t)
  | .inr l => .inr l

theorem above_changeShape (l : Level.Shape) : (changeShape l).above = l.above := by
  cases l <;> rfl

theorem below_changeShape (l : Level.Shape) : (changeShape l).below = l.below := by
  cases l <;> rfl

theorem row_changeShape (l : Level.Shape) :
    (changeShape l).row = l.row.map Elementary.switch := by
  cases l with
  | crossing p t i => cases p <;> simp [changeShape, Level.Shape.row, Elementary.switch]
  | _ => simp [changeShape, Level.Shape.row, Elementary.switch]

/-- A level with its crossing changed, if it has one. -/
def changeLevel (l : Level) : Level where
  shape := changeShape l.shape
  top := l.top
  bottom := l.bottom
  unsigned_top := by rw [above_changeShape, l.unsigned_top]
  unsigned_bottom := by rw [below_changeShape, l.unsigned_bottom]
  oriented := by rw [row_changeShape, orientedRow_map_switch, l.oriented]

variable {k : ℕ}

/-- The link diagram obtained from the diagram `D` by **crossing changes** at the levels in `S`: at
the crossing of such a level, if it has one, the strand that passed over now passes under.

See more: cdm-vassiliev-book p.41
See more: cdm-vassiliev-book p.42
Convention: several crossings of a decomposed parenthesised diagram are changed at once, each named by the number of its level, counted from `0` at the top; levels without a crossing stay as they are. -/
def changeCrossings (D : ParenthesizedDiagram k) (S : Finset ℕ) : ParenthesizedDiagram k :=
  let slices := D.slices.mapIdx fun j l => if j ∈ S then changeLevel l else l
  have htop : slices.map Level.top = D.slices.map Level.top :=
    List.ext_getElem (by simp [slices]) fun j _ _ => by simp [slices, changeLevel, apply_ite]
  have hbottom : slices.map Level.bottom = D.slices.map Level.bottom :=
    List.ext_getElem (by simp [slices]) fun j _ _ => by simp [slices, changeLevel, apply_ite]
  have hdirs : Level.dirsOf slices = Level.dirsOf D.slices := by
    simpa [Level.dirsOf, Function.comp_def] using congrArg (List.map Level.signList) htop
  have hlayer : ∀ j, layer ((Level.shapes slices).map Level.Shape.row) j =
        layer ((Level.shapes D.slices).map Level.Shape.row) j ∨
      layer ((Level.shapes slices).map Level.Shape.row) j =
        (layer ((Level.shapes D.slices).map Level.Shape.row) j).map Elementary.switch := fun j => by
    simp only [layer, List.getD_eq_getElem?_getD, Level.shapes, List.getElem?_map, slices,
      List.getElem?_mapIdx]
    cases D.slices[j]? with
    | none => simp
    | some l =>
      by_cases hj : j ∈ S
      · exact .inr (by simp [hj, changeLevel, row_changeShape])
      · exact .inl (by simp [hj])
  { slices := slices
    walk := D.walk
    joins := by rw [Level.IsProduct, htop, hbottom]; exact D.joins
    walk_follows := fun c => by
      obtain ⟨g, hg, hw⟩ := D.walk_follows c
      exact ⟨g, hdirs ▸ hg, by rw [orbit_congr (by simp [slices, Level.shapes]) hlayer, hw]⟩
    exhausts := by
      rw [hdirs, show (Level.shapes slices).length = (Level.shapes D.slices).length by
        simp [slices, Level.shapes]]
      exact D.exhausts
    walk_ne_nil := D.walk_ne_nil
    walk_start := fun c => hdirs ▸ D.walk_start c }

end Published2.ParenthesizedDiagram

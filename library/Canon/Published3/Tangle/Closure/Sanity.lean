/-
Tests for the closures of sliced diagrams.
-/
import Canon.Published3.Tangle.Closure

/-!
# Tests for closures

* The left closure of a vertical strand that runs upwards is a circle that runs counterclockwise,
  and the right closure is a circle that runs clockwise.
* When the left strand of a crossing is closed around the left side, or the right strand around the
  right side, the result is a strand with one curl.
* When no strand is closed, the diagram stays as it is.  Strands can be closed one after the other,
  from the outermost one to the innermost one.
* The closures of a diagram have the same crossings and coupons as the diagram.
-/

namespace Published3.SlicedClosureSanity

open Diagram.Layered SlicedTangle

universe u v

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)}
  {s t : List (TangleEnd I)}

/-- The left closure of a vertical strand: a circle whose right side is that strand. -/
theorem leftClosure_id (a : TangleEnd I) :
    (leftClosure (SlicedTangle.id [a] : SlicedTangle bot top _ _)).1 =
      [([], .cup a.flip, []), ([], .cap a, [])] := rfl

/-- The right closure of a vertical strand: a circle whose left side is that strand. -/
theorem rightClosure_id (a : TangleEnd I) :
    (rightClosure (SlicedTangle.id [a] : SlicedTangle bot top _ _)).1 =
      [([], .cup a, []), ([], .cap a.flip, [])] := by
  simp [rightClosure, partialRightClosure, comp, copy, whiskerLeft, whiskerRight, nestedCups,
    nestedCaps, cupsWord, capsWord, dualEnds, SlicedTangle.id, Layer.whisker]

/-- The left strand of a crossing is closed: a strand with a curl on its left. -/
theorem partialLeftClosure_cross (a : TangleEnd I) (over : Bool) :
    (partialLeftClosure (s := [a]) (t := [a]) [a]
      (ofElementary (.cross a a over) : SlicedTangle bot top _ _)).1 =
      [([], .cup a.flip, [a]), ([a.flip], .cross a a over, []), ([], .cap a, [a])] := rfl

/-- The right strand of a crossing is closed: a strand with a curl on its right. -/
theorem partialRightClosure_cross (a : TangleEnd I) (over : Bool) :
    (partialRightClosure (s := [a]) (t := [a]) [a]
      (ofElementary (.cross a a over) : SlicedTangle bot top _ _)).1 =
      [([a], .cup a, []), ([], .cross a a over, [a.flip]), ([a], .cap a.flip, [])] := by
  simp [partialRightClosure, comp, copy, whiskerLeft, whiskerRight, nestedCups, ofElementary,
    nestedCaps, cupsWord, capsWord, dualEnds, Layer.whisker]

theorem map_whisker (p q p' q' : List (TangleEnd I)) (w : List (SimpleTangle I K)) :
    (w.map (Layer.whisker p q)).map (Layer.whisker p' q') =
      w.map (Layer.whisker (p' ++ p) (q ++ q')) := by
  simp [Layer.whisker]

theorem map_whisker_nil (w : List (SimpleTangle I K)) : w.map (Layer.whisker [] []) = w := by
  simp [funext fun l : SimpleTangle I K => show Layer.whisker [] [] l = l by simp [Layer.whisker]]

/-- When no strand is closed on the left, the diagram stays as it is. -/
theorem partialLeftClosure_nil (T : SlicedTangle bot top s t) :
    (partialLeftClosure [] T).1 = T.1 := by
  simp [partialLeftClosure, comp, copy, whiskerLeft, whiskerRight, nestedCups, nestedCaps, cupsWord,
    capsWord, dualEnds, map_whisker_nil]

/-- When no strand is closed on the right, the diagram stays as it is. -/
theorem partialRightClosure_nil (T : SlicedTangle bot top s t) :
    (partialRightClosure [] (T.copy (List.append_nil s).symm (List.append_nil t).symm)).1 =
      T.1 := by
  simp [partialRightClosure, comp, copy, whiskerLeft, whiskerRight, nestedCups, nestedCaps,
    cupsWord, capsWord, dualEnds, map_whisker_nil]

theorem dualEnds_append (s t : List (TangleEnd I)) :
    dualEnds (s ++ t) = dualEnds t ++ dualEnds s := by
  simp [dualEnds]

theorem cupsWord_append (s t : List (TangleEnd I)) :
    (cupsWord (s ++ t) : List (SimpleTangle I K)) =
      cupsWord s ++ (cupsWord t).map (Layer.whisker s (dualEnds s)) := by
  induction s with
  | nil => simp [cupsWord, dualEnds, map_whisker_nil]
  | cons a s ih => simp [cupsWord, ih, map_whisker, dualEnds_cons, -List.map_map]

theorem capsWord_append (s t : List (TangleEnd I)) :
    (capsWord (s ++ t) : List (SimpleTangle I K)) =
      (capsWord s).map (Layer.whisker (dualEnds t) t) ++ capsWord t := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [capsWord, ih, Layer.whisker, dualEnds_append]

/-- The strands `p ++ q` are closed on the left when first the strands `p`, the outermost ones, and
then the strands `q` are closed. -/
theorem partialLeftClosure_append (p q : List (TangleEnd I))
    (T : SlicedTangle bot top (p ++ q ++ s) (p ++ q ++ t)) :
    (partialLeftClosure (p ++ q) T).1 = (partialLeftClosure q (partialLeftClosure p
      (T.copy (List.append_assoc p q s) (List.append_assoc p q t)))).1 := by
  simp only [partialLeftClosure, comp, copy, whiskerLeft, whiskerRight, nestedCups, nestedCaps,
    dualEnds_append, cupsWord_append, capsWord_append, dualEnds_dualEnds, List.map_append,
    map_whisker, List.append_assoc, List.nil_append, List.append_nil]

/-- The strands `p ++ q` are closed on the right when first the strands `q`, the outermost ones, and
then the strands `p` are closed. -/
theorem partialRightClosure_append (p q : List (TangleEnd I))
    (T : SlicedTangle bot top (s ++ (p ++ q)) (t ++ (p ++ q))) :
    (partialRightClosure (p ++ q) T).1 = (partialRightClosure p (partialRightClosure q
      (T.copy (List.append_assoc s p q).symm (List.append_assoc t p q).symm))).1 := by
  simp only [partialRightClosure, comp, copy, whiskerLeft, whiskerRight, nestedCups, nestedCaps,
    dualEnds_append, cupsWord_append, capsWord_append, dualEnds_dualEnds, List.map_append,
    map_whisker, List.append_assoc, List.nil_append, List.append_nil]

/-- The coupons and the crossings of a diagram, from the bottom to the top. -/
def vertices (w : List (SimpleTangle I K)) : List (K ⊕ TangleEnd I × TangleEnd I × Bool) :=
  w.filterMap fun l => l.2.1.elim (some ∘ .inl) (Sum.elim (fun _ => none)
    (Sum.elim (fun _ => none) (some ∘ .inr)))

theorem vertices_map_whisker (p q : List (TangleEnd I)) (w : List (SimpleTangle I K)) :
    vertices (w.map (Layer.whisker p q)) = vertices w := by
  simp [vertices, List.filterMap_map, Function.comp_def, Layer.whisker]

theorem vertices_append (w w' : List (SimpleTangle I K)) :
    vertices (w ++ w') = vertices w ++ vertices w' :=
  List.filterMap_append ..

theorem vertices_cupsWord (s : List (TangleEnd I)) :
    vertices (cupsWord s : List (SimpleTangle I K)) = [] := by
  induction s with
  | nil => rfl
  | cons a s ih => exact (vertices_map_whisker ..).trans ih

theorem vertices_capsWord (s : List (TangleEnd I)) :
    vertices (capsWord s : List (SimpleTangle I K)) = [] := by
  induction s with
  | nil => rfl
  | cons a s ih => exact ih

/-- A closure on the left has the same coupons and crossings as the diagram. -/
theorem vertices_partialLeftClosure (p : List (TangleEnd I))
    (T : SlicedTangle bot top (p ++ s) (p ++ t)) :
    vertices (partialLeftClosure p T).1 = vertices T.1 := by
  simp [partialLeftClosure, comp, copy, whiskerLeft, whiskerRight, nestedCups, nestedCaps,
    vertices_append, vertices_map_whisker, vertices_cupsWord, vertices_capsWord]

/-- A closure on the right has the same coupons and crossings as the diagram. -/
theorem vertices_partialRightClosure (q : List (TangleEnd I))
    (T : SlicedTangle bot top (s ++ q) (t ++ q)) :
    vertices (partialRightClosure q T).1 = vertices T.1 := by
  simp [partialRightClosure, comp, copy, whiskerLeft, whiskerRight, nestedCups, nestedCaps,
    vertices_append, vertices_map_whisker, vertices_cupsWord, vertices_capsWord]

end Published3.SlicedClosureSanity

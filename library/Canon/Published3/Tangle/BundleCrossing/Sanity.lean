/-
Tests of the crossing of two bundles of strands.
-/
import Canon.Lemmas.Links3.Tangle.BundleCrossing
import Canon.Published3.Tangle.BundleCrossing
import Canon.Published3.Tangle.NestedArcs
import Canon.Published3.Tangle.Writhe

/-!
# Tests for the crossing of two bundles of strands

* Two bundles of one strand cross in one elementary crossing; the crossings of a strand with a pair
  of strands, on both sides, are written out.  Bundles of `m` and `n` strands cross `m * n` times.
* When all strands run upwards and the first bundle is over, all crossings are positive.
* Up to isotopy the crossing is invertible, natural in both bundles and compatible with the
  juxtaposition of bundles.
-/

namespace Published3.BundleCrossingSanity

open Diagram.Layered Piece SlicedTangle

universe u v

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)}

/-- Two bundles of one strand cross in one elementary crossing. -/
theorem bundleCrossing_one (a b : TangleEnd I) (over : Bool) :
    (bundleCrossing over [a] [b] : SlicedTangle bot top _ _).1 = [([], cross a b over, [])] :=
  rfl

/-- The crossing of the pair of strands `a`, `b` with the strand `c`. -/
theorem bundleCrossing_two_one (a b c : TangleEnd I) (over : Bool) :
    (bundleCrossing over [a, b] [c] : SlicedTangle bot top _ _).1 =
      [([a], cross b c over, []), ([], cross a c over, [b])] :=
  rfl

/-- The crossing of the strand `a` with the pair of strands `b`, `c`. -/
theorem bundleCrossing_one_two (a b c : TangleEnd I) (over : Bool) :
    (bundleCrossing over [a] [b, c] : SlicedTangle bot top _ _).1 =
      [([], cross a b over, [c]), ([b], cross a c over, [])] :=
  rfl

/-- Every strand of the first bundle crosses every strand of the second one once. -/
theorem length_bundleCrossing (over : Bool) (s t : List (TangleEnd I)) :
    (bundleCrossing over s t : SlicedTangle bot top _ _).1.length = s.length * t.length := by
  have h : ∀ (a : TangleEnd I) (p t : List (TangleEnd I)),
      (Layer.pass a over p t : List (SimpleTangle I K)).length = t.length := fun a p t => by
    induction t generalizing p with
    | nil => rfl
    | cons b t ih => simp [Layer.pass, ih]
  induction s with
  | nil => simp [bundleCrossing, crossingWord]
  | cons a s ih =>
    simp only [bundleCrossing] at ih ⊢
    simp [crossingWord, ih, h, Nat.succ_mul]

/-- When all strands run upwards and the first bundle is over, all crossings are positive; when it
is under, they are negative. -/
theorem writhe_bundleCrossing (over : Bool) (s t : List I) :
    (bundleCrossing over (s.map (·, true)) (t.map (·, true)) :
      SlicedTangle bot top _ _).writhe = (if over then 1 else -1) * (s.length * t.length) := by
  have h : ∀ (l : List (SimpleTangle I K)) (c : ℤ), (∀ x ∈ l, ElementaryTangle.sign x.2.1 = c) →
      (l.map fun x => ElementaryTangle.sign x.2.1).sum = c * l.length := fun l c h => by
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.map_cons, List.sum_cons, h x (by simp), ih fun y hy => h y (by simp [hy])]
      simp [Int.mul_add, add_comm]
  have hp : ∀ (i : I) (p : List (TangleEnd I)) (t : List I),
      ∀ x ∈ (Layer.pass (i, true) over p (t.map (·, true)) : List (SimpleTangle I K)),
        ElementaryTangle.sign x.2.1 = if over then 1 else -1 := fun i p t => by
    induction t generalizing p with
    | nil => simp [Layer.pass]
    | cons j t ih =>
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · simp [ElementaryTangle.sign, cross]
      · exact ih _ x hx
  have hX : ∀ x ∈ (crossingWord over (s.map (·, true)) (t.map (·, true)) :
      List (SimpleTangle I K)), ElementaryTangle.sign x.2.1 = if over then 1 else -1 := by
    induction s with
    | nil => simp [crossingWord]
    | cons i s ih =>
      intro x hx
      rcases List.mem_append.1 hx with hx | hx <;> obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      · exact ih y hy
      · exact hp i [] t y hy
  have hl := length_bundleCrossing (bot := bot) (top := top) over (s.map (·, true))
    (t.map (·, true))
  refine (h _ _ hX).trans ?_
  rw [show (crossingWord over (s.map (·, true)) (t.map (·, true)) :
    List (SimpleTangle I K)).length = _ from hl]
  simp

/-- The crossing followed by the crossing back, with the same bundle over, is isotopic to vertical
strands. -/
theorem isotopic_bundleCrossing_comp (over : Bool) (s t : List (TangleEnd I)) :
    ((bundleCrossing over s t).comp (bundleCrossing (!over) t s) :
      SlicedTangle bot top _ _).Isotopic (SlicedTangle.id (s ++ t)) :=
  (wordEquivalent_crossingWord_inverse over s t).2.2

/-- A diagram on the second bundle slides through the crossing. -/
theorem isotopic_bundleCrossing_right (over : Bool) (s : List (TangleEnd I))
    {t t' : List (TangleEnd I)} (T : SlicedTangle bot top t t') :
    ((T.whiskerLeft s).comp (bundleCrossing over s t')).Isotopic
      ((bundleCrossing over s t).comp (T.whiskerRight s)) :=
  (wordEquivalent_crossingWord_right over s T.2).2.2

/-- A diagram on the first bundle slides through the crossing. -/
theorem isotopic_bundleCrossing_left (over : Bool) {s s' : List (TangleEnd I)}
    (t : List (TangleEnd I)) (T : SlicedTangle bot top s s') :
    ((T.whiskerRight t).comp (bundleCrossing over s' t)).Isotopic
      ((bundleCrossing over s t).comp (T.whiskerLeft t)) :=
  (wordEquivalent_crossingWord_left over t T.2).2.2

/-- Two bundles side by side cross a third bundle one after the other, the second one first. -/
theorem bundleCrossing_append_left (over : Bool) (s s' t : List (TangleEnd I)) :
    (bundleCrossing over (s ++ s') t : SlicedTangle bot top _ _).1 =
      ((bundleCrossing over s' t : SlicedTangle bot top _ _).whiskerLeft s).1 ++
        ((bundleCrossing over s t : SlicedTangle bot top _ _).whiskerRight s').1 :=
  crossingWord_append over s s' t

/-- A bundle crosses two bundles side by side one after the other, the first one first. -/
theorem isotopic_bundleCrossing_append_right (over : Bool) (s t t' : List (TangleEnd I)) :
    ((bundleCrossing over s (t ++ t')).copy rfl (List.append_assoc t t' s) :
      SlicedTangle bot top _ _).Isotopic
        ((((bundleCrossing over s t).whiskerRight t').copy (List.append_assoc s t t')
          (List.append_assoc t s t')).comp ((bundleCrossing over s t').whiskerLeft t)) := by
  have h := wordEquivalent_crossingWord_append (bot := bot) (top := top) over s t t'
  rw [List.append_assoc t t' s] at h
  exact h.2.2

end Published3.BundleCrossingSanity

/-
Tests for plane tangle diagrams as virtual tangle diagrams, and for the integer tangles.
-/
import Canon.Lemmas.Links3.VirtualTangle.PlaneSum
import Canon.Published3.VirtualTangle.PlaneTangle

/-!
# Tests for plane tangle diagrams as virtual tangle diagrams

* Rational tangles are virtual tangle diagrams that can be drawn without virtual crossings; not
  every virtual tangle diagram can.
* The tangles `0` and `∞` have horizontal and vertical arcs.
* The integer tangle `a` has `|a|` crossings, all of the sign of `a`, and is a repeated sum.
-/

namespace Published3.VirtualTangleDiagram.PlaneTangleSanity

open BarNatan BarNatan.TangleDiagram

/-- The virtual crossing: two strands that pass each other, without a crossing. -/
def virtualCrossing : VirtualTangleDiagram 4 :=
  ⟨0, tableArcs 4 0 ![2, 3, 0, 1] (by decide) (by decide), Fin.elim0⟩

/-- A rational tangle is drawn without virtual crossings.  A virtual crossing cannot be. -/
theorem isDrawable_ofPlane : (ofPlane (Diagram.rationalTangle [2, -1])).arcs.IsDrawable ∧
    ¬ virtualCrossing.arcs.IsDrawable := by
  decide +kernel

/-- The arcs of the tangle `0` join the two bottom ends and the two top ends. -/
theorem zeroTangle_pair : zeroTangle.arcs.pair (Sum.inl 0) = Sum.inl 1 ∧
    zeroTangle.arcs.pair (Sum.inl 2) = Sum.inl 3 := by
  decide

/-- The arcs of the tangle `∞` join the two left ends and the two right ends. -/
theorem inftyTangle_pair : inftyTangle.arcs.pair (Sum.inl 0) = Sum.inl 3 ∧
    inftyTangle.arcs.pair (Sum.inl 1) = Sum.inl 2 := by
  decide

/-- The tangles `0` and `∞` are different, and neither has a crossing or a circle. -/
theorem not_isIso_zero_infty : ¬ IsIso zeroTangle inftyTangle ∧ zeroTangle.numCrossings = 0 ∧
    inftyTangle.numCrossings = 0 ∧ zeroTangle.arcs.loops = 0 ∧ inftyTangle.arcs.loops = 0 := by
  decide +kernel

/-- In the integer tangle `1` the strand that ends at the bottom left, at the dart `1` of the
crossing, ends at the top right and is over: its slope is positive. -/
theorem integerTangle_one : (integerTangle 1).arcs.pair (Sum.inl 0) = Sum.inr ⟨⟨0, by decide⟩, 1⟩ ∧
    (integerTangle 1).arcs.pair (Sum.inl 2) = Sum.inr ⟨⟨0, by decide⟩, 3⟩ ∧
    (integerTangle 1).oddOver ⟨0, by decide⟩ = true := by
  decide +kernel

/-- The integer tangles `1` and `-1` are the two different crossings. -/
theorem not_isIso_one : ¬ IsIso (integerTangle 1) (integerTangle (-1)) := by
  decide +kernel

/-- The integer tangle `0` is the zero tangle, and for every natural number `n` the integer tangle
`n + 1` is the sum of `n` and `1`. -/
theorem integerTangle_add_one : integerTangle 0 = zeroTangle ∧
    ∀ n : ℕ, integerTangle (n + 1 : ℕ) = (integerTangle n).sum (integerTangle 1) :=
  ⟨rfl, Links.integerTangle_succ⟩

/-- For every natural number `n` the integer tangle `-(n + 1)` is the sum of `-n` and `-1`. -/
theorem integerTangle_sub_one (n : ℕ) :
    integerTangle (-(n + 1 : ℕ)) = (integerTangle (-n)).sum (integerTangle (-1)) :=
  Links.integerTangle_neg_succ n

/-- The integer tangle `n` has `n` crossings. -/
theorem numCrossings_integerTangle (n : ℕ) : (integerTangle n).numCrossings = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Links.integerTangle_succ]
    exact congrArg (· + 1) ih

end Published3.VirtualTangleDiagram.PlaneTangleSanity

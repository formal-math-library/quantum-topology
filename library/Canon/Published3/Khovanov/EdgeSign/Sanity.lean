/-
Tests for the exponent of the sign of an edge of the cube.
-/
import Canon.Khovanov.SignAssignment
import Canon.Published3.Khovanov.EdgeSign
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring

/-!
# Tests for the exponent of the sign of an edge

* It is the sum of the coordinates before the one that changes, as in the source.
* The signs are those of the Khovanov differential of the library.
* Around every square of the cube the four exponents have an odd sum, so that commuting squares
  become anticommuting ones.
* Values on the cube of dimension three.
-/

namespace Published3.Khovanov.EdgeSignSanity

open Diagram KhovanovB

/-- The exponent is the sum of the coordinates before the one that changes. -/
theorem edgeSignExponent_eq_sum {n : ℕ} (ξ : Fin n → Bool) (j : Fin n) :
    edgeSignExponent ξ j = ∑ i ∈ Finset.Iio j, (ξ i).toNat := by
  have h : (Finset.univ.filter fun i => i < j ∧ ξ i = true) =
      (Finset.Iio j).filter fun i => ξ i = true := by
    ext i
    simp
  rw [edgeSignExponent, h, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => by cases ξ i <;> rfl

/-- The sign of an edge in the Khovanov differential of a diagram. -/
theorem edgeSign_eq {D : PD} (s : D.State) (c : D.Crossing) :
    edgeSign s c = (-1) ^ edgeSignExponent s c :=
  rfl

variable {X : Type*} [Fintype X] [LinearOrder X] (ξ : X → Bool) {i j : X}

/-- The coordinate that changes does not matter. -/
theorem edgeSignExponent_update_self (b : Bool) :
    edgeSignExponent (Function.update ξ j b) j = edgeSignExponent ξ j := by
  refine congrArg Finset.card (Finset.filter_congr fun k _ => and_congr_right fun hk => ?_)
  rw [Function.update_of_ne hk.ne]

/-- Raising a coordinate from `0` to `1` adds one to the exponents of the later coordinates and does
not change those of the earlier ones. -/
theorem edgeSignExponent_update (hi : ξ i = false) :
    edgeSignExponent (Function.update ξ i true) j =
      edgeSignExponent ξ j + if i < j then 1 else 0 := by
  by_cases hij : i < j
  · have h : (Finset.univ.filter fun k => k < j ∧ Function.update ξ i true k = true) =
        insert i (Finset.univ.filter fun k => k < j ∧ ξ k = true) := by
      ext k
      by_cases hk : k = i
      · simp [hk, hij]
      · simp [hk]
    rw [edgeSignExponent, h, Finset.card_insert_of_notMem (by simp [hi]), if_pos hij,
      edgeSignExponent]
  · rw [if_neg hij, add_zero]
    refine congrArg Finset.card (Finset.filter_congr fun k _ => and_congr_right fun hk => ?_)
    rw [Function.update_of_ne]
    rintro rfl
    exact hij hk

/-- **Every square has an odd number of signs.** For two different coordinates that are `0`, the
exponents of the four edges of the square in which they change have an odd sum. -/
theorem odd_edgeSignExponent_square (hij : i ≠ j) (hi : ξ i = false) (hj : ξ j = false) :
    Odd (edgeSignExponent ξ i + edgeSignExponent (Function.update ξ i true) j +
      edgeSignExponent ξ j + edgeSignExponent (Function.update ξ j true) i) := by
  rw [edgeSignExponent_update ξ hi, edgeSignExponent_update ξ hj]
  rcases lt_or_gt_of_ne hij with h | h
  · rw [if_pos h, if_neg h.not_gt]
    exact ⟨edgeSignExponent ξ i + edgeSignExponent ξ j, by ring⟩
  · rw [if_neg h.not_gt, if_pos h]
    exact ⟨edgeSignExponent ξ i + edgeSignExponent ξ j, by ring⟩

/-- Hence the signs form a sign assignment of the cube of smoothings of a diagram. -/
theorem isSignAssignment_edgeSignExponent (D : PD) :
    IsSignAssignment D fun s c => (-1) ^ edgeSignExponent s c := by
  refine ⟨fun s c => neg_one_pow_eq_or ℤ _, fun s c c' h hc hc' => ?_⟩
  have key := odd_edgeSignExponent_square s h hc hc'
  rw [add_assoc, Nat.odd_add] at key
  dsimp only
  rw [← pow_add, ← pow_add]
  rcases Nat.even_or_odd (edgeSignExponent s c' +
    edgeSignExponent (Function.update s c' true) c) with h1 | h1
  · rw [h1.neg_one_pow, (key.2 h1).neg_one_pow]
  · rw [h1.neg_one_pow, neg_neg,
      (Nat.not_odd_iff_even.1 fun h2 => Nat.not_even_iff_odd.2 h1 (key.1 h2)).neg_one_pow]

/-- Values on the cube of dimension three: the edges `⋆00`, `1⋆0`, `11⋆`, `01⋆` and `⋆11`. -/
theorem edgeSignExponent_three :
    edgeSignExponent ![false, false, false] (0 : Fin 3) = 0 ∧
      edgeSignExponent ![true, false, false] (1 : Fin 3) = 1 ∧
      edgeSignExponent ![true, true, false] (2 : Fin 3) = 2 ∧
      edgeSignExponent ![false, true, false] (2 : Fin 3) = 1 ∧
      edgeSignExponent ![false, true, true] (0 : Fin 3) = 0 := by
  decide

end Published3.Khovanov.EdgeSignSanity

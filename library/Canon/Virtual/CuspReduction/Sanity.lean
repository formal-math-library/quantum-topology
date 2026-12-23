/-
Tests for the reduction of cusps.
-/
import Canon.Virtual.CuspReduction
import Mathlib.Logic.Relation
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Tests: the arrow number of a loop

Whatever pairs are cancelled, in whatever order, a reduced loop has twice the arrow number of
cusps; this is half the absolute value of the alternating sum of the sides, the second description
of the arrow number in the source.  It does not depend on the starting point, the direction of
travel or the naming of the sides.
-/

namespace Virtual.CuspReductionSanity

/-- A side as a sign. -/
def sideSign (b : Bool) : ℤ := if b then 1 else -1

/-- The alternating sum of the sides. -/
def altSum : List Bool → ℤ
  | [] => 0
  | b :: l => sideSign b - altSum l

/-- Two cusps next to each other on the closed loop and on one side are deleted. -/
def Cancels (l l' : List Bool) : Prop := ∃ k b, l.rotate k = b :: b :: l'

theorem altSum_concat (l : List Bool) (b : Bool) :
    altSum (l ++ [b]) = altSum l + (-1) ^ l.length * sideSign b := by
  induction l with
  | nil => simp [altSum]
  | cons a l ih => simp [altSum, ih, pow_succ]; ring

theorem natAbs_altSum_rotate {l : List Bool} (h : Even l.length) (k : ℕ) :
    (altSum (l.rotate k)).natAbs = (altSum l).natAbs := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← List.rotate_rotate l k 1, ← ih]
    have hlen : Even (l.rotate k).length := by simpa using h
    cases hl : l.rotate k with
    | nil => simp
    | cons a r =>
      rw [hl, List.length_cons, Nat.even_add_one] at hlen
      rw [show (a :: r).rotate 1 = r ++ [a] by simp [List.rotate_cons_succ], altSum_concat,
        (Nat.not_even_iff_odd.1 hlen).neg_one_pow]
      simp only [altSum]
      omega

theorem Cancels.length_eq {l l' : List Bool} (h : Cancels l l') : l.length = l'.length + 2 := by
  obtain ⟨k, b, hk⟩ := h
  simpa using congrArg List.length hk

theorem Cancels.altSum_eq {l l' : List Bool} (h : Cancels l l') (he : Even l.length) :
    (altSum l).natAbs = (altSum l').natAbs := by
  obtain ⟨k, b, hk⟩ := h
  rw [← natAbs_altSum_rotate he k, hk]
  simp [altSum]

/-- In a linear word without two equal neighbours the sides alternate. -/
theorem altSum_alternating : ∀ l : List Bool,
    (∀ i, i + 1 < l.length → l[i]? ≠ l[i + 1]?) →
      altSum l = (l.head?.map sideSign).getD 0 * l.length
  | [], _ => rfl
  | [b], _ => by simp [altSum]
  | b :: c :: r, h => by
    have hbc : b ≠ c := fun e => h 0 (by simp) (by simp [e])
    have ih := altSum_alternating (c :: r) fun i hi => by
      have := h (i + 1) (by simpa using hi)
      simpa using this
    simp only [List.head?_cons, Option.map_some, Option.getD_some] at ih ⊢
    rw [altSum, ih]
    have hc : sideSign c = -sideSign b := by revert hbc; cases b <;> cases c <;> simp [sideSign]
    rw [hc]; simp; ring

/-- A word in which nothing cancels has as alternating sum plus or minus its length. -/
theorem natAbs_altSum_of_reduced {l : List Bool} (h : ∀ l', ¬ Cancels l l') :
    (altSum l).natAbs = l.length := by
  rw [altSum_alternating l fun i hi e => ?_]
  · cases l with
    | nil => rfl
    | cons b r => cases b <;> simp [sideSign] <;> omega
  · refine h ((l.rotate i).drop 2) ⟨i, (l[i]?).getD true, ?_⟩
    have hlen : (l.rotate i).length = l.length := by simp
    have e0 : (l.rotate i)[0]? = l[i]? := by
      rw [List.getElem?_rotate (by omega)]; simp [Nat.mod_eq_of_lt (show i < l.length by omega)]
    have e1 : (l.rotate i)[1]? = l[i + 1]? := by
      rw [List.getElem?_rotate (by omega), Nat.add_comm 1 i, Nat.mod_eq_of_lt hi]
    match hr : l.rotate i with
    | [] => simp [hr] at hlen; omega
    | [a] => simp [hr] at hlen; omega
    | a :: a' :: r =>
      rw [hr] at e0 e1
      simp at e0 e1
      rw [← e0]
      rw [← e0, ← e1] at e
      simp at e
      simp [e]

/-- One step of the chosen cancellation is a cancellation, or nothing cancels. -/
theorem cancelCusps_spec (l : List Bool) :
    Cancels l (cancelCusps l) ∨ (cancelCusps l = l ∧ ∀ l', ¬ Cancels l l') := by
  unfold cancelCusps
  cases hf : (List.range l.length).find? fun k => (l.rotate k)[0]? == (l.rotate k)[1]? with
  | some k =>
    left
    have hk := List.find?_some hf
    have hkl : k < l.length := List.mem_range.1 (List.mem_of_find?_eq_some hf)
    have hlen : (l.rotate k).length = l.length := by simp
    match hr : l.rotate k with
    | [] => simp [hr] at hlen; omega
    | [a] => simp [hr] at hk
    | a :: a' :: r =>
      simp [hr] at hk
      subst hk
      exact ⟨k, a, by simp [hr]⟩
  | none =>
    right
    refine ⟨rfl, ?_⟩
    rintro l' ⟨k, b, hk⟩
    have hpos : 0 < l.length := by
      have := congrArg List.length hk
      simp at this; omega
    have := List.find?_eq_none.1 hf (k % l.length) (List.mem_range.2 (Nat.mod_lt _ hpos))
    rw [List.rotate_mod, hk] at this
    simp at this

theorem iterate_spec : ∀ (m : ℕ) (l : List Bool), l.length ≤ m → Even l.length →
    (∀ l', ¬ Cancels (cancelCusps^[m] l) l') ∧
      (altSum (cancelCusps^[m] l)).natAbs = (altSum l).natAbs
  | 0, l, hl, _ => by
    refine ⟨fun l' h => ?_, rfl⟩
    have := h.length_eq
    simp at this; omega
  | m + 1, l, hl, he => by
    rw [Function.iterate_succ_apply]
    rcases cancelCusps_spec l with h | ⟨h, hn⟩
    · have hlen := h.length_eq
      obtain ⟨h1, h2⟩ := iterate_spec m (cancelCusps l) (by omega)
        (by rw [hlen, Nat.even_add] at he; exact he.2 even_two)
      exact ⟨h1, h2.trans (h.altSum_eq he).symm⟩
    · rw [h, Function.iterate_fixed h]
      exact ⟨hn, rfl⟩

/-- The arrow number is half the absolute alternating sum of the sides. -/
theorem arrowNumber_eq_altSum {l : List Bool} (he : Even l.length) :
    2 * arrowNumber l = (altSum l).natAbs := by
  obtain ⟨h1, h2⟩ := iterate_spec l.length l le_rfl he
  have h3 := natAbs_altSum_of_reduced h1
  have h4 : Even (altSum l).natAbs := by
    have key : ∀ l : List Bool, (2 : ℤ) ∣ altSum l - l.length := by
      intro l
      induction l with
      | nil => simp [altSum]
      | cons b r ih => cases b <;> simp [altSum, sideSign] <;> omega
    have := key l
    rw [Nat.even_iff] at he ⊢
    omega
  rw [arrowNumber, reduceCusps, ← h3, h2]
  rw [Nat.even_iff] at h4
  omega

/-- Every way of cancelling until nothing is left to cancel leaves twice the arrow number. -/
theorem length_eq_of_cancels {l l' : List Bool} (he : Even l.length)
    (h : Relation.ReflTransGen Cancels l l') (hr : ∀ l'', ¬ Cancels l' l'') :
    l'.length = 2 * arrowNumber l := by
  rw [arrowNumber_eq_altSum he, ← natAbs_altSum_of_reduced hr]
  have key : ∀ l', Relation.ReflTransGen Cancels l l' →
      Even l'.length ∧ (altSum l').natAbs = (altSum l).natAbs := by
    intro m hm
    induction hm with
    | refl => exact ⟨he, rfl⟩
    | tail _ hs ih =>
      refine ⟨?_, (hs.altSum_eq ih.1).symm.trans ih.2⟩
      have := hs.length_eq
      rw [this, Nat.even_add] at ih
      exact ih.1.2 even_two
  exact (key l' h).2

/-- The starting point on the loop does not matter. -/
theorem arrowNumber_rotate {l : List Bool} (he : Even l.length) (k : ℕ) :
    arrowNumber (l.rotate k) = arrowNumber l := by
  have h1 := arrowNumber_eq_altSum he
  have h2 := arrowNumber_eq_altSum (l := l.rotate k) (by simpa using he)
  rw [natAbs_altSum_rotate he] at h2
  omega

theorem altSum_map_not (l : List Bool) : altSum (l.map not) = -altSum l := by
  induction l with
  | nil => rfl
  | cons b r ih => cases b <;> simp [altSum, sideSign, ih] <;> omega

theorem altSum_reverse (l : List Bool) : altSum l.reverse = (-1) ^ (l.length + 1) * altSum l := by
  induction l with
  | nil => simp [altSum]
  | cons b r ih =>
    rw [List.reverse_cons, altSum_concat, ih]
    simp [altSum, pow_succ]; ring

/-- The direction of travel, which reverses the word and exchanges left with right, does not
matter. -/
theorem arrowNumber_reverse_not {l : List Bool} (he : Even l.length) :
    arrowNumber ((l.map not).reverse) = arrowNumber l := by
  have h1 := arrowNumber_eq_altSum he
  have h2 := arrowNumber_eq_altSum (l := (l.map not).reverse) (by simpa using he)
  rw [altSum_reverse, altSum_map_not, List.length_map, (he.add_one).neg_one_pow] at h2
  simp at h2
  omega

/-- `2 n` cusps on alternate sides do not reduce: the arrow number is `n`. -/
theorem arrowNumber_alternating :
    (List.range 5).all (fun n =>
      arrowNumber ((List.replicate n [true, false]).flatten) == n) = true := by
  decide

/-- Two cusps on one side cancel, also across the starting point; sides that alternate after a
cancellation cancel again. -/
theorem arrowNumber_examples :
    arrowNumber [true, true] = 0 ∧ arrowNumber [false, false] = 0 ∧
      arrowNumber [true, false, false, true] = 0 ∧ arrowNumber [true, false] = 1 ∧
      arrowNumber [true, true, false, true] = 1 ∧
      arrowNumber [true, false, true, true, false, true] = 0 ∧
      arrowNumber [false, true, false, false, false, true, false, true] = 3 ∧
      arrowNumber [] = 0 := by
  decide

/-- The half of the number of cusps is not the arrow number: here the cusps cancel. -/
theorem arrowNumber_ne_half : arrowNumber [true, true, false, false] ≠ 2 := by decide

end Virtual.CuspReductionSanity

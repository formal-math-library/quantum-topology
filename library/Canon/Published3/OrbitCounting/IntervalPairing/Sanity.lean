/-
Tests for pairings of intervals.
-/
import Canon.Published3.OrbitCounting.IntervalPairing
import Mathlib.Data.Set.Function

namespace Published3.OrbitCounting.IntervalPairingSanity

open IntervalPairing

/-! ### Values -/

/-- The intervals of a pairing. -/
theorem intervals :
    (between 4 1 3 false).domain = {1, 2, 3} ∧ (between 4 1 3 false).range = {4, 5, 6} := by
  decide

/-- A translation. -/
theorem map_translation :
    ∀ x ∈ (between 4 1 3 false).domain, (between 4 1 3 false).map x = x + 3 := by
  decide

/-- A pairing that reverses the order. -/
theorem map_reversing :
    ∀ x ∈ (between 1 4 3 true).domain, (between 1 4 3 true).map x = 7 - x := by
  decide

/-- The pairing `{2, 3} → {6, 5}` slides along the pairing `{1, 2, 3} → {4, 5, 6}`. -/
theorem transmit_translation :
    (between 1 4 3 false).transmit (between 2 5 2 true) = between 2 2 2 true := by
  decide

/-- The pairing `{1, 2} → {5, 6}` slides along the pairing `{1, 2, 3} → {6, 5, 4}`. -/
theorem transmit_reversing :
    (between 1 4 3 true).transmit (between 1 5 2 false) = between 1 1 2 true := by
  decide

/-- The truncation of a translation. -/
theorem truncate_translation : (between 1 4 3 false).truncate 5 = between 1 4 2 false := by
  decide

/-- The truncation of a pairing that reverses the order. -/
theorem truncate_reversing : (between 1 4 3 true).truncate 5 = between 2 4 2 true := by
  decide

/-- A truncation that removes the pairing. -/
theorem truncate_empty : ((between 1 4 3 true).truncate 2).width = 0 := by
  decide

/-- The trimming of `x ↦ 8 - x` from `{1, …, 5}` to `{3, …, 7}`. -/
theorem trim_even : (between 1 3 5 true).trim = between 1 5 3 true := by
  decide

/-- The trimming of `x ↦ 7 - x` from `{1, …, 4}` to `{3, …, 6}`. -/
theorem trim_odd : (between 1 3 4 true).trim = between 1 4 3 true := by
  decide

/-- The translation by two of `{1, …, 6}` into `{1, …, 8}` is periodic. -/
theorem isPeriodic_example : (between 1 3 6 false).IsPeriodic := by
  decide

/-- The translation of `{1, 2}` to `{3, 4}` is not periodic. -/
theorem not_isPeriodic_disjoint : ¬(between 1 3 2 false).IsPeriodic := by
  decide

/-- The reversal of `{1, 2, 3}` is not periodic. -/
theorem not_isPeriodic_reversing : ¬(between 1 1 3 true).IsPeriodic := by
  decide

/-- The merger of the translations by four on `{1, …, 12}` and by six on `{2, …, 14}` is the
translation by two on `{1, …, 14}`. -/
theorem merge_example :
    (between 1 5 8 false).merge (between 2 8 7 false) = between 1 3 12 false := by
  decide

/-! ### The partial bijections -/

/-- Two numbers are partners under a pairing if it carries one of them to the other. -/
def Partner (g : IntervalPairing) (x y : ℤ) : Prop :=
  x ∈ g.domain ∧ g.map x = y ∨ y ∈ g.domain ∧ g.map y = x

theorem partner_symm {g : IntervalPairing} {x y : ℤ} (h : Partner g x y) : Partner g y x :=
  Or.symm h

theorem map_mem_range {g : IntervalPairing} {x : ℤ} (hx : x ∈ g.domain) : g.map x ∈ g.range := by
  simp only [domain, range, map, Finset.mem_Ico] at hx ⊢
  split_ifs <;> omega

theorem exists_map_eq {g : IntervalPairing} {y : ℤ} (hy : y ∈ g.range) :
    ∃ x ∈ g.domain, g.map x = y := by
  rcases g with ⟨a, c, w, r, h⟩
  simp only [domain, range, map, Finset.mem_Ico] at hy ⊢
  cases r
  · exact ⟨y - (c - a), by omega, by simp⟩
  · exact ⟨a + c + w - 1 - y, by omega, by simp⟩

theorem exists_le_range {g : IntervalPairing} {x : ℤ} (hx : x ∈ g.domain) :
    ∃ y ∈ g.range, x ≤ y := by
  have := g.low_le_high
  simp only [domain, range, Finset.mem_Ico] at hx ⊢
  exact ⟨x + (g.high - g.low), by omega, by omega⟩

/-- The partners under the pairing of two given intervals. -/
theorem partner_between (a c : ℤ) (w : ℕ) (r : Bool) (x y : ℤ) :
    Partner (between a c w r) x y ↔
      (a ≤ x ∧ x < a + w ∧ y = if r then a + c + w - 1 - x else x + (c - a)) ∨
        a ≤ y ∧ y < a + w ∧ x = if r then a + c + w - 1 - y else y + (c - a) := by
  simp only [Partner, between, domain, map, Finset.mem_Ico]
  cases r <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega

/-- After a transmission, `x` and `z` are partners if `h` carries one of them to the number to which
`g` carries the other one. -/
theorem partner_transmit {g h : IntervalPairing} (hr : h.range ⊆ g.range) {x z : ℤ} :
    Partner (g.transmit h) x z ↔
      (x ∈ h.domain ∧ z ∈ g.domain ∧ h.map x = g.map z) ∨
        z ∈ h.domain ∧ x ∈ g.domain ∧ h.map z = g.map x := by
  have hx (x : ℤ) (hx : x ∈ h.domain) : h.map x ∈ g.range := hr (map_mem_range hx)
  have hx' := hx x
  have hz' := hx z
  rw [transmit, partner_between]
  rcases g with ⟨a, c, w, r, hg⟩
  rcases h with ⟨a', c', w', r', hh⟩
  simp only [domain, range, map, Finset.mem_Ico] at *
  cases r <;> cases r' <;> simp at * <;> omega

/-- The truncation at `n` leaves those partners of which the end in the range is at most `n`. -/
theorem partner_truncate {g : IntervalPairing} {n x y : ℤ} :
    Partner (g.truncate n) x y ↔
      (x ∈ g.domain ∧ g.map x = y ∧ y ≤ n) ∨ y ∈ g.domain ∧ g.map y = x ∧ x ≤ n := by
  rw [truncate, partner_between]
  rcases g with ⟨a, c, w, r, hg⟩
  simp only [domain, map, Finset.mem_Ico] at *
  cases r <;> simp at * <;> omega

/-- The trimming of a pairing that overlaps itself keeps all partners, fixed numbers aside. -/
theorem partner_trim {g : IntervalPairing} (hr : g.reversing = true)
    (ho : ¬Disjoint g.domain g.range) {x y : ℤ} :
    Partner g.trim x y ↔ Partner g x y ∧ x ≠ y := by
  rw [Finset.not_disjoint_iff] at ho
  obtain ⟨z, hz, hz'⟩ := ho
  rw [trim, partner_between]
  rcases g with ⟨a, c, w, r, hg⟩
  simp only [Partner, domain, range, map, Finset.mem_Ico] at *
  subst hr
  simp at *
  omega

/-- A pairing is a bijection of its domain onto its range. -/
theorem bijOn_map (g : IntervalPairing) : Set.BijOn g.map g.domain g.range := by
  refine ⟨fun x hx => map_mem_range hx, fun x _ y _ hxy => ?_, fun y hy => exists_map_eq hy⟩
  simp only [map] at hxy
  split_ifs at hxy <;> omega

end Published3.OrbitCounting.IntervalPairingSanity

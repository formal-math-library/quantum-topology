import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Zeros at which a function changes sign

A function whose derivative vanishes at none of its zeros changes sign at each of them: the signs
of the derivative alternate, and their sum is read off at the ends of the interval.

## Main results

* `CodeValue.not_deriv_pos_iff_of_consecutive`: neighbouring zeros have derivatives of opposite
  signs;
* `CodeValue.two_mul_sum_signOf_deriv`: the sum of the signs.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon.CodeValue

/-- The sign of a number other than zero, as an integer. -/
def signOf (x : ℝ) : ℤ := if 0 < x then 1 else -1

variable {g : ℝ → ℝ} {a b : ℝ}

/-- A function is positive to the right of a zero with positive derivative. -/
theorem eventually_pos_of_deriv_pos (h0 : g a = 0) (h : 0 < deriv g a) :
    (∀ᶠ t in 𝓝[>] a, 0 < g t) ∧ ∀ᶠ t in 𝓝[<] a, g t < 0 := by
  have hs := (hasDerivAt_iff_tendsto_slope.1
    (differentiableAt_of_deriv_ne_zero h.ne').hasDerivAt).eventually (lt_mem_nhds h)
  constructor
  · filter_upwards [hs.filter_mono (nhdsWithin_mono a fun t (ht : a < t) => ht.ne'),
      self_mem_nhdsWithin] with t ht (hat : a < t)
    rw [slope_def_field, h0, sub_zero] at ht
    exact (div_pos_iff_of_pos_right (sub_pos.2 hat)).1 ht
  · filter_upwards [hs.filter_mono (nhdsWithin_mono a fun t (ht : t < a) => ht.ne),
      self_mem_nhdsWithin] with t ht (hat : t < a)
    rw [slope_def_field, h0, sub_zero] at ht
    exact not_le.1 fun h' => not_lt.2 (div_nonpos_of_nonneg_of_nonpos h' (by linarith)) ht

/-- Without zeros in between, two values have one sign. -/
theorem pos_iff_of_ne_zero (hab : a ≤ b) (hc : ContinuousOn g (Icc a b))
    (hne : ∀ t ∈ Icc a b, g t ≠ 0) : 0 < g a ↔ 0 < g b := by
  constructor
  · intro ha
    by_contra hb
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' hab hc ⟨not_lt.1 hb, ha.le⟩
    exact hne t ht ht0
  · intro hb
    by_contra ha
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hab hc ⟨not_lt.1 ha, hb.le⟩
    exact hne t ht ht0

/-- To the right of a zero the function has the sign of the derivative, to the left the opposite
one. -/
theorem exists_sides (hab : a < b) (h0 : g a = 0) (h : deriv g a ≠ 0) :
    ∃ t ∈ Ioo a b, g t ≠ 0 ∧ (0 < g t ↔ 0 < deriv g a) := by
  rcases h.lt_or_gt with hn | hp
  · have h' := eventually_pos_of_deriv_pos (g := -g) (a := a) (by simp [h0]) (by simpa using hn)
    obtain ⟨t, ht, htI⟩ := (h'.1.and (Ioo_mem_nhdsGT hab)).exists
    have ht' : g t < 0 := neg_pos.1 ht
    exact ⟨t, htI, ht'.ne, iff_of_false ht'.not_gt hn.not_gt⟩
  · obtain ⟨t, ht, htI⟩ := ((eventually_pos_of_deriv_pos h0 hp).1.and (Ioo_mem_nhdsGT hab)).exists
    exact ⟨t, htI, ht.ne', iff_of_true ht hp⟩

/-- To the left of a zero the function has the sign opposite to the derivative. -/
theorem exists_sides_left (hab : a < b) (h0 : g b = 0) (h : deriv g b ≠ 0) :
    ∃ t ∈ Ioo a b, g t ≠ 0 ∧ (0 < g t ↔ ¬0 < deriv g b) := by
  rcases h.lt_or_gt with hn | hp
  · have h' := eventually_pos_of_deriv_pos (g := -g) (a := b) (by simp [h0]) (by simpa using hn)
    obtain ⟨t, ht, htI⟩ := (h'.2.and (Ioo_mem_nhdsLT hab)).exists
    have ht' : 0 < g t := neg_lt_zero.1 ht
    exact ⟨t, htI, ht'.ne', iff_of_true ht' hn.not_gt⟩
  · obtain ⟨t, ht, htI⟩ := ((eventually_pos_of_deriv_pos h0 hp).2.and (Ioo_mem_nhdsLT hab)).exists
    exact ⟨t, htI, ht.ne, iff_of_false ht.not_gt (not_not.2 hp)⟩

/-- Neighbouring zeros have derivatives of opposite signs. -/
theorem not_deriv_pos_iff_of_consecutive (hab : a < b) (hc : ContinuousOn g (Icc a b))
    (ha : g a = 0) (hb : g b = 0) (ha' : deriv g a ≠ 0) (hb' : deriv g b ≠ 0)
    (hne : ∀ t ∈ Ioo a b, g t ≠ 0) : ¬(0 < deriv g a ↔ 0 < deriv g b) := by
  obtain ⟨u, hu, -, hus⟩ := exists_sides hab ha ha'
  obtain ⟨v, hv, -, hvs⟩ := exists_sides_left hu.2 hb hb'
  have h := pos_iff_of_ne_zero hv.1.le (hc.mono (Icc_subset_Icc hu.1.le hv.2.le)) fun t ht =>
    hne t ⟨hu.1.trans_le ht.1, ht.2.trans_lt hv.2⟩
  rw [hus, hvs] at h
  tauto

/-- The signs of the derivative at all zeros add up to half the difference of the signs at the
ends. -/
theorem two_mul_sum_signOf_deriv (S : Finset ℝ) :
    ∀ {l r : ℝ}, l ≤ r → ContinuousOn g (Icc l r) → (∀ t, t ∈ S ↔ t ∈ Icc l r ∧ g t = 0) →
      g l ≠ 0 → g r ≠ 0 → (∀ t ∈ S, deriv g t ≠ 0) →
      2 * ∑ t ∈ S, signOf (deriv g t) = signOf (g r) - signOf (g l) := by
  induction hn : S.card generalizing S with
  | zero =>
    intro l r hlr hc hS hl hr _
    obtain rfl := Finset.card_eq_zero.1 hn
    have h := pos_iff_of_ne_zero hlr hc fun t ht ht0 => Finset.notMem_empty t ((hS t).2 ⟨ht, ht0⟩)
    simp only [signOf, h]
    simp
  | succ n ih =>
    intro l r hlr hc hS hl hr hd
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    set z := S.min' hne
    obtain ⟨⟨hzl, hzr⟩, hz0⟩ := (hS z).1 (S.min'_mem hne)
    have hzl' : l < z := hzl.lt_of_ne fun h => hl (by rw [h]; exact hz0)
    have hzr' : z < r := hzr.lt_of_ne fun h => hr (by rw [← h]; exact hz0)
    have hne' : (insert r (S.erase z)).Nonempty := Finset.insert_nonempty _ _
    set w := (insert r (S.erase z)).min' hne'
    have hzw : z < w := by
      refine (Finset.lt_min'_iff _ hne').2 fun x hx => ?_
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hzr'
      · exact S.min'_lt_of_mem_erase_min' hne hx
    have hwr : w ≤ r := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    obtain ⟨u, hu, hune, hus⟩ := exists_sides hzw hz0 (hd z (S.min'_mem hne))
    obtain ⟨v, hv, hvne, hvs⟩ := exists_sides_left hzl' hz0 (hd z (S.min'_mem hne))
    have hlv : 0 < g l ↔ 0 < g v := pos_iff_of_ne_zero hv.1.le
      (hc.mono (Icc_subset_Icc le_rfl (hv.2.le.trans hzr))) fun t ht ht0 => by
        have := S.min'_le t ((hS t).2 ⟨⟨ht.1, by linarith [ht.2, hv.2]⟩, ht0⟩)
        linarith [ht.2, hv.2]
    have hmem : ∀ t, t ∈ S.erase z ↔ t ∈ Icc u r ∧ g t = 0 := fun t => by
      rw [Finset.mem_erase, hS]
      constructor
      · rintro ⟨htz, ⟨htl, htr⟩, ht0⟩
        have := Finset.min'_le (insert r (S.erase z)) t
          (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨htz, (hS t).2 ⟨⟨htl, htr⟩, ht0⟩⟩))
        exact ⟨⟨hu.2.le.trans this, htr⟩, ht0⟩
      · rintro ⟨⟨htu, htr⟩, ht0⟩
        exact ⟨(hu.1.trans_le htu).ne', ⟨by linarith [hu.1], htr⟩, ht0⟩
    have := ih (S.erase z) (by rw [Finset.card_erase_of_mem (S.min'_mem hne), hn]; rfl)
      (hu.2.le.trans hwr) (hc.mono (Icc_subset_Icc (by linarith [hu.1]) le_rfl)) hmem hune hr
      fun t ht => hd t (Finset.mem_of_mem_erase ht)
    rw [← Finset.add_sum_erase S _ (S.min'_mem hne), mul_add, this, signOf, signOf, signOf, signOf]
    have hl' : 0 < g l ↔ ¬0 < deriv g z := hlv.trans hvs
    split_ifs at * <;> first | omega | tauto

end Canon.CodeValue

end

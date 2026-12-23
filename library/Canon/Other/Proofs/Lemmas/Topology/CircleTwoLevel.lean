import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LocalExtr

/-!
# Functions on a circle that cross few levels

A function on a circle that takes a level at two points, neither of them extremal, is at least the
level on an arc between them. If the half-integers are taken only at two points, none extremal, the
values lie in one interval of length two about one of them.

## Main results

* `Canon.exists_arc_of_two_level`
* `Canon.exists_int_forall_mem_Ioo`
-/

noncomputable section

open Set Function Topology Filter
open scoped Real

namespace Canon

variable {C : Type*} [TopologicalSpace C] {f : C → ℝ}

/-- The universal cover of the circle, moved to a homeomorphic space. -/
private theorem exists_param (hC : Nonempty (C ≃ₜ Circle)) (p : C) : ∃ c : ℝ → C, Continuous c ∧
    (∀ x, ∃ t ∈ Ico (0 : ℝ) (2 * π), c t = x) ∧ InjOn c (Ico 0 (2 * π)) ∧ c 0 = p ∧
    c (2 * π) = p := by
  obtain ⟨e⟩ := hC
  refine ⟨fun t => e.symm (e p * Circle.exp t), by fun_prop, fun x => ?_, fun s hs t ht h => ?_,
    by simp, by simp⟩
  · have hx : Circle.exp (Complex.arg (((e p)⁻¹ * e x : Circle) : ℂ)) = (e p)⁻¹ * e x :=
      Circle.exp_arg _
    refine ⟨toIcoMod Real.two_pi_pos 0 (Complex.arg (((e p)⁻¹ * e x : Circle) : ℂ)),
      by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 _, ?_⟩
    show e.symm _ = x
    rw [toIcoMod, Circle.exp_sub, hx, Circle.exp_eq_one.2 ⟨_, zsmul_eq_mul _ _⟩, div_one,
      mul_inv_cancel_left, e.symm_apply_apply]
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (mul_left_cancel (e.symm.injective h))
    have h1 : ((m : ℝ)) < 1 ∧ (-1 : ℝ) < m := by
      constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2, Real.two_pi_pos]
    have h2 : m < 1 ∧ -1 < m := ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
    obtain rfl : m = 0 := by omega
    simpa using hm

/-- A function on a circle that takes a value at exactly two points, neither of them extremal, is
at least that value exactly on an arc between the two points. -/
theorem exists_arc_of_two_level (hC : Nonempty (C ≃ₜ Circle)) (hf : Continuous f) {p q : C}
    (hpq : p ≠ q) {v : ℝ} (hlev : ∀ x, f x = v ↔ x = p ∨ x = q) (hmin : ¬ IsLocalMin f p)
    (hmax : ¬ IsLocalMax f p) :
    ∃ γ : ℝ → C, Continuous γ ∧ InjOn γ (Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q ∧
      γ '' Icc 0 1 = {x | v ≤ f x} := by
  obtain ⟨c, hc, hsurj, hinj, hc0, hc1⟩ := exists_param hC p
  obtain ⟨b, hb, hbq⟩ := hsurj q
  have hb0 : 0 < b := hb.1.lt_of_ne fun h => hpq (hc0.symm.trans (h ▸ hbq))
  have hne : ∀ t ∈ Ico (0 : ℝ) (2 * π), t ≠ 0 → t ≠ b → f (c t) ≠ v := fun t ht h0 h1 h => by
    rcases (hlev _).1 h with h | h
    · exact h0 (hinj ht ⟨le_rfl, Real.two_pi_pos⟩ (h.trans hc0.symm))
    · exact h1 (hinj ht hb (h.trans hbq.symm))
  -- on either arc the difference has one sign
  have hsign : ∀ l r : ℝ, l < r → (∀ t ∈ Ioo l r, f (c t) ≠ v) →
      (∀ t ∈ Ioo l r, v < f (c t)) ∨ ∀ t ∈ Ioo l r, f (c t) < v := fun l r _ h => by
    by_contra! hc'
    obtain ⟨⟨s, hs, hs'⟩, t, ht, ht'⟩ := hc'
    obtain ⟨u, hu, huv⟩ := isPreconnected_Ioo.intermediate_value (a := s) (b := t) hs ht
      (hf.comp hc).continuousOn ⟨hs', ht'⟩
    exact h u hu huv
  have h1 := hsign 0 b hb0 fun t ht => hne t ⟨ht.1.le, ht.2.trans hb.2⟩ ht.1.ne' ht.2.ne
  have h2 := hsign b (2 * π) hb.2 fun t ht => hne t ⟨hb.1.trans ht.1.le, ht.2⟩
    (hb0.trans ht.1).ne' ht.1.ne'
  have hfp : f p = v := (hlev p).2 (.inl rfl)
  have hfq : f q = v := (hlev q).2 (.inr rfl)
  have hall : ∀ x, x = p ∨ x = q ∨ (∃ t ∈ Ioo 0 b, c t = x) ∨ ∃ t ∈ Ioo b (2 * π), c t = x :=
    fun x => by
      obtain ⟨t, ht, rfl⟩ := hsurj x
      rcases ht.1.eq_or_lt with h | h
      · exact .inl (by rw [← h, hc0])
      rcases lt_trichotomy t b with h' | rfl | h'
      exacts [.inr (.inr (.inl ⟨t, ⟨h, h'⟩, rfl⟩)), .inr (.inl hbq),
        .inr (.inr (.inr ⟨t, ⟨h', ht.2⟩, rfl⟩))]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · refine absurd (Eventually.of_forall fun x => ?_) hmin
    rcases hall x with rfl | rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    exacts [le_rfl, hfp.le.trans hfq.ge, hfp.le.trans (h1 t ht).le, hfp.le.trans (h2 t ht).le]
  · refine ⟨fun s => c (s * b), hc.comp (by fun_prop), fun s hs t ht h => ?_, by simp [hc0],
      by simp [hbq], ?_⟩
    · refine mul_right_cancel₀ hb0.ne' (hinj ⟨?_, ?_⟩ ⟨?_, ?_⟩ h) <;>
        nlinarith [hs.1, hs.2, ht.1, ht.2, hb.2, hb0]
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      rcases hs.1.eq_or_lt with h | h
      · simp [← h, hc0, hfp]
      rcases hs.2.eq_or_lt with h' | h'
      · simp [h', hbq, hfq]
      exact (h1 _ ⟨mul_pos h hb0, by nlinarith⟩).le
    · intro hx
      rcases hall x with rfl | rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · exact ⟨0, by simp, by simp [hc0]⟩
      · exact ⟨1, by simp, by simp [hbq]⟩
      · exact ⟨t / b, ⟨div_nonneg ht.1.le hb0.le, (div_le_one hb0).2 ht.2.le⟩,
          congrArg c (div_mul_cancel₀ t hb0.ne')⟩
      · exact absurd hx (h2 t ht).not_ge
  · -- the other arc, run backwards from the first point
    have hlen : 0 < 2 * π - b := by linarith [hb.2]
    refine ⟨fun s => c (2 * π - s * (2 * π - b)), hc.comp (by fun_prop), fun s hs t ht h => ?_,
      by simp [hc1], by simp [hbq], ?_⟩
    · dsimp only at h
      rcases hs.1.eq_or_lt with hs0 | hs0 <;> rcases ht.1.eq_or_lt with ht0 | ht0
      · exact hs0.symm.trans ht0
      · rw [← hs0, zero_mul, sub_zero, hc1, ← hc0] at h
        have := hinj ⟨le_rfl, Real.two_pi_pos⟩ ⟨by nlinarith [ht.2], by nlinarith⟩ h
        nlinarith [ht.2]
      · rw [← ht0, zero_mul, sub_zero, hc1, ← hc0] at h
        have := hinj ⟨by nlinarith [hs.2], by nlinarith⟩ ⟨le_rfl, Real.two_pi_pos⟩ h
        nlinarith [hs.2]
      · have := hinj ⟨by nlinarith [hs.2], by nlinarith⟩ ⟨by nlinarith [ht.2], by nlinarith⟩ h
        exact mul_right_cancel₀ hlen.ne' (by linarith)
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      rcases hs.1.eq_or_lt with h | h
      · simp [← h, hc1, hfp]
      rcases hs.2.eq_or_lt with h' | h'
      · simp [h', hbq, hfq]
      exact (h2 _ ⟨by nlinarith, by nlinarith⟩).le
    · intro hx
      rcases hall x with rfl | rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · exact ⟨0, by simp, by simp [hc1]⟩
      · exact ⟨1, by simp, by simp [hbq]⟩
      · exact absurd hx (h1 t ht).not_ge
      · exact ⟨(2 * π - t) / (2 * π - b), ⟨div_nonneg (by linarith [ht.2]) hlen.le,
          (div_le_one hlen).2 (by linarith [ht.1])⟩,
          congrArg c (by rw [div_mul_cancel₀ _ hlen.ne']; ring)⟩
  · refine absurd (Eventually.of_forall fun x => ?_) hmax
    rcases hall x with rfl | rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    exacts [le_rfl, hfq.le.trans hfp.ge, (h1 t ht).le.trans hfp.ge, (h2 t ht).le.trans hfp.ge]

/-- If a function on a circle takes half-integers only at two points and none as an extremal
value, its values lie in an interval about one half-integer, below it if that is not taken. -/
theorem exists_int_forall_mem_Ioo (hC : Nonempty (C ≃ₜ Circle)) (hf : Continuous f) {p q : C}
    (hhalf : ∀ x (j : ℤ), f x = j + 1 / 2 →
      (x = p ∨ x = q) ∧ ¬ IsLocalMin f x ∧ ¬ IsLocalMax f x) :
    ∃ m : ℤ, (∀ x, f x ∈ Ioo ((m : ℝ) - 1 / 2) (m + 3 / 2)) ∧
      ((∀ x, f x ≠ m + 1 / 2) → ∀ x, f x < m + 1 / 2) := by
  obtain ⟨c₀, hc₀, hsurj₀, -, -, -⟩ := exists_param hC p
  have : PreconnectedSpace C := by
    rw [preconnectedSpace_iff_univ]
    have h : c₀ '' univ = univ := eq_univ_of_forall fun x =>
      let ⟨t, _, ht⟩ := hsurj₀ x
      ⟨t, mem_univ _, ht⟩
    exact h ▸ isPreconnected_univ.image _ hc₀.continuousOn
  have hivt : ∀ x y, ∀ u ∈ Icc (f x) (f y), ∃ z, f z = u := fun x y u hu =>
    intermediate_value_univ x y hf hu
  -- a half-integer that is taken is taken at both points
  have hboth : ∀ x (j : ℤ), f x = j + 1 / 2 → f p = j + 1 / 2 := by
    intro x j hx
    obtain ⟨-, hmin, hmax⟩ := hhalf x j hx
    rcases (hhalf x j hx).1 with rfl | rfl
    · exact hx
    by_contra hp
    -- the circle less the point is connected
    obtain ⟨c, hc, hsurj, hinj, hc0, -⟩ := exists_param hC x
    have hpre : IsPreconnected (c '' Ioo 0 (2 * π)) := isPreconnected_Ioo.image _ hc.continuousOn
    have hmem : ∀ y, y ≠ x → y ∈ c '' Ioo 0 (2 * π) := fun y hy => by
      obtain ⟨t, ht, rfl⟩ := hsurj y
      exact ⟨t, ⟨ht.1.lt_of_ne fun h => hy (by rw [← h, hc0]), ht.2⟩, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, f y < f x := by
      by_contra! h
      exact hmin (Eventually.of_forall h)
    obtain ⟨z, hz⟩ : ∃ z, f x < f z := by
      by_contra! h
      exact hmax (Eventually.of_forall h)
    obtain ⟨w, hw, hwx⟩ := hpre.intermediate_value (hmem y fun h => hy.ne (congrArg f h))
      (hmem z fun h => hz.ne (congrArg f h).symm) hf.continuousOn ⟨hy.le, hz.le⟩
    obtain ⟨t, ht, rfl⟩ := hw
    rcases (hhalf (c t) j (hwx.trans hx)).1 with h | h
    · exact hp (by rw [← h, hwx, hx])
    · exact ht.1.ne' (hinj ⟨ht.1.le, ht.2⟩ ⟨le_rfl, Real.two_pi_pos⟩ (h.trans hc0.symm))
  have hone : ∀ x y (i j : ℤ), f x = i + 1 / 2 → f y = j + 1 / 2 → i = j := fun x y i j hi hj => by
    have := (hboth x i hi).symm.trans (hboth y j hj)
    exact_mod_cast (show (i : ℝ) = j by linarith)
  by_cases h : ∃ x, ∃ j : ℤ, f x = j + 1 / 2
  · obtain ⟨x, j, hx⟩ := h
    refine ⟨j, fun y => ⟨?_, ?_⟩, fun hne => absurd hx (hne x)⟩ <;> by_contra! hy
    · obtain ⟨z, hz⟩ := hivt y x ((j - 1 : ℤ) + 1 / 2)
        ⟨by push_cast; linarith, by push_cast; linarith⟩
      have := hone z x _ _ hz hx
      omega
    · obtain ⟨z, hz⟩ := hivt x y ((j + 1 : ℤ) + 1 / 2)
        ⟨by push_cast; linarith, by push_cast; linarith⟩
      have := hone z x _ _ hz hx
      omega
  · push Not at h
    suffices hk : ∀ y, f y ∈ Ioo ((⌊f p - 1 / 2⌋ : ℝ) + 1 / 2) (⌊f p - 1 / 2⌋ + 3 / 2) by
      refine ⟨⌊f p - 1 / 2⌋ + 1, fun y => ⟨?_, ?_⟩, fun _ y => ?_⟩ <;> push_cast <;>
        linarith [(hk y).1, (hk y).2]
    refine fun y => ⟨?_, ?_⟩ <;> by_contra! hy
    · obtain ⟨z, hz⟩ := hivt y p ((⌊f p - 1 / 2⌋ : ℤ) + 1 / 2)
        ⟨by linarith, by linarith [Int.floor_le (f p - 1 / 2)]⟩
      exact h z _ hz
    · obtain ⟨z, hz⟩ := hivt p y ((⌊f p - 1 / 2⌋ + 1 : ℤ) + 1 / 2)
        ⟨by push_cast; linarith [Int.lt_floor_add_one (f p - 1 / 2)], by push_cast; linarith⟩
      exact h z _ hz

end Canon

end

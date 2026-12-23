import Mathlib.Algebra.Ring.Periodic
import Canon.Other.Proofs.Lemmas.Analysis.SimpleZeros

/-!
# Parity of the number of transverse zeros

A differentiable periodic real function whose zeros are simple has an even number of zeros in a
period, by the count of simple zeros in an interval.
-/

open Set Filter Topology

namespace Canon

variable {f : ℝ → ℝ}

/-- A periodic differentiable function with only simple zeros has an even number of them in a
period. -/
theorem even_ncard_zeros_periodic (hf : Differentiable ℝ f) (hp : Function.Periodic f 1)
    (h : ∀ x, f x = 0 → deriv f x ≠ 0) : Even {t | t ∈ Ico (0 : ℝ) 1 ∧ f t = 0}.ncard := by
  have hc0 : Continuous f := hf.continuous
  obtain ⟨c, hc⟩ : ∃ c, f c ≠ 0 := by
    by_contra hall
    push Not at hall
    refine h 0 (hall 0) ?_
    rw [show f = fun _ => (0 : ℝ) from funext hall, deriv_const]
  have hc1 : f (c + 1) ≠ 0 := by rwa [hp c]
  have := (even_ncard_zeros_iff (lt_add_one c) hc0.continuousOn hc hc1 fun z _ => h z).2
    (by rw [hp c]; exact mul_self_pos.2 hc)
  have hbij : {t | t ∈ Ioo c (c + 1) ∧ f t = 0}.ncard =
      {t | t ∈ Ico (0 : ℝ) 1 ∧ f t = 0}.ncard := by
    refine Set.ncard_congr (fun t _ => Int.fract t) (fun t ht => ⟨⟨Int.fract_nonneg t,
      Int.fract_lt_one t⟩, ?_⟩) (fun s t hs ht e => ?_) (fun u hu => ?_)
    · rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg]
      have := hp.int_mul (-⌊t⌋) t
      rw [mul_one] at this
      rw [this]; exact ht.2
    · obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 e
      have h1 := hs.1.1; have h2 := hs.1.2; have h3 := ht.1.1; have h4 := ht.1.2
      have hk1 : (k : ℝ) < 1 := by linarith
      have hk2 : (-1 : ℝ) < k := by linarith
      have hk1' : k < 1 := by exact_mod_cast hk1
      have hk2' : -1 < k := by exact_mod_cast hk2
      obtain rfl : k = 0 := by omega
      simpa [sub_eq_zero] using hk
    · refine ⟨c + Int.fract (u - c), ⟨⟨?_, by linarith [Int.fract_lt_one (u - c)]⟩, ?_⟩, ?_⟩
      · refine lt_of_le_of_ne (by linarith [Int.fract_nonneg (u - c)]) fun e => hc ?_
        have hfr : Int.fract (u - c) = 0 := by linarith
        obtain ⟨k, hk⟩ := Int.fract_eq_zero_iff.1 hfr
        have := hp.int_mul k c
        rw [mul_one] at this
        rw [← this, show c + (k : ℝ) = u by linarith]
        exact hu.2
      · have := hp.int_mul (-⌊u - c⌋) u
        rw [mul_one] at this
        rw [show c + Int.fract (u - c) = u + ((-⌊u - c⌋ : ℤ) : ℝ) by
          rw [Int.fract]; push_cast; ring, this]
        exact hu.2
      · rw [show c + Int.fract (u - c) = u + ((-⌊u - c⌋ : ℤ) : ℝ) by
          rw [Int.fract]; push_cast; ring, Int.fract_add_intCast]
        exact Int.fract_eq_self.2 ⟨hu.1.1, hu.1.2⟩
  rwa [← hbij]

end Canon

/-
Cutoff functions on the circle.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.Compact

/-!
# Cutoffs on the circle

Periodic smooth functions that grow from zero to one in steps, each step changing one function
into the next only in a short interval.

## Main results

* `HandleCalculus.exists_cutoffs`.
-/

open Set Function Filter
open scoped ContDiff Topology

noncomputable section

namespace HandleCalculus

/-- Steps from zero to one along the circle, the step `j` changing nothing outside the interval
of radius `1 / N` about `j / N`. -/
theorem exists_cutoffs {N : ℕ} (hN : 2 ≤ N) :
    ∃ C : ℕ → ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (C j) ∧ Periodic (C j) 1) ∧ C 0 = 0 ∧ C N = 1 ∧
      (∀ j ≤ N, ∀ t, 0 ≤ C j t ∧ C j t ≤ 1) ∧ (∃ K, ∀ j ≤ N, ∀ t, |deriv (C j) t| ≤ K) ∧
      ∀ j < N, ∀ t : ℝ, 1 / (N : ℝ) < t - j / N → t - j / N < 1 - 1 / N →
        C (j + 1) =ᶠ[𝓝 t] C j := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hN2 : 1 / (N : ℝ) ≤ 1 / 2 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    exact one_div_le_one_div_of_le two_pos this
  let p : ℝ → ℝ := fun t =>
    Real.smoothTransition (Real.cos (2 * Real.pi * t) - Real.cos (2 * Real.pi / N))
  have hp : ContDiff ℝ ∞ p := Real.smoothTransition.contDiff.comp
    ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).sub contDiff_const)
  have hpp : Periodic p 1 := fun t => by
    simp only [p, mul_add, mul_one, Real.cos_add_two_pi]
  have hp0 : ∀ t, 0 ≤ p t := fun t => Real.smoothTransition.nonneg _
  let P : ℕ → ℝ → ℝ := fun j t => ∑ i ∈ Finset.range j, p (t - i / N)
  have hP : ∀ j, ContDiff ℝ ∞ (P j) := fun j =>
    ContDiff.sum fun i _ => hp.comp (contDiff_id.sub contDiff_const)
  have hPp : ∀ j, Periodic (P j) 1 := fun j t => by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show t + 1 - (i : ℝ) / N = t - i / N + 1 by ring, hpp]
  have hpos : ∀ t, 0 < P N t := by
    intro t
    have hx := Int.fract_nonneg t
    have hx1 := Int.fract_lt_one t
    set j := ⌊Int.fract t * N⌋₊ with hj
    have hjN : j < N := by
      rw [hj, Nat.floor_lt (by positivity)]
      nlinarith
    refine Finset.sum_pos' (fun i _ => hp0 _) ⟨j, Finset.mem_range.2 hjN, ?_⟩
    rw [show t - (j : ℝ) / N = Int.fract t - j / N + ⌊t⌋ by rw [Int.fract]; ring,
      show p (Int.fract t - j / N + ⌊t⌋) = p (Int.fract t - j / N) by
        simpa using hpp.int_mul ⌊t⌋ (Int.fract t - j / N)]
    refine Real.smoothTransition.pos_of_pos (sub_pos.2 ?_)
    have h1 : (j : ℝ) ≤ Int.fract t * N := Nat.floor_le (by positivity)
    have h2 : Int.fract t * N < j + 1 := Nat.lt_floor_add_one _
    have h3 : 0 ≤ Int.fract t - j / N := by
      rw [sub_nonneg, div_le_iff₀ hN0]
      exact h1
    have h4 : Int.fract t - j / N < 1 / N := by
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hN0]
      linarith
    rw [show 2 * Real.pi / N = 2 * Real.pi * (1 / N) by ring]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [Real.pi_pos]) (mul_lt_mul_of_pos_left h4 (by positivity))
  let C : ℕ → ℝ → ℝ := fun j t => P j t / P N t
  have hC : ∀ j, ContDiff ℝ ∞ (C j) := fun j => (hP j).div (hP N) fun t => (hpos t).ne'
  have hCp : ∀ j, Periodic (C j) 1 := fun j t => by simp only [C, hPp j t, hPp N t]
  have hbd : ∀ j, ∃ K, ∀ t, |deriv (C j) t| ≤ K := fun j => by
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      ((hC j).continuous_deriv (by simp)).continuousOn
    refine ⟨K, fun t => ?_⟩
    have he : C j = fun s => C j (s + -(⌊t⌋ : ℝ)) := funext fun s => by
      have := (hCp j).int_mul (-⌊t⌋) s
      push_cast at this
      simpa using this.symm
    rw [he, deriv_comp_add_const, show t + -(⌊t⌋ : ℝ) = Int.fract t by rw [Int.fract]; ring]
    exact hK _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  choose K hK using hbd
  obtain ⟨K₀, hK₀⟩ := ((Finset.range (N + 1)).image K).bddAbove
  refine ⟨C, fun j => ⟨hC j, hCp j⟩, funext fun t => by simp [C, P],
    funext fun t => div_self (hpos t).ne', fun j hj t => ⟨?_, ?_⟩, ⟨K₀, fun j hj t => ?_⟩,
    fun j hj t h1 h2 => ?_⟩
  · exact div_nonneg (Finset.sum_nonneg fun i _ => hp0 _) (hpos t).le
  · rw [div_le_one (hpos t)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hj)
      fun i _ _ => hp0 _
  · exact (hK j t).trans (hK₀ (Finset.mem_image_of_mem K (Finset.mem_range.2 (by omega))))
  · have hcos : Real.cos (2 * Real.pi * (t - j / N)) < Real.cos (2 * Real.pi / N) := by
      rw [show 2 * Real.pi / N = 2 * Real.pi * (1 / N) by ring]
      rcases le_total (t - j / N) (1 / 2) with h | h
      · exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
          (mul_lt_mul_of_pos_left h1 (by positivity))
      · have hflip : Real.cos (2 * Real.pi * (t - j / N)) =
            Real.cos (2 * Real.pi * (1 - (t - j / N))) := by
          rw [show 2 * Real.pi * (1 - (t - j / N)) = 2 * Real.pi - 2 * Real.pi * (t - j / N) by
            ring, Real.cos_two_pi_sub]
        rw [hflip]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
          (mul_lt_mul_of_pos_left (by linarith) (by positivity))
    have hev : ∀ᶠ s in 𝓝 t, Real.cos (2 * Real.pi * (s - j / N)) < Real.cos (2 * Real.pi / N) :=
      (by fun_prop : Continuous fun s : ℝ => Real.cos (2 * Real.pi * (s - j / N))).continuousAt
        |>.eventually (gt_mem_nhds hcos)
    filter_upwards [hev] with s hs
    simp only [C, P, Finset.sum_range_succ]
    rw [show p (s - (j : ℝ) / N) = 0 from
      Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hs.le), add_zero]

end HandleCalculus

end

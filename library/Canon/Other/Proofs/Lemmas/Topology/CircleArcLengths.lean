import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Arcs making up a circle

Finitely many injective paths in `ℝ / ℤ` that cover it up to finitely many points and meet each
other in finite sets have lengths adding up to one.

## Main results

* `Canon.sum_abs_lift_sub_eq_one`
-/

noncomputable section

open Set MeasureTheory
open scoped unitInterval

namespace Canon

/-- Injective paths that cover `ℝ / ℤ` up to a finite set, two of them meeting in a finite set,
lift with changes whose absolute values add up to one. -/
theorem sum_abs_lift_sub_eq_one {ι : Type*} [Fintype ι] (ℓ : ι → C(I, ℝ))
    (hinj : ∀ i, Function.Injective fun t => (ℓ i t : UnitAddCircle))
    {Z : Set UnitAddCircle} (hZ : Z.Finite)
    (hcov : ∀ x ∉ Z, ∃ i t, (ℓ i t : UnitAddCircle) = x)
    (hfin : ∀ i j, i ≠ j → (range (fun t => (ℓ i t : UnitAddCircle)) ∩
      range fun t => (ℓ j t : UnitAddCircle)).Finite) :
    ∑ i, |ℓ i 1 - ℓ i 0| = 1 := by
  let S : ι → Set UnitAddCircle := fun i => range fun t => (ℓ i t : UnitAddCircle)
  have hS : ∀ i, IsCompact (S i) := fun i =>
    isCompact_range ((AddCircle.continuous_mk' 1).comp (ℓ i).continuous)
  -- the lift runs through less than a period and monotonically
  have hrange : ∀ i, range (ℓ i) = uIcc (ℓ i 0) (ℓ i 1) := by
    intro i
    refine subset_antisymm ?_ ?_
    · have hi : Function.Injective (ℓ i) := fun a b h => hinj i (congrArg _ h)
      rintro _ ⟨t, rfl⟩
      rcases (ℓ i).continuous.strictMono_of_inj hi with hm | hm
      · exact Set.mem_uIcc_of_le (hm.monotone t.2.1) (hm.monotone t.2.2)
      · exact Set.mem_uIcc_of_ge (hm.antitone t.2.2) (hm.antitone t.2.1)
    · exact (isPreconnected_range (ℓ i).continuous).ordConnected.uIcc_subset (mem_range_self _)
        (mem_range_self _)
  have hlen : ∀ i, |ℓ i 1 - ℓ i 0| < 1 := by
    intro i
    by_contra h
    push Not at h
    obtain ⟨k, hk, hk1⟩ : ∃ k : ℤ, ℓ i 0 + k ∈ uIcc (ℓ i 0) (ℓ i 1) ∧ k ≠ 0 := by
      rcases le_abs.1 h with h' | h'
      · exact ⟨1, Set.mem_uIcc_of_le (by simp) (by push_cast; linarith), one_ne_zero⟩
      · exact ⟨-1, Set.mem_uIcc_of_ge (by push_cast; linarith) (by simp),
          neg_ne_zero.2 one_ne_zero⟩
    rw [← hrange] at hk
    obtain ⟨t, ht⟩ := hk
    have h0 : t = 0 := hinj i (by
      show (ℓ i t : UnitAddCircle) = ℓ i 0
      rw [ht, AddCircle.coe_add, add_eq_left, AddCircle.coe_eq_zero_iff]
      exact ⟨k, by simp⟩)
    rw [h0, left_eq_add, Int.cast_eq_zero] at ht
    exact hk1 ht
  -- so its image has that length
  have hvol : ∀ i, volume (S i) = ENNReal.ofReal |ℓ i 1 - ℓ i 0| := by
    intro i
    let a := min (ℓ i 0) (ℓ i 1)
    let b := max (ℓ i 0) (ℓ i 1)
    have hab : b - a = |ℓ i 1 - ℓ i 0| := max_sub_min_eq_abs _ _
    have hSi : S i = (fun x : ℝ => (x : UnitAddCircle)) '' Icc a b := by
      rw [← uIcc, ← hrange, ← range_comp]
      rfl
    rw [hSi, ← hab, AddCircle.add_projection_respects_measure 1 a
      (hSi ▸ (hS i).measurableSet), ← Real.volume_Ioc]
    have := hlen i
    rw [← hab] at this
    refine le_antisymm ((measure_mono fun x hx => ?_).trans
        ((measure_union_le (Ioc a b) {a + 1}).trans
      (by simp))) (measure_mono fun x hx => ⟨⟨x, ⟨hx.1.le, hx.2⟩, rfl⟩, hx.1, by linarith [hx.2]⟩)
    obtain ⟨⟨y, hy, hyx⟩, hx⟩ := hx
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1
      (show ((x - y : ℝ) : UnitAddCircle) = 0 by
        rw [AddCircle.coe_sub]; exact sub_eq_zero.2 hyx.symm)
    simp only [zsmul_eq_mul, mul_one] at hk
    have h1 : -1 < (k : ℝ) := by linarith [hy.2, hx.1]
    have h2 : (k : ℝ) < 2 := by linarith [hy.1, hx.2]
    have h1' : -1 < k := by exact_mod_cast h1
    have h2' : k < 2 := by exact_mod_cast h2
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · simp at hk
      exact Or.inl ⟨hx.1, by linarith [hy.2]⟩
    · simp at hk
      exact Or.inr (show x = a + 1 by linarith [hy.1, hx.2])
  have hnull : ∀ F : Set UnitAddCircle, F.Finite → volume F = 0 := fun F hF => by
    rw [← biUnion_of_singleton F, measure_biUnion_null_iff hF.countable]
    intro x _
    rw [← Metric.closedBall_zero, AddCircle.volume_closedBall]
    simp
  have hd : Pairwise fun i j => AEDisjoint volume (S i) (S j) := fun i j hij =>
    hnull _ (hfin i j hij)
  have hu := measure_iUnion₀ hd fun i => (hS i).measurableSet.nullMeasurableSet
  have huniv : volume (⋃ i, S i) = 1 := by
    refine le_antisymm ((measure_mono (subset_univ _)).trans_eq UnitAddCircle.measure_univ) ?_
    rw [← UnitAddCircle.measure_univ]
    refine (measure_mono fun x _ => show x ∈ (⋃ i, S i) ∪ Z from ?_).trans
      ((measure_union_le _ _).trans (by rw [hnull Z hZ, add_zero]))
    exact or_iff_not_imp_right.2 fun hx => mem_iUnion.2 (hcov x hx)
  rw [huniv, tsum_fintype] at hu
  simp only [hvol] at hu
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _] at hu
  exact (ENNReal.ofReal_eq_one.1 hu.symm)

end Canon

end

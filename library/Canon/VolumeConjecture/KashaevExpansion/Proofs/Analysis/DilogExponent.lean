import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.DilogExpansion
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.ExponentExpansion

/-!
# The quantum dilogarithm as an exponent with an expansion

The uniform expansions on closed strips give expansions of the exponents `qdilog N` and, for the
roots of unity `exp (4 π i / N)`, `levelDilog (N / 2)` on the open strip `0 < Re t < 1`.

## Main results

* `VolumeConjecture.Expansion.hasExponentExpansion_qdilog`: the expansion at the level `N`.
* `VolumeConjecture.Expansion.hasExponentExpansion_levelDilog_half`: the expansion at `N / 2`.
-/

noncomputable section

open Complex Filter Set Canon.QuantumDilog

namespace VolumeConjecture.Expansion

/-- A compact subset of the strip lies in a closed substrip bounded below. -/
theorem exists_substrip {Z : Set ℂ} (hZ : Z ⊆ {t : ℂ | 0 < t.re ∧ t.re < 1}) (hc : IsCompact Z) :
    ∃ δ B : ℝ, 0 < δ ∧ ∀ t ∈ Z, δ ≤ t.re ∧ t.re ≤ 1 - δ ∧ -B ≤ t.im := by
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨δ, hδ, hd⟩ := hc.exists_forall_le' (f := fun t : ℂ => min t.re (1 - t.re))
    (by fun_prop) (a := 0) fun t ht => lt_min (hZ ht).1 (sub_pos.2 (hZ ht).2)
  refine ⟨δ, B, hδ, fun t ht => ⟨(hd t ht).trans (min_le_left _ _), ?_, ?_⟩⟩
  · linarith [(hd t ht).trans (min_le_right _ _)]
  · linarith [neg_abs_le t.im, (Complex.abs_im_le_norm t).trans (hB t ht)]

/-- The classical dilogarithm is holomorphic on the strip. -/
theorem differentiableOn_dilog : DifferentiableOn ℂ dilog {t : ℂ | 0 < t.re ∧ t.re < 1} :=
  fun _ ht => (hasDerivAt_sechIntegral dilogWeight_props.1 dilogWeight_props.2 ht.1
    ht.2).differentiableAt.differentiableWithinAt

/-- The expansion of Faddeev's integral at the level `N` on the strip. -/
theorem hasExponentExpansion_qdilog :
    HasExponentExpansion {t : ℂ | 0 < t.re ∧ t.re < 1} qdilog dilog dilogCoeff := by
  intro Z hZ hc m
  obtain ⟨δ, B, hδ, hs⟩ := exists_substrip hZ hc
  obtain ⟨C, hC⟩ := exists_norm_qdilog_sub_sum_le hδ B m
  exact ⟨C, (eventually_gt_atTop 0).mono fun N hN t ht =>
    hC N hN t (hs t ht).1 (hs t ht).2.1 (hs t ht).2.2⟩

/-- The expansion of Faddeev's integral at the level `N / 2` on the strip. -/
theorem hasExponentExpansion_levelDilog_half :
    HasExponentExpansion {t : ℂ | 0 < t.re ∧ t.re < 1} (fun N => levelDilog ((N : ℝ) / 2))
      (fun t => dilog t / 2) (fun i t => 2 ^ i * dilogCoeff i t) := by
  intro Z hZ hc m
  obtain ⟨δ, B, hδ, hs⟩ := exists_substrip hZ hc
  obtain ⟨C, hC⟩ := exists_norm_levelDilog_sub_sum_le hδ B m
  refine ⟨C * 2 ^ (m + 1), (eventually_ge_atTop 2).mono fun N hN t ht => ?_⟩
  have hL : (1 : ℝ) ≤ (N : ℝ) / 2 := by
    rw [le_div_iff₀ two_pos, one_mul]
    exact_mod_cast hN
  refine le_trans (le_of_eq (congrArg _ ?_))
    ((hC _ hL t (hs t ht).1 (hs t ht).2.1 (hs t ht).2.2).trans_eq ?_)
  · have e : ∀ i ∈ Finset.range (m + 1), dilogCoeff i t / (((N : ℝ) / 2 : ℝ) : ℂ) ^ i =
        2 ^ i * dilogCoeff i t / (N : ℂ) ^ i := fun i _ => by
      push_cast
      rw [div_pow, div_div_eq_mul_div, mul_comm]
    rw [Finset.sum_congr rfl e]
    push_cast
    ring
  · rw [div_pow, div_div_eq_mul_div]

end VolumeConjecture.Expansion

end

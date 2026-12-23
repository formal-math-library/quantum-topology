import Canon.VolumeConjecture.Proofs.Counterexample

/-!
# The two growth rates of the cable

The volume conjecture is printed as an equation between a limit and the volume, for every knot.
For the two-strand cable, with one half twist, of the sum of two figure-eight knots there is no
such limit, whatever the logarithm of zero is taken to be: along the odd colours the growth rate
is twice the volume of the figure-eight knot, the simplicial volume of the cable, and along the
even colours the values are exponentially smaller.

## Main results

* `Disproofs.exists_knot_growth_odd_even`: the growth along the odd and the even colours.
-/

open scoped Manifold
open Finset Filter Topology ConjectureProofs.VolumeConjecture
open ConjectureProofs.VolumeConjecture.Cable

noncomputable section

namespace Disproofs

/-- For odd `N` the value of the cable is the square of the figure-eight value, up to
exponentially less. -/
theorem exists_norm_cableValue_le :
    ∃ ε > 0, ∀ᶠ N : ℕ in atTop, Odd N →
      ‖cableValue N‖ ≤ (1 + 132 * (N : ℝ) ^ 8 * Real.exp (-(ε * N))) * diagSum N ^ 2 := by
  obtain ⟨ε, hε, hev⟩ := exists_abs_shortSum_le_all
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hev, eventually_gt_atTop 0] with N hfar hN ho
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨k₀, hk₀⟩ := ho
  set δ := Real.exp (-(ε * ((n + 1 : ℕ) : ℝ)))
  have hδ0 : 0 ≤ δ := (Real.exp_pos _).le
  have hδ : δ ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ ε * ((n + 1 : ℕ) : ℝ) := by positivity
    linarith)
  have hN0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hN
  have hsnd := snd_brace_mul n
  rw [TrivSqZeroExt.snd_sum, ← add_sum_erase _ _ (mem_range.2 (by omega) : k₀ ∈ _)] at hsnd
  have hrest : ‖∑ k ∈ (range (n + 1)).erase k₀,
      TrivSqZeroExt.snd (dualEval (n + 1) (cableTerm n k))‖ ≤
        ((n + 1 : ℕ) : ℝ) * (528 * ((n + 1 : ℕ) : ℝ) ^ 8 * (δ * diagSum (n + 1) ^ 2)) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun k hk =>
      norm_snd_cableTerm_le hδ0 hδ hfar (Nat.lt_succ_iff.1 (mem_range.1 (mem_of_mem_erase hk)))
        fun hh => ne_of_mem_erase hk (by omega)).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (card_le_card (erase_subset _ _)).trans (card_range (n + 1)).le
  have htri := norm_add_le (TrivSqZeroExt.snd (dualEval (n + 1) (cableTerm n k₀)))
    (∑ k ∈ (range (n + 1)).erase k₀, TrivSqZeroExt.snd (dualEval (n + 1) (cableTerm n k)))
  rw [hsnd, norm_snd_cableTerm_self (by omega)] at htri
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 4 * ((n + 1 : ℕ) : ℝ) by positivity)
  linarith

/-- The volume of the complement of the figure-eight knot is `2π` times its growth rate. -/
theorem volume_complement_figureEight {K : SphereKnot}
    (hK : K.IsotopicB Knot.figureEight.toSphere) :
    (Hyperbolic.volume ↥K.complement).toReal = 2 * Real.pi * rate := by
  have hb := Hyperbolic.three_mul_lobachevsky_pi_div_three_bounds.1
  rw [(Knot.isHyperbolic_and_volume_figureEight hK).2, Hyperbolic.v3,
    show Hyperbolic.UpperHalfSpace.hyperbolicVolume Hyperbolic.v3.regularIdealTetrahedron =
      ENNReal.ofReal (3 * Hyperbolic.lobachevsky (Real.pi / 3)) from
      Hyperbolic.TetrahedronAux.volume_tetrahedron,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by linarith), rate]
  field_simp
  ring

/-- **Two growth rates for one knot.** Let `V` be the volume of the complement of the figure-eight
knot. Some knot has coloured Jones values at `exp (2πi/N)` with `2π log |J_N| / N → 2V` along the
odd `N`, and `|J_N| ≤ exp ((2V - ε) N / (2π))` for all large even `N`, with a fixed `ε > 0`. So
`log |J_N| / N` has no limit, in whatever sense the logarithm of zero is understood. -/
theorem exists_knot_growth_odd_even {K₀ : SphereKnot}
    (hK₀ : K₀.IsotopicB Knot.figureEight.toSphere) :
    ∃ K : SphereKnot, ∃ ε > 0,
      Tendsto (fun N : ℕ => 2 * Real.pi * Real.log ‖value K 1 N‖ / N)
          (atTop ⊓ 𝓟 {N : ℕ | Odd N}) (𝓝 (2 * (Hyperbolic.volume ↥K₀.complement).toReal)) ∧
        ∀ᶠ N : ℕ in atTop, Even N →
          ‖value K 1 N‖ ≤
            Real.exp ((2 * (Hyperbolic.volume ↥K₀.complement).toReal - ε) * N / (2 * Real.pi)) := by
  obtain ⟨K, hK⟩ := exists_knot_cable
  obtain ⟨ε, hε, hev⟩ := exists_eval_cable_bounds
  obtain ⟨ε', hε', hup⟩ := exists_norm_cableValue_le
  have hnorm : ∀ N, ‖value K 1 N‖ = ‖cableValue N‖ := fun N => by
    rw [value_one, hK, RCLike.norm_conj]
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hrate := tendsto_log_diagSum
  refine ⟨K, Real.pi * ε, by positivity, ?_, ?_⟩
  · simp only [hnorm, volume_complement_figureEight hK₀]
    have hlim : ∀ c : ℝ, Tendsto
        (fun N : ℕ => 2 * Real.pi * (2 * (Real.log (diagSum N) / N) + c / N))
        (atTop ⊓ 𝓟 {N : ℕ | Odd N}) (𝓝 (2 * (2 * Real.pi * rate))) := fun c => by
      have h := ((hrate.const_mul 2).add (tendsto_const_div_atTop_nhds_zero_nat c)).const_mul
        (2 * Real.pi)
      rw [add_zero, mul_left_comm] at h
      exact h.mono_left inf_le_left
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim (Real.log (1 / 2)))
      (hlim (Real.log 2)) ?_ ?_ <;> rw [eventually_inf_principal]
    · filter_upwards [hev, eventually_pow_mul_exp_le hε, eventually_gt_atTop 0] with N h he hN ho
      have hM := zero_lt_one.trans_le (one_le_diagSum hN)
      have hle : 1 / 2 * diagSum N ^ 2 ≤ ‖cableValue N‖ :=
        (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans (h.2 ho)
      have hlog := Real.log_le_log (by positivity) hle
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_two] at hlog
      rw [← mul_div_assoc, ← add_div, ← mul_div_assoc]
      gcongr
      linarith
    · filter_upwards [hev, hup, eventually_pow_mul_exp_le hε, eventually_pow_mul_exp_le hε',
        eventually_gt_atTop 0] with N h h' he he' hN ho
      have hM := zero_lt_one.trans_le (one_le_diagSum hN)
      have hpos : 0 < ‖cableValue N‖ := lt_of_lt_of_le
        (mul_pos (show (0 : ℝ) < 1 - 132 * (N : ℝ) ^ 8 * Real.exp (-(ε * N)) by linarith)
          (by positivity)) (h.2 ho)
      have hle : ‖cableValue N‖ ≤ 2 * diagSum N ^ 2 :=
        (h' ho).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
      have hlog := Real.log_le_log hpos hle
      rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow, Nat.cast_two] at hlog
      rw [← mul_div_assoc, ← add_div, ← mul_div_assoc]
      gcongr
      linarith
  · have hsmall : ∀ᶠ N : ℕ in atTop, Real.log (diagSum N) / N < rate + ε / 8 :=
      hrate.eventually_lt_const (by linarith)
    filter_upwards [hev, eventually_pow_mul_exp_le (show 0 < ε / 4 by positivity), hsmall,
      eventually_gt_atTop 0] with N h he hs hN hN2
    have hM := zero_lt_one.trans_le (one_le_diagSum hN)
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    rw [hnorm, volume_complement_figureEight hK₀]
    have hM2 : diagSum N ^ 2 ≤ Real.exp (2 * ((rate + ε / 8) * N)) := by
      rw [div_lt_iff₀ hNr] at hs
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ hM.le ((Real.log_le_iff_le_exp hM).1 hs.le) 2
    calc ‖cableValue N‖
        ≤ 132 * (N : ℝ) ^ 8 * Real.exp (-(ε / 4 * N)) *
            (Real.exp (-(3 * ε / 4 * N)) * diagSum N ^ 2) := by
          refine (h.1 hN2).trans_eq ?_
          rw [show -(ε * N) = -(ε / 4 * N) + -(3 * ε / 4 * N) by ring, Real.exp_add]
          ring
      _ ≤ 1 * (Real.exp (-(3 * ε / 4 * N)) * Real.exp (2 * ((rate + ε / 8) * N))) := by
          gcongr
          linarith
      _ = _ := by
          rw [one_mul, ← Real.exp_add]
          congr 1
          field_simp
          ring

end Disproofs

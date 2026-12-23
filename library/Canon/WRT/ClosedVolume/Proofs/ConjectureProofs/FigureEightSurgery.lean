/-
The volume conjecture of Chen and Yang for the integral surgeries on the figure-eight knot.
-/
import Canon.WRT.ClosedVolume.Proofs.ConjectureProofs.Logarithm
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs

/-!
# The Chen–Yang conjecture for integral surgeries on the figure-eight knot

A special case of `WRT.chenYangClosedVolumeConjecture`, proved in full: the closed hyperbolic
manifolds obtained by surgery on the figure-eight knot with an integer slope `p`, `5 ≤ |p|`.

## Main results

* `ConjectureProofs.ChenYang.closedVolume_figureEightSurgery`.
-/

noncomputable section

open scoped Manifold ContDiff Real Topology ComplexConjugate
open Filter

namespace ConjectureProofs.ChenYang

/-- The normalising factor `2 sin (2π/r) / √r` has no exponential growth or decay. -/
theorem tendsto_log_normalisation :
    Tendsto (fun r : ℕ => 4 * π / r * Real.log (2 * Real.sin (2 * π / r) / Real.sqrt r)) atTop
      (𝓝 0) := by
  have hlog : Tendsto (fun r : ℕ => Real.log r / r) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun r : ℕ => 4 * π * (2 / r) + 4 * π * 2 * (Real.log r / r)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).const_mul (4 * π)).add
      (hlog.const_mul (4 * π * 2))
  refine tendsto_zero_iff_norm_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun r => norm_nonneg _) ?_ hb)
  filter_upwards [eventually_ge_atTop 4] with r hr
  have hr4 : (4 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hpi := Real.pi_pos
  set x := 2 * π / (r : ℝ) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx2 : x ≤ π / 2 := by
    rw [hx, div_le_iff₀ hr0]
    nlinarith
  have hsin : 4 / (r : ℝ) ≤ Real.sin x := by
    refine le_trans (le_of_eq ?_) (Real.mul_le_sin hx0 hx2)
    rw [hx]
    field_simp
    ring
  have hs1 : 1 ≤ Real.sqrt r := by rw [Real.one_le_sqrt]; linarith
  have hsr : Real.sqrt r ≤ r := by
    rw [Real.sqrt_le_left hr0.le]
    nlinarith
  have hsin0 : 0 < Real.sin x := lt_of_lt_of_le (by positivity) hsin
  have hup : 2 * Real.sin x / Real.sqrt r ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Real.sin_le_one x]
  have hlo : 1 / (r : ℝ) ^ 2 ≤ 2 * Real.sin x / Real.sqrt r := by
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    have h4 : 4 ≤ Real.sin x * r := (div_le_iff₀ hr0).1 hsin
    nlinarith
  have habs : |Real.log (2 * Real.sin x / Real.sqrt r)| ≤ 2 + 2 * Real.log r := by
    have hlr : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
    rw [abs_le]
    constructor
    · have := Real.log_le_log (by positivity) hlo
      rw [one_div, Real.log_inv, Real.log_pow] at this
      push_cast at this
      linarith
    · have := Real.log_le_log (div_pos (by linarith) (by linarith)) hup
      have h2 := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) two_pos
      linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left habs (by positivity)).trans_eq (by ring)

/-- The normalising factor `2 sin (2π/r) / √r` times `r^(3/2)` tends to `4π`. -/
theorem tendsto_rpow_mul_normalisation :
    Tendsto (fun r : ℕ => (r : ℝ) ^ (3 / 2 : ℝ) * (2 * Real.sin (2 * π / r) / Real.sqrt r)) atTop
      (𝓝 (4 * π)) := by
  have h := ((Real.continuous_sinc.tendsto 0).comp
    (tendsto_const_div_atTop_nhds_zero_nat (2 * π))).const_mul (4 * π)
  rw [Real.sinc_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hpi := Real.pi_pos
  rw [Function.comp_apply, Real.sinc_of_ne_zero (by positivity), Real.sqrt_eq_rpow,
    show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hr0, Real.rpow_one]
  have := (Real.rpow_pos_of_pos hr0 (1 / 2)).ne'
  field_simp
  ring

/-- If numbers divided by `exp (r μ)` tend to a number that is not `0`, then the quotients of
successive ones tend to `exp (2 μ)`. -/
theorem tendsto_div_of_tendsto_div_exp {R : ℕ → ℂ} {a μ : ℂ} (ha : a ≠ 0)
    (h : Tendsto (fun r : ℕ => R r / Complex.exp (r * μ)) (atTop ⊓ 𝓟 {r : ℕ | Odd r}) (𝓝 a)) :
    Tendsto (fun r : ℕ => R (r + 2) / R r) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
      (𝓝 (Complex.exp (2 * μ))) := by
  have := ((h.comp tendsto_add_two_odd).div h ha).mul_const (Complex.exp (2 * μ))
  rw [div_self ha, one_mul] at this
  refine this.congr fun r => ?_
  have h0 := Complex.exp_ne_zero (r * μ)
  have h2 := Complex.exp_ne_zero (2 * μ)
  simp only [Pi.div_apply, Function.comp_apply, Nat.cast_add, Nat.cast_ofNat, add_mul,
    Complex.exp_add]
  field_simp

/-- **The Chen–Yang conjecture for the integral surgeries on the figure-eight knot**: for
`5 ≤ |p|` the surgery is hyperbolic and has all the properties that
`WRT.chenYangClosedVolumeConjecture` claims.  The logarithms can moreover be chosen such that
`2π i (ℓ (r + 2) - ℓ r)` has the same limit, which determines `c` modulo `4π²`. -/
theorem closedVolume_figureEightSurgery
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsotopicB Knot.figureEight.toSphere) {p : ℤ} (hp : 5 ≤ |p|)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : Kirby.IsSurgery ⟨K, fun _ => p⟩ M oM) :
    Nonempty (Hyperbolic.CompleteStructure M) ∧
    (∀ r : ℕ, Odd r → 3 ≤ r → ∃! z : ℂ, WRT.IsSO3Value r M oM z) ∧
      ∀ R : ℕ → ℂ, (∀ r : ℕ, Odd r → 3 ≤ r → WRT.IsSO3Value r M oM (R r)) →
        (∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, R r ≠ 0) ∧
          (∃ (ℓ : ℕ → ℂ) (c : ℝ), Hyperbolic.IsChernSimonsInvariant oM c ∧
            (∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, Complex.exp (ℓ r) = R r) ∧
            Tendsto (fun r : ℕ => 2 * π * Complex.I * (ℓ (r + 2) - ℓ r))
              (atTop ⊓ 𝓟 {r : ℕ | Odd r})
              (𝓝 ((c : ℂ) + (Hyperbolic.volume M).toReal * Complex.I)) ∧
            Tendsto (fun r : ℕ => 4 * π * Complex.I / r * ℓ r) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
              (𝓝 ((c : ℂ) + (Hyperbolic.volume M).toReal * Complex.I))) ∧
          Tendsto (fun r : ℕ => 4 * π / r * Real.log ‖R r‖) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
            (𝓝 (Hyperbolic.volume M).toReal) := by
  obtain ⟨hhyp, hex, hasym⟩ := WRT.ohtsuki_figureEightSurgery_proved K hK p oM hM
  refine ⟨hhyp.2 hp, fun r hr h3 => ?_, fun R hR => ?_⟩
  · obtain ⟨z, hz⟩ := hex r hr h3
    exact ⟨z, hz, fun y hy => eq_of_isSO3Value hy hz⟩
  let N : ℕ → ℝ := fun r => 2 * Real.sin (2 * π / r) / Real.sqrt r
  obtain ⟨⟨w, c, hw, hc, hO⟩, hne, -⟩ := hasym (fun r => conj (R r) / ((N r : ℝ) : ℂ))
    (fun r hr h3 => ⟨R r, hR r hr h3, rfl⟩) hp
  set v : ℝ := (Hyperbolic.volume M).toReal
  refine closedVolume_conclusion_of_tendsto_div oM hc ?_
  rw [show ((v : ℂ) - c * Complex.I) / (2 * π) = 2 * ((v - c * Complex.I) / (4 * π)) by ring]
  -- `R r` is asymptotic to a constant times `exp (r (v - i c) / 4π)`
  have h1 := (hO.trans_tendsto
    (tendsto_inv_atTop_nhds_zero_nat.mono_left inf_le_left)).add_const (1 : ℂ)
  simp only [sub_add_cancel, zero_add] at h1
  have h2 := (h1.mul_const w).mul ((Complex.continuous_ofReal.tendsto _).comp
    (tendsto_rpow_mul_normalisation.mono_left (inf_le_left (b := 𝓟 {r : ℕ | Odd r}))))
  refine tendsto_div_of_tendsto_div_exp (a := conj (1 * w * ((4 * π : ℝ) : ℂ))) ?_
    (((Complex.continuous_conj.tendsto _).comp h2).congr' ?_)
  · simp [hw]
  · filter_upwards [hne, (eventually_gt_atTop 0).filter_mono inf_le_left] with r hr hr0
    have hN : ((N r : ℝ) : ℂ) ≠ 0 := fun h => hr (by simp [h])
    have hpow : (((r : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (Nat.cast_pos.2 hr0) _).ne'
    have hE : Complex.exp (r * ((v - c * Complex.I) / (4 * π))) =
        conj (Complex.exp (r * (v + Complex.I * c) / (4 * π))) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, map_natCast,
        map_ofNat]
      ring
    have hE0 := Complex.exp_ne_zero (r * (v + Complex.I * c) / (4 * π))
    rw [hE]
    change conj (conj (R r) / (N r : ℂ) / (w * (((r : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
      Complex.exp (r * (v + Complex.I * c) / (4 * π))) * w *
        (((r : ℝ) ^ (3 / 2 : ℝ) * N r : ℝ) : ℂ)) = _
    rw [Complex.ofReal_mul, show ∀ a n ρ E : ℂ, n ≠ 0 → ρ ≠ 0 → E ≠ 0 →
      a / n / (w * ρ * E) * w * (ρ * n) = a / E from fun a n ρ E hn hρ hE => by field_simp,
      map_div₀, Complex.conj_conj]
    exacts [hN, hpow, hE0]

end ConjectureProofs.ChenYang

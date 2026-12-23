import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.CouponStrips
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Shells

/-!
# Scales of strips at coupons

Every strip has errors beside the coupon and on the legs for which all small meshes are a scale.
On small meshes whole turns times a shell of heights that ends inside the band are an angle.

## Main statements

* `Canon.Skein.RibbonLevel.CouponStrip.exists_eventually_isScale`
* `Canon.Skein.RibbonLevel.CouponStrip.eventually_isAngle`
-/

noncomputable section

open Set Filter Topology

namespace Canon.Skein.RibbonLevel

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

namespace CouponStrip

variable {l : CouponLabel κ Coupon} (Z : CouponStrip l)

/-- Every strip has errors for which all small meshes are a scale. -/
theorem exists_eventually_isScale {r : ℝ} (hr : 0 < r) (hrR : r < Z.radius) :
    ∃ ρ μ : ℝ, ∀ᶠ g in 𝓝[>] (0 : ℝ), Z.IsScale r g ρ μ := by
  set I := Icc (Z.centre 1 - Z.radius) (Z.centre 1 + Z.radius)
  have hc : ∀ i, ContinuousOn (fun y => Z.other i y 0) I := fun i =>
    (PiLp.continuous_apply 2 _ 0).comp_continuousOn (Z.continuousOn_other i)
  have hapart : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i j, i < j → ∀ y ∈ I,
      8 * ρ < Z.other j y 0 - Z.other i y 0 := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i < j
    · filter_upwards [CouponGraph.eventually_forall_lt isCompact_Icc
        (((hc j).sub (hc i)).div_const 8)
        fun y hy => div_pos (sub_pos.2 (Z.strictMono_other y hy hij)) (by norm_num)]
        with ρ h _ y hy
      have := h y hy
      simp only [Pi.sub_apply] at this
      linarith
    · exact Eventually.of_forall fun ρ h => absurd h hij
  have hbeside : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, ∀ y ∈ I,
      Z.halfWidth + 8 * ρ < |Z.other i y 0 - Z.centre 0| := by
    refine eventually_all.2 fun i => ?_
    filter_upwards [CouponGraph.eventually_forall_lt
      (f := fun y => (|Z.other i y 0 - Z.centre 0| - Z.halfWidth) / 8) isCompact_Icc
      ((((hc i).sub continuousOn_const).abs.sub continuousOn_const).div_const 8)
      fun y hy => div_pos (sub_pos.2 (Z.lt_abs_other i y hy)) (by norm_num)] with ρ h y hy
    linarith [h y hy]
  have hsmall : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < (Z.radius - r) / 4 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
  obtain ⟨ρ, ⟨⟨hρ₁, hρ₂⟩, hρ₃⟩, hρ : 0 < ρ⟩ :=
    (((hapart.and hbeside).and hsmall).and self_mem_nhdsWithin).exists
  have hinside : ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ p, ∀ σ ∈ Icc (0 : ℝ) (2 * Z.radius / Z.boxHeight),
      |Z.legOffset p σ| + 8 * μ < Z.halfWidth := by
    refine eventually_all.2 fun p => ?_
    have h0 : ∀ σ ∈ Icc (0 : ℝ) (2 * Z.radius / Z.boxHeight),
        |Z.legOffset p σ| < Z.halfWidth := fun σ hσ => by
      have h1 : σ ≤ 1 := hσ.2.trans
        ((div_le_one Z.boxHeight_pos).2 (by linarith [Z.radius_lt]))
      rw [legOffset, abs_mul, abs_mul, abs_of_pos Z.boxWidth_pos,
        abs_of_nonneg (mul_nonneg hσ.1 (by linarith) : 0 ≤ σ * (2 - σ))]
      exact Z.abs_leg_lt p σ hσ
    filter_upwards [CouponGraph.eventually_forall_lt
      (f := fun σ => (Z.halfWidth - |Z.legOffset p σ|) / 8) isCompact_Icc
      (by unfold legOffset; fun_prop) fun σ hσ => div_pos (sub_pos.2 (h0 σ hσ)) (by norm_num)]
      with μ h σ hσ
    linarith [h σ hσ]
  have hplaces : ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ p q : l.Port,
      (centredPlace l p).1 < (centredPlace l q).1 →
        16 * μ < Z.boxWidth * ((centredPlace l q).1 - (centredPlace l p).1) := by
    refine eventually_all.2 fun p => eventually_all.2 fun q => ?_
    by_cases hpq : (centredPlace l p).1 < (centredPlace l q).1
    · have hgap := mul_pos Z.boxWidth_pos (sub_pos.2 hpq)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) <
        Z.boxWidth * ((centredPlace l q).1 - (centredPlace l p).1) / 16 by positivity))]
        with μ hμ _
      linarith [show μ < _ from hμ]
    · exact Eventually.of_forall fun μ h => absurd h hpq
  obtain ⟨μ, ⟨hμ₁, hμ₂⟩, hμ : 0 < μ⟩ := ((hinside.and hplaces).and self_mem_nhdsWithin).exists
  refine ⟨ρ, μ, ?_⟩
  have hslow : ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ i, ∀ y ∈ I, ∀ y' ∈ I,
      |y' - y| ≤ g → |Z.other i y' 0 - Z.other i y 0| < ρ := by
    refine eventually_all.2 fun i => ?_
    obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous (hc i)) ρ hρ
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hη)] with g hg y hy y' hy' h
    have := hu y' hy' y hy (by rw [Real.dist_eq]; exact h.trans_lt hg)
    rwa [Real.dist_eq] at this
  have hmesh : Tendsto (fun g : ℝ => 2 * g * Z.boxWidth / Z.boxHeight) (𝓝[>] 0) (𝓝 0) :=
    ((((continuous_const.mul continuous_id).mul continuous_const).div_const _).tendsto' 0 0
      (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < r / 6 by
      linarith)), nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < (Z.radius - r) / 6 by linarith)),
    hslow, hmesh.eventually_lt_const hμ] with g hg hg₁ hg₂ hg₃ hg₄
  exact {
    gap_pos := hg
    gap_lt := by linarith [show g < r / 6 from hg₁]
    add_lt := by linarith [show g < (Z.radius - r) / 6 from hg₂]
    error_pos := hρ
    legError_pos := hμ
    other_apart := hρ₁
    other_beside := hρ₂
    other_slow := hg₃
    leg_inside := hμ₁
    leg_apart := fun p q _ h => by linarith [hμ₂ p q h] }

/-- On small meshes whole turns times a shell that ends inside the band are an angle. -/
theorem eventually_isAngle {r μ δ ε : ℝ} (hr : ε * Z.boxHeight < r) (hμ : 0 < μ) (hδ : 0 < δ)
    (hε : 0 < ε) (m : ℤ) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ y₀, Z.IsAngle r g μ m y₀
      fun y => m * shellTime δ ε ((y - y₀) / Z.boxHeight) := by
  have hH := Z.boxHeight_pos
  have hW := Z.halfWidth_pos
  obtain ⟨z, hz, hzero⟩ := Metric.eventually_nhds_iff.1 (shellTime_eventually_eq_zero hδ hε)
  simp only [dist_zero_right, Real.norm_eq_abs] at hzero
  have hcont : Continuous (shellTime δ ε) := (contDiff_shellTime hδ hε).continuous
  set e := min (1 / 16) (μ * z / (16 * Real.pi * Z.halfWidth)) / (|(m : ℝ)| + 1) with he_def
  have he : 0 < e := by
    have := Real.pi_pos
    positivity
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := -(ε + 1)) (b := ε + 1)).uniformContinuousOn_of_continuous
      hcont.continuousOn) e he
  have hclose : ∀ u u', |u' - u| < min η 1 → |shellTime δ ε u' - shellTime δ ε u| < e := by
    intro u u' h
    obtain ⟨h1, h2⟩ := lt_min_iff.1 h
    obtain ⟨h2a, h2b⟩ := abs_lt.1 h2
    have one : ∀ w, ε ≤ |w| → shellTime δ ε w = 1 := fun w hw =>
      shellTime_eq_one hδ hε (by nlinarith [sq_abs w])
    by_cases hout : ε ≤ |u| ∧ ε ≤ |u'|
    · rw [one _ hout.1, one _ hout.2, sub_self, abs_zero]; exact he
    · have hmem : u ∈ Icc (-(ε + 1)) (ε + 1) ∧ u' ∈ Icc (-(ε + 1)) (ε + 1) := by
        rcases not_and_or.1 hout with h0 | h0 <;> obtain ⟨a, b⟩ := abs_lt.1 (not_le.1 h0) <;>
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
      have := hu u' hmem.2 u hmem.1 (by rw [Real.dist_eq]; exact h1)
      rwa [Real.dist_eq] at this
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < min η 1 * Z.boxHeight by positivity)),
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < z * Z.boxHeight / 6 by positivity)),
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < (r - ε * Z.boxHeight) / 3 by linarith))]
    with g (hg : 0 < g) (hg₁ : g < min η 1 * Z.boxHeight) (hg₂ : g < z * Z.boxHeight / 6)
      (hg₃ : g < (r - ε * Z.boxHeight) / 3) y₀
  refine ⟨(hcont.comp (by fun_prop)).const_mul _, fun s hs => ?_, fun s hs => ?_,
    fun s s' hs => ?_⟩
  · rw [hzero (show |(s - y₀) / Z.boxHeight| < z by
      rw [abs_div, abs_of_pos hH, div_lt_iff₀ hH]; nlinarith [mul_pos hz hH]), mul_zero]
  · rw [shellTime_eq_one hδ hε, mul_one]
    rw [div_pow, le_div_iff₀ (pow_pos hH 2), ← mul_pow, ← sq_abs (s - y₀)]
    gcongr
    linarith
  have hdiv : |(s' - y₀) / Z.boxHeight - (s - y₀) / Z.boxHeight| < min η 1 := by
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hH, div_lt_iff₀ hH]
    linarith
  rw [← mul_sub, abs_mul]
  have hd : |(m : ℝ)| * |shellTime δ ε ((s' - y₀) / Z.boxHeight) -
      shellTime δ ε ((s - y₀) / Z.boxHeight)| ≤
        min (1 / 16) (μ * z / (16 * Real.pi * Z.halfWidth)) := by
    refine (mul_le_mul (le_add_of_nonneg_right zero_le_one) (hclose _ _ hdiv).le (abs_nonneg _)
      (by positivity)).trans_eq ?_
    rw [he_def]
    field_simp
  refine ⟨hd.trans (min_le_left _ _), ?_⟩
  rcases lt_or_ge |s - y₀| (z * Z.boxHeight / 2) with hnear | hfar
  · have hb := abs_sub_le s' s y₀
    rw [hzero (show |(s' - y₀) / Z.boxHeight| < z by
      rw [abs_div, abs_of_pos hH, div_lt_iff₀ hH]; nlinarith [mul_pos hz hH]),
      hzero (show |(s - y₀) / Z.boxHeight| < z by
        rw [abs_div, abs_of_pos hH, div_lt_iff₀ hH]; nlinarith [mul_pos hz hH]),
      sub_self, abs_zero, mul_zero, mul_zero]
    positivity
  · have h1 := mul_le_mul_of_nonneg_left (hd.trans (min_le_right _ _))
      (show 0 ≤ 16 * Real.pi * Z.halfWidth by positivity)
    rw [mul_div_cancel₀ _ (show 16 * Real.pi * Z.halfWidth ≠ 0 by positivity)] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hμ.le)
    rw [le_div_iff₀ hH]
    linarith

end CouponStrip

end Canon.Skein.RibbonLevel

end

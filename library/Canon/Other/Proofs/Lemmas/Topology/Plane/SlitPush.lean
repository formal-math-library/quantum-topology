import Canon.Other.Proofs.Lemmas.Topology.Plane.SlitPush.Bend
import Canon.Other.Proofs.Lemmas.Topology.Plane.SlitPush.Graph
import Canon.Other.Proofs.Lemmas.Topology.Plane.SlitPush.Opening
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Opening a slit into a puncture

A diffeomorphism of the plane less the origin onto the plane less the segment from `0` to `1`,
the identity outside a sector about the segment, takes the two rays of slope `± m` near the
origin onto a given curve through `1` transverse to the axis, and the sector between them to the
outer side of the curve. It is an opening followed by a bend, both shears along the axis.

## Main definitions

* `Canon.SlitPush.IsSlitPush`

## Main results

* `Canon.SlitPush.exists_isSlitPush`
-/

noncomputable section

open Set Filter Topology Metric Function
open scoped ContDiff

namespace Canon.SlitPush

/-- `F` carries the plane less the origin diffeomorphically onto the plane less the segment, moves
only the sector, and near the origin reads the side of the curve `H = 0` in the ray function,
outer side to inner sector. -/
structure IsSlitPush (c U m ρ : ℝ) (H : ℂ → ℝ) (V Neg : Set ℂ) (F : ℂ → ℂ) : Prop where
  contDiffAt : ∀ ζ ≠ 0, ContDiffAt ℝ ∞ F ζ
  bijective_fderiv : ∀ ζ ≠ 0, Bijective (fderiv ℝ F ζ)
  bijOn : BijOn F {0}ᶜ (Complex.ofReal '' Icc 0 1)ᶜ
  eq_self : ∀ ζ, ζ ∉ sector c U → F ζ = ζ
  im_eq : ∀ ζ, (F ζ).im = ζ.im
  pos : ∀ ζ ≠ 0, ‖ζ‖ < ρ → 0 < rayFunction m ζ → F ζ ∈ V ∧ 0 < H (F ζ)
  zero : ∀ ζ ≠ 0, ‖ζ‖ < ρ → rayFunction m ζ = 0 → F ζ ∈ V ∧ H (F ζ) = 0 ∧
    0 < fderiv ℝ H (F ζ) (fderiv ℝ F ζ 1)
  neg : ∀ ζ ≠ 0, ‖ζ‖ < ρ → rayFunction m ζ < 0 → F ζ ∈ Neg ∨ (F ζ ∈ V ∧ H (F ζ) < 0)
  axis : ∀ ζ ≠ 0, ∃ t : ℝ, 0 < t ∧ fderiv ℝ F ζ 1 = (t : ℂ)
  tendsto_one : Tendsto F (𝓝[{ζ | ζ ≠ 0 ∧ rayFunction m ζ = 0}] 0) (𝓝 1)

/-- The rays of slope `± m` go to the wedge and the sector between them to the right of it. -/
theorem opening_compare {m d u u' v k : ℝ} (hm : 0 < m) (hd : 0 < d) (hk : k = d / m)
    (hle : u' ≤ 1 + d * u) (heq : |v| ≤ m * u → u' = 1 + d * u) :
    (|v| < m * u ↔ 1 + k * |v| < u') ∧ (|v| = m * u ↔ u' = 1 + k * |v|) := by
  have hk0 : 0 < k := hk ▸ div_pos hd hm
  have hkm : k * (m * u) = d * u := by rw [hk]; field_simp
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [heq h.le, ← hkm]
    gcongr
  · by_contra h'
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 h') hk0.le]
  · rw [heq h.le, h, hkm]
  · have h'' : |v| ≤ m * u := by
      by_contra h'
      nlinarith [mul_lt_mul_of_pos_left (not_le.1 h') hk0]
    rw [heq h''] at h
    exact mul_left_cancel₀ hk0.ne' (by linarith)

/-- **Opening a slit.** -/
theorem exists_isSlitPush {c U m : ℝ} (hm : 0 < m) (hmc : m < c) (hU : 1 < U) {H : ℂ → ℝ}
    {V Neg : Set ℂ} (hV : V ∈ 𝓝 (1 : ℂ)) (hH : ContDiffOn ℝ ∞ H V) (h1 : H 1 = 0)
    (hd : 0 < fderiv ℝ H 1 1) (hNeg : IsOpen Neg) (hseg : Complex.ofReal '' Ico 0 1 ⊆ Neg) :
    ∃ ρ > 0, ∃ F, IsSlitPush c U m ρ H V Neg F := by
  obtain ⟨g, a, δ₀, Λ, ha, ha1, hδ₀, hΛ, hg0, hg, hgΛ, hbox⟩ := exists_graph hV hH h1 hd
  obtain ⟨p, d, hd0, hd1, hps, hpsupp, hpn, hpb, hplin⟩ := exists_opening hm hmc hU
  have hc : 0 < c := hm.trans hmc
  set k := d / m with hk_def
  have hk : 0 < k := div_pos hd0 hm
  set τ := min (min (U - 1) (a / 4)) (min (1 / 4) (c / 4))
  have hτ : 0 < τ :=
    lt_min (lt_min (by linarith) (by linarith)) (lt_min (by norm_num) (by linarith))
  have hτU : τ ≤ U - 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hτa : τ ≤ a / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hτq : τ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hτc : τ ≤ c / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ, hδ, hδδ₀, q, hqs, hqsupp, hqmono, hqb, hqpt⟩ := exists_bend hk hδ₀ hg hgΛ hΛ hτ
  set A := shear q
  set G := shear p
  have hAfix : ∀ z : ℂ, z.im = 0 → A z = z := fun z h =>
    shear_of_eq_zero (not_not.1 fun h' => (hqsupp z h').1 h)
  have hAb : BijOn A (Complex.ofReal '' Icc 0 1)ᶜ (Complex.ofReal '' Icc 0 1)ᶜ := by
    have himg : A '' (Complex.ofReal '' Icc 0 1) = Complex.ofReal '' Icc 0 1 :=
      EqOn.image_eq_self fun z ⟨t, _, e⟩ => hAfix z (by rw [← e]; simp)
    have h := hqb.1.injOn.bijOn_image (s := (Complex.ofReal '' Icc 0 1)ᶜ)
    rwa [image_compl_eq hqb, himg] at h
  have hG1 : ∀ z ≠ 0, G z ≠ 1 := fun z hz h =>
    hpb.mapsTo (show z ∈ ({0}ᶜ : Set ℂ) from hz) ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [G, h]⟩
  -- small neighbourhood of the segment
  obtain ⟨ε, hε, hεN⟩ : ∃ ε > 0, ∀ z : ℂ, z.re ∈ Icc (-ε) (1 - a / 2) → |z.im| ≤ ε → z ∈ Neg := by
    obtain ⟨ε, hε, hsub⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1 - a / 2)).image
      Complex.continuous_ofReal).exists_thickening_subset_open hNeg
        ((image_mono (Icc_subset_Ico_right (by linarith))).trans hseg)
    refine ⟨ε / 4, by linarith, fun z hre him => hsub ?_⟩
    refine Metric.mem_thickening_iff.2 ⟨(max 0 z.re : ℝ), mem_image_of_mem _
      ⟨le_max_left _ _, max_le (by linarith) hre.2⟩, ?_⟩
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have : |z.re - max 0 z.re| ≤ ε / 4 := by
      rcases le_total 0 z.re with h | h
      · simp [max_eq_right h]; linarith
      · rw [max_eq_left h, sub_zero, abs_le]; constructor <;> linarith [hre.1]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    linarith
  set ρ := min (min ε δ) (min (τ / 2) (a / (4 * (1 + Λ))))
  have hρ : 0 < ρ := lt_min (lt_min hε hδ) (lt_min (by linarith) (by positivity))
  have hρε : ρ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hρδ : ρ ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have hρτ : ρ ≤ τ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρa : ρ * (4 * (1 + Λ)) ≤ a := by
    have : ρ ≤ a / (4 * (1 + Λ)) := (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  -- the image of a point near the origin, against the graph
  have key : ∀ z : ℂ, z ≠ 0 → ‖z‖ < ρ → ∃ u'' : ℝ, A (G z) = ⟨u'', z.im⟩ ∧ -ρ ≤ u'' ∧
      u'' < 1 + a ∧ |g z.im - 1| ≤ a / 4 ∧ |g z.im - 1| ≤ Λ * |z.im| ∧
      (0 < rayFunction m z ↔ g z.im < u'') ∧ (rayFunction m z = 0 ↔ u'' = g z.im) := by
    intro z _ hzρ
    have hv : |z.im| < ρ := (Complex.abs_im_le_norm z).trans_lt hzρ
    have hu : |z.re| < ρ := (Complex.abs_re_le_norm z).trans_lt hzρ
    obtain ⟨hu1, hu2⟩ := abs_lt.1 hu
    set v := z.im
    set u' := z.re + p z with hu'
    have hGz : G z = ⟨u', v⟩ := Complex.ext (by simp [G, u']) (by simp [G, v])
    have hlow : -ρ ≤ u' := by linarith [hpn z]
    have hhigh : u' ≤ 1 + ρ := by
      rcases le_or_gt z.re 0 with h | h
      · have : p z = 0 := not_not.1 fun h' => (hpsupp z h').1.not_ge h
        rw [hu', this]; linarith
      · refine (hplin z h (by linarith)).1.trans ?_
        nlinarith
    refine ⟨u' + q ⟨u', v⟩, by rw [hGz]; exact Complex.ext (by simp [A]) (by simp [A]), ?_, ?_,
      ?_, hgΛ v (abs_lt.1 (by linarith)), ?_⟩
    · by_cases h0 : q ⟨u', v⟩ = 0
      · rw [h0, add_zero]; exact hlow
      · obtain ⟨hv0, hb, -⟩ := hqsupp _ h0
        obtain ⟨hlo, -⟩ := abs_lt.1 hb
        simp only at hv0 hlo
        have hfix : q ⟨1 - τ, v⟩ = 0 := by
          by_contra h
          have := (hqsupp _ h).2.1
          simp [abs_of_pos hτ] at this
        have h3 := hqmono v hv0 (show 1 - τ < u' by linarith)
        simp only [hfix, add_zero] at h3
        linarith
    · by_cases h0 : q ⟨u', v⟩ = 0
      · rw [h0, add_zero]; linarith
      · obtain ⟨hv0, hb, -⟩ := hqsupp _ h0
        obtain ⟨-, hhi⟩ := abs_lt.1 hb
        simp only at hv0 hhi
        have hfix : q ⟨1 + τ, v⟩ = 0 := by
          by_contra h
          have := (hqsupp _ h).2.1
          simp [abs_of_pos hτ] at this
        have h3 := hqmono v hv0 (show u' < 1 + τ by linarith)
        simp only [hfix, add_zero] at h3
        linarith
    · refine (hgΛ v (abs_lt.1 (by linarith))).trans ?_
      nlinarith [abs_nonneg v]
    have hcompare : (1 + k * |v| < u' ↔ g v < u' + q ⟨u', v⟩) ∧
        (u' = 1 + k * |v| ↔ u' + q ⟨u', v⟩ = g v) := by
      by_cases hv0 : v = 0
      · rw [show q ⟨u', v⟩ = 0 from not_not.1 fun h => (hqsupp _ h).1 hv0, hv0]
        simp [hg0]
      · rw [← hqpt v hv0 (by linarith)]
        have hmono := hqmono v hv0
        exact ⟨(hmono.lt_iff_lt (a := 1 + k * |v|) (b := u')).symm,
          (hmono.injective.eq_iff (a := u') (b := 1 + k * |v|)).symm⟩
    rw [← hcompare.1, ← hcompare.2]
    rcases le_or_gt z.re 0 with hp | hp
    · have hneg := rayFunction_neg_of_re_nonpos m hp
      have hp0 : p z = 0 := not_not.1 fun h => (hpsupp z h).1.not_ge hp
      have : 0 ≤ k * |v| := by positivity
      simp only [u', hp0, add_zero]
      exact ⟨⟨fun h => absurd h hneg.not_gt, fun h => by linarith⟩,
        ⟨fun h => absurd h hneg.ne, fun h => by linarith⟩⟩
    · obtain ⟨hle, heq⟩ := hplin z hp (by linarith)
      obtain ⟨hs1, hs2⟩ := rayFunction_sign hm hp
      rw [hs1, hs2]
      exact opening_compare hm hd0 hk_def hle heq
  have hside : ∀ z : ℂ, z ≠ 0 → ‖z‖ < ρ →
      (0 < rayFunction m z → A (G z) ∈ V ∧ 0 < H (A (G z))) ∧
      (rayFunction m z = 0 → A (G z) ∈ V ∧ H (A (G z)) = 0 ∧ 0 < fderiv ℝ H (A (G z)) 1) ∧
      (rayFunction m z < 0 → A (G z) ∈ Neg ∨ (A (G z) ∈ V ∧ H (A (G z)) < 0)) := by
    intro z hz hzρ
    obtain ⟨u'', e, hlo, hhi, hgv, -, hs, hs0⟩ := key z hz hzρ
    have hv : |z.im| < ρ := (Complex.abs_im_le_norm z).trans_lt hzρ
    rw [e]
    rcases lt_or_ge u'' (1 - a / 2) with hlt | hge
    · have hg' : u'' < g z.im := by linarith [(abs_le.1 hgv).1]
      exact ⟨fun h => absurd (hs.1 h) hg'.not_gt, fun h => absurd (hs0.1 h) hg'.ne,
        fun _ => Or.inl (hεN _ ⟨by simp only; linarith, hlt.le⟩ (by simp only; linarith))⟩
    · obtain ⟨hV', hpos, hH1, hH0⟩ := hbox u'' z.im
        (abs_lt.2 ⟨by linarith, by linarith⟩) (by linarith)
      refine ⟨fun h => ⟨hV', hH1.2 (hs.1 h)⟩, fun h => ⟨hV', hH0.2 (hs0.1 h), hpos⟩,
        fun h => Or.inr ⟨hV', ?_⟩⟩
      rcases lt_trichotomy (H ⟨u'', z.im⟩) 0 with h' | h' | h'
      · exact h'
      · exact absurd (hs0.2 (hH0.1 h')) h.ne
      · exact absurd (hs.2 (hH1.1 h')) h.not_gt
  have hqd : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℝ q (G z) := fun z hz =>
    (hqs _ (hG1 z hz)).1.differentiableAt (by simp)
  have hpd : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℝ p z := fun z hz =>
    (hps z hz).1.differentiableAt (by simp)
  have hfd : ∀ z : ℂ, z ≠ 0 → fderiv ℝ (A ∘ G) z = (fderiv ℝ A (G z)).comp (fderiv ℝ G z) :=
    fun z hz => fderiv_comp z (hasFDerivAt_shear (hqd z hz)).differentiableAt
      (hasFDerivAt_shear (hpd z hz)).differentiableAt
  have htend : Tendsto (A ∘ G) (𝓝[{z | z ≠ 0 ∧ rayFunction m z = 0}] 0) (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun z : ℂ => (Λ + 1) * ‖z‖)
      (Eventually.of_forall fun z => norm_nonneg _) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hρ)] with z hz hzb
      obtain ⟨u'', e, -, -, -, hb, -, hs0⟩ := key z hz.1 (mem_ball_zero_iff.1 hzb)
      rw [Function.comp_apply, e]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
      rw [hs0.1 hz.2]
      nlinarith [Complex.abs_im_le_norm z, abs_nonneg z.im]
    · exact Tendsto.mono_left ((continuous_const.mul continuous_norm).tendsto' _ _ (by simp))
        nhdsWithin_le_nhds
  have haxis : ∀ z : ℂ, z ≠ 0 → fderiv ℝ (A ∘ G) z 1 =
      (((1 + fderiv ℝ p z 1) * (1 + fderiv ℝ q (G z) 1) : ℝ) : ℂ) := fun z hz => by
    rw [hfd z hz, ContinuousLinearMap.comp_apply, show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp,
      fderiv_shear_ofReal (hpd z hz), fderiv_shear_ofReal (hqd z hz), one_mul, Complex.ofReal_one]
  refine ⟨ρ, hρ, A ∘ G, fun z hz => ?_, fun z hz => ?_, hAb.comp hpb, fun z hs => ?_,
    fun z => by simp [A, G], fun z hz hr h => (hside z hz hr).1 h, fun z hz hr h => ?_,
    fun z hz hr h => (hside z hz hr).2.2 h,
    fun z hz => ⟨_, mul_pos (hps z hz).2 (hqs _ (hG1 z hz)).2, haxis z hz⟩, htend⟩
  · exact (contDiffAt_shear (hqs _ (hG1 z hz)).1).comp z (contDiffAt_shear (hps z hz).1)
  · rw [hfd z hz]
    exact (bijective_fderiv_shear (hqd z hz) (hqs _ (hG1 z hz)).2).comp
      (bijective_fderiv_shear (hpd z hz) (hps z hz).2)
  · have e : G z = z := shear_of_eq_zero (not_not.1 fun h => hs (hpsupp z h))
    show A (G z) = z
    rw [e]
    refine shear_of_eq_zero (not_not.1 fun h => hs ?_)
    obtain ⟨-, hre, him⟩ := hqsupp z h
    obtain ⟨hl, hr⟩ := abs_lt.1 hre
    exact ⟨by linarith, by linarith, by nlinarith⟩
  · obtain ⟨hV', hH0, hpos⟩ := (hside z hz hr).2.1 h
    refine ⟨hV', hH0, ?_⟩
    rw [haxis z hz,
      show ∀ t : ℝ, ((t : ℝ) : ℂ) = t • (1 : ℂ) from fun t => by rw [Complex.real_smul, mul_one],
      map_smul, smul_eq_mul]
    exact mul_pos (mul_pos (hps z hz).2 (hqs _ (hG1 z hz)).2) hpos

end Canon.SlitPush

end

import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.RoundLoop
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.TangentChart

/-!
# Loops which are radial graphs over a circle

In a puncture chart a loop which is a radial graph over the image of a circle under an invertible
linear map is isotopic to a round loop. In particular the round loops of two puncture charts at
one point are isotopic.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function Filter Topology Metric TopologicalSpace

namespace Canon.Skein

open SimpleClosedCurve (unitCircle)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The velocity of the unit circle. -/
lemma hasDerivAt_unitCircle (t : ℝ) :
    HasDerivAt (fun u => unitCircle u) (unitCircle t * ((2 * Real.pi : ℂ) * Complex.I)) t := by
  have h : HasDerivAt (fun u : ℝ => (2 * Real.pi : ℂ) * u * Complex.I)
      ((2 * Real.pi : ℂ) * Complex.I) t := by
    simpa using ((hasDerivAt_id t).ofReal_comp.const_mul (2 * Real.pi : ℂ)).mul_const Complex.I
  exact h.cexp

/-- Equal positive multiples of points of the unit circle have parameters differing by an
integer. -/
lemma exists_eq_add_of_smul_unitCircle_eq {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a • unitCircle s = b • unitCircle t) : ∃ n : ℤ, t = s + n := by
  have h1 := congrArg (‖·‖) h
  simp only [norm_smul, norm_unitCircle, mul_one, Real.norm_of_nonneg ha.le,
    Real.norm_of_nonneg hb.le] at h1
  rw [h1] at h
  exact unitCircle.injective_mod s t (smul_right_injective ℂ hb.ne' h)

/-- A radial graph over the circle has a velocity off the radial direction. -/
lemma deriv_smul_unitCircle_ne_zero {k : ℝ → ℝ} {t : ℝ} (hk : DifferentiableAt ℝ k t)
    (h0 : k t ≠ 0) : deriv (fun u => k u • unitCircle u) t ≠ 0 := by
  intro hd
  have h : HasDerivAt (fun u => k u • unitCircle u) _ t :=
    hk.hasDerivAt.smul (hasDerivAt_unitCircle t)
  rw [h.deriv, Complex.real_smul, Complex.real_smul] at hd
  have hu : unitCircle t ≠ 0 := fun h0 => by simpa [h0] using norm_unitCircle t
  have h2 : unitCircle t * (((deriv k t : ℝ) : ℂ) + (2 * Real.pi * k t : ℝ) * Complex.I) = 0 := by
    push_cast
    linear_combination hd
  have := congrArg Complex.im ((mul_eq_zero.1 h2).resolve_left hu)
  simp [h0, Real.pi_ne_zero] at this

namespace IsPunctureChart

variable {U : Opens S} {e : ℂ → S} {v : S} (h : IsPunctureChart I U e v)

include h in
/-- A closed curve in the plane off the origin, injective up to its period and immersed, gives a
simple closed curve in `U`. -/
lemma exists_simpleClosedCurve {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (hper : Periodic z 1)
    (hne : ∀ t, z t ≠ 0) (hinj : ∀ s t, z s = z t → ∃ n : ℤ, t = s + n)
    (hd : ∀ t, deriv z t ≠ 0) :
    ∃ γ : SimpleClosedCurve I U, ∀ t, (γ t : S) = e (z t) := by
  have hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun u => (⟨e (z u), h.mem_of_ne_zero (hne u)⟩ : U) :=
    (ContMDiff.subtypeVal_comp_iff U _).1 (h.contMDiff.comp hz.contMDiff)
  refine ⟨⟨fun t => ⟨e (z t), h.mem_of_ne_zero (hne t)⟩, hsm,
    fun t => Subtype.ext (congrArg e (hper t)),
    fun s t hst => hinj s t (h.isOpenEmbedding.injective (congrArg Subtype.val hst)),
    fun t h0 => ?_⟩, fun t => rfl⟩
  have h1 : mfderiv 𝓘(ℝ, ℝ) I (fun u => e (z u)) t (1 : ℝ) = 0 := by
    rw [show (fun u => e (z u)) = Subtype.val ∘
        fun u => (⟨e (z u), h.mem_of_ne_zero (hne u)⟩ : U) from rfl,
      mfderiv_comp t ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        (hsm.mdifferentiableAt (by simp))]
    exact (congrArg (fun w => mfderiv I I (Subtype.val : U → S) _ w) h0).trans
      (ContinuousLinearMap.map_zero _)
  rw [show (fun u => e (z u)) = e ∘ z from rfl, mfderiv_comp t
    (h.contMDiff.mdifferentiableAt (by simp))
    (hz.differentiable (by simp) t).mdifferentiableAt, mfderiv_eq_fderiv] at h1
  have h2 : fderiv ℝ z t (1 : ℝ) = 0 :=
    h.injective_mfderiv _ (h1.trans (ContinuousLinearMap.map_zero _).symm)
  exact hd t (by rwa [fderiv_apply_one_eq_deriv] at h2)

include h in
/-- A radial graph over the image of the unit circle under an invertible linear map gives a curve
isotopic to a round loop. -/
theorem exists_radialLoop (B : ℂ ≃L[ℝ] ℂ) {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
    (hper : Periodic k 1) (hpos : ∀ t, 0 < k t) {r : ℝ} (hr : 0 < r) :
    ∃ γ : SimpleClosedCurve I U,
      (∀ t, (γ t : S) = e (B (k t • unitCircle t))) ∧ γ.IsIsotopic (h.loop hr) := by
  have hu : ContDiff ℝ ∞ fun t => unitCircle t := unitCircle.contMDiff_toFun.contDiff
  have hBu : ∀ t, 0 < ‖B (unitCircle t)‖ := fun t => norm_pos_iff.2 fun h0 => by
    simpa [(map_eq_zero_iff B B.injective).1 h0] using norm_unitCircle t
  set K : ℝ → ℝ → ℝ := fun s t => (1 - Real.smoothTransition s) * k t +
    Real.smoothTransition s * (r / ‖B (unitCircle t)‖) with hK
  have hKpos : ∀ s t, 0 < K s t := fun s t => by
    have hq := div_pos hr (hBu t)
    rcases eq_or_lt_of_le (Real.smoothTransition.le_one s) with h1 | h1
    · simp [hK, h1, hq]
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h1) (hpos t))
        (mul_nonneg (Real.smoothTransition.nonneg s) hq.le)
  have hnorm : ContDiff ℝ ∞ fun t => ‖B (unitCircle t)‖ :=
    (B.contDiff.comp hu).norm ℝ fun t => norm_pos_iff.1 (hBu t)
  have hKsm : ContDiff ℝ ∞ fun p : ℝ × ℝ => K p.1 p.2 :=
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
      (hk.comp contDiff_snd)).add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        (contDiff_const.div (hnorm.comp contDiff_snd) fun p => (hBu p.2).ne'))
  have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ => B (K p.1 p.2 • unitCircle p.2) :=
    B.contDiff.comp (hKsm.smul (hu.comp contDiff_snd))
  have hcurve : ∀ s, ∃ γ : SimpleClosedCurve I U,
      ∀ t, (γ t : S) = e (B (K s t • unitCircle t)) := fun s => by
    have hzs : ContDiff ℝ ∞ fun t => K s t • unitCircle t :=
      (hKsm.comp (contDiff_const.prodMk contDiff_id)).smul hu
    refine h.exists_simpleClosedCurve (z := fun t => B (K s t • unitCircle t))
      (B.contDiff.comp hzs) (fun t => ?_) (fun t => ?_) (fun a b hab => ?_) (fun t hd => ?_)
    · have hp : unitCircle (t + 1) = unitCircle t := unitCircle.periodic t
      simp only [hK, hper t, hp]
    · exact (map_ne_zero_iff B B.injective).2 (smul_unitCircle_ne_zero (hKpos s t) t)
    · exact exists_eq_add_of_smul_unitCircle_eq (hKpos s a) (hKpos s b) (B.injective hab)
    · have hdz : DifferentiableAt ℝ (fun t => K s t • unitCircle t) t :=
        hzs.differentiable (by simp) t
      have hBd : HasDerivAt (fun u => B (K s u • unitCircle u)) _ t :=
        (B.hasFDerivAt).comp_hasDerivAt t hdz.hasDerivAt
      rw [hBd.deriv] at hd
      exact deriv_smul_unitCircle_ne_zero
        ((hKsm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t)
        (hKpos s t).ne' ((map_eq_zero_iff B B.injective).1 hd)
  choose Φ hΦ using hcurve
  refine ⟨Φ 0, fun t => by rw [hΦ]; simp [hK], Φ, ?_, rfl, ?_⟩
  · refine (ContMDiff.subtypeVal_comp_iff U _).1 ?_
    refine (ContMDiff.comp h.contMDiff (hsm.contMDiff.comp
      (contMDiff_fst.prodMk_space contMDiff_snd))).congr fun p => ?_
    exact hΦ p.1 p.2
  · have hK1 : ∀ t, K 1 t = r / ‖B (unitCircle t)‖ := fun t => by simp [hK]
    apply Subtype.val_injective.image_injective
    rw [image_range_loop]
    ext x
    constructor
    · rintro ⟨-, ⟨t, rfl⟩, rfl⟩
      refine ⟨B (K 1 t • unitCircle t), ?_, (hΦ 1 t).symm⟩
      rw [mem_sphere_zero_iff_norm, map_smul, norm_smul, hK1,
        Real.norm_of_nonneg (div_pos hr (hBu t)).le, div_mul_cancel₀ _ (hBu t).ne']
    · rintro ⟨w, hw, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hw
      have hw0 : B.symm w ≠ 0 := fun h0 => by
        have := congrArg B h0
        rw [B.apply_symm_apply, map_zero] at this
        rw [this, norm_zero] at hw
        exact hr.ne hw
      obtain ⟨t, ht⟩ := exists_unitCircle_eq (w := ‖B.symm w‖⁻¹ • B.symm w)
        (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)])
      refine ⟨Φ 1 t, ⟨t, rfl⟩, (hΦ 1 t).trans (congrArg e ?_)⟩
      rw [hK1, map_smul, ht, map_smul, B.apply_symm_apply, norm_smul, norm_inv, norm_norm, hw,
        smul_smul]
      have h0 := norm_ne_zero_iff.2 hw0
      rw [show r / (‖B.symm w‖⁻¹ * r) * ‖B.symm w‖⁻¹ = 1 by field_simp, one_smul]

variable [FiniteDimensional ℝ E] {e' : ℂ → S}

include h in
/-- The round loops of two puncture charts at one point are isotopic, when the radius of the
first is small. -/
theorem exists_loop_isIsotopic_loop (hE : Module.finrank ℝ E = 2)
    (h' : IsPunctureChart I U e' v) :
    ∃ (r : ℝ) (hr : 0 < r) (γ : SimpleClosedCurve I U),
      (h.loop hr).IsIsotopic γ ∧ γ.IsIsotopic (h'.loop one_pos) := by
  set g : ℂ → ℂ := fun z => invFun e' (e z) with hg
  obtain ⟨T, hT, h0T, hTsub⟩ : ∃ T : Set ℂ, IsOpen T ∧ 0 ∈ T ∧ T ⊆ e ⁻¹' range e' :=
    ⟨_, h'.isOpenEmbedding.isOpen_range.preimage h.contMDiff.continuous,
      ⟨0, h'.apply_zero.trans h.apply_zero.symm⟩, subset_rfl⟩
  have heg : ∀ z ∈ T, e' (g z) = e z := fun z hz => invFun_eq (hTsub hz)
  have hgs : ContDiffOn ℝ ∞ g T := fun z hz => by
    have hi := contMDiffAt_invFun h'.contMDiff h'.isOpenEmbedding
      (h'.toIsPlaneChartAt.bijective_mfderiv hE (g z))
    rw [heg z hz] at hi
    exact (contMDiffAt_iff_contDiffAt.1 (hi.comp z (h.contMDiff z))).contDiffWithinAt
  have hg0 : g 0 = 0 := h'.isOpenEmbedding.injective (by
    rw [heg 0 h0T, h.apply_zero, h'.apply_zero])
  have hga : ContDiffAt ℝ ∞ g 0 := hgs.contDiffAt (hT.mem_nhds h0T)
  have hBi : Injective (fderiv ℝ g 0) := by
    have he : e =ᶠ[𝓝 0] e' ∘ g := by
      filter_upwards [hT.mem_nhds h0T] with z hz
      exact (heg z hz).symm
    have hinj := h.injective_mfderiv 0
    rw [he.mfderiv_eq, mfderiv_comp 0 (h'.contMDiff.mdifferentiableAt (by simp))
      (hga.differentiableAt (by simp)).mdifferentiableAt, mfderiv_eq_fderiv] at hinj
    exact Injective.of_comp hinj
  let B : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (fderiv ℝ g 0).toLinearMap
    ⟨hBi, (LinearMap.injective_iff_surjective (f := (fderiv ℝ g 0).toLinearMap)).1 hBi⟩
    ).toContinuousLinearEquiv
  have hB : ∀ x, B x = fderiv ℝ g 0 x := fun x => rfl
  obtain ⟨C, hC, hCB⟩ : ∃ C : ℝ, 0 < C ∧ ∀ x, C * ‖x‖ ≤ ‖B x‖ := by
    refine ⟨(‖(B.symm : ℂ →L[ℝ] ℂ)‖ + 1)⁻¹, by positivity, fun x => ?_⟩
    rw [inv_mul_le_iff₀ (by positivity)]
    have := (B.symm : ℂ →L[ℝ] ℂ).le_opNorm (B x)
    simp only [ContinuousLinearEquiv.coe_coe, B.symm_apply_apply] at this
    nlinarith [norm_nonneg (B x)]
  have hlip' : ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)),
      ‖g p.1 - g p.2 - fderiv ℝ g 0 (p.1 - p.2)‖ ≤ C / 2 * ‖p.1 - p.2‖ :=
    (hga.hasStrictFDerivAt (by simp)).isLittleO.def (half_pos hC)
  obtain ⟨r₂, hr₂, hball⟩ := Metric.eventually_nhds_iff.1 hlip'
  have hder : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ T ∧ ‖fderiv ℝ g z - fderiv ℝ g 0‖ < C / 2 := by
    refine (hT.eventually_mem h0T).and ?_
    have hc : ContinuousAt (fderiv ℝ g) 0 :=
      (hga.fderiv_right (m := ∞) (by simp)).continuousAt
    simpa [dist_eq_norm] using hc.eventually_mem (ball_mem_nhds _ (half_pos hC))
  obtain ⟨r₃, hr₃, hball'⟩ := Metric.eventually_nhds_iff.1 hder
  set r := min r₂ r₃ / 2 with hr'
  have hr : 0 < r := half_pos (lt_min hr₂ hr₃)
  have hrlt : r < r₂ ∧ r < r₃ :=
    ⟨by linarith [min_le_left r₂ r₃], by linarith [min_le_right r₂ r₃]⟩
  set c : ℝ → ℂ := fun t => r • unitCircle t with hc
  have hcn : ∀ t, ‖c t‖ = r := fun t => by
    simp [hc, norm_unitCircle, abs_of_pos hr]
  have hcT : ∀ t, c t ∈ T := fun t => (hball' (by rw [dist_zero_right, hcn]; exact hrlt.2)).1
  have hcs : ContDiff ℝ ∞ c :=
    (contDiff_const_smul r).comp unitCircle.contMDiff_toFun.contDiff
  set τ := Real.smoothTransition with hτ
  -- from the transition to its linear part
  let M : ℝ → ℂ → ℂ := fun s z => g z + τ s • (fderiv ℝ g 0 z - g z)
  have hkey : ∀ s a b : ℂ, ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 → ‖s - fderiv ℝ g 0 (a - b)‖ ≤
      C / 2 * ‖a - b‖ → s + σ • (fderiv ℝ g 0 (a - b) - s) = 0 → a = b := by
    intro s a b σ hσ hσ' hle heq
    have h1 : fderiv ℝ g 0 (a - b) = (1 - σ) • (fderiv ℝ g 0 (a - b) - s) := by
      rw [sub_smul, one_smul]; linear_combination (norm := module) heq
    have h2 := congrArg (‖·‖) h1
    simp only [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hσ'), norm_sub_rev _ s] at h2
    have h3 : ‖s - fderiv ℝ g 0 (a - b)‖ * (1 - σ) ≤ C / 2 * ‖a - b‖ :=
      (mul_le_of_le_one_right (norm_nonneg _) (by linarith)).trans hle
    have h4 := hCB (a - b)
    rw [hB] at h4
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (a - b)]))
  have hcurve : ∀ s, ∃ γ : SimpleClosedCurve I U, ∀ t, (γ t : S) = e' (M s (c t)) := fun s => by
    have hMs : ContDiff ℝ ∞ fun t => M s (c t) := contDiff_iff_contDiffAt.2 fun t => by
      have h1 := (hgs.contDiffAt (hT.mem_nhds (hcT t))).comp t hcs.contDiffAt
      exact h1.add (((((fderiv ℝ g 0).contDiff.comp hcs).contDiffAt).sub h1).const_smul (τ s))
    have hz : ∀ a b : ℂ, ‖a‖ ≤ r → ‖b‖ ≤ r → M s a = M s b → a = b := fun a b ha hb hab => by
      refine hkey (g a - g b) a b (τ s) (Real.smoothTransition.nonneg s)
        (Real.smoothTransition.le_one s) (hball (y := (a, b)) ?_) ?_
      · rw [Prod.dist_eq, max_lt_iff]
        exact ⟨by simpa using lt_of_le_of_lt ha hrlt.1, by simpa using lt_of_le_of_lt hb hrlt.1⟩
      · simp only [M] at hab
        rw [map_sub]
        linear_combination (norm := module) hab
    refine h'.exists_simpleClosedCurve (z := fun t => M s (c t)) hMs (fun t => ?_) (fun t h0 => ?_)
      (fun a b hab => ?_) fun t hd => ?_
    · show M s (c (t + 1)) = M s (c t)
      rw [show c (t + 1) = c t from congrArg (r • ·) (unitCircle.periodic t)]
    · have := hz (c t) 0 (hcn t).le (by simpa using hr.le) (h0.trans (by simp [M, hg0]))
      simpa [this, hr.ne] using hcn t
    · exact exists_eq_add_of_smul_unitCircle_eq hr hr (hz _ _ (hcn a).le (hcn b).le hab)
    · have hct : HasDerivAt c (r • (unitCircle t * ((2 * Real.pi : ℂ) * Complex.I))) t :=
        (hasDerivAt_unitCircle t).const_smul r
      set w := r • (unitCircle t * ((2 * Real.pi : ℂ) * Complex.I)) with hw
      have hgd : HasDerivAt (fun t => g (c t)) (fderiv ℝ g (c t) w) t :=
        ((hgs.contDiffAt (hT.mem_nhds (hcT t))).differentiableAt (by simp)).hasFDerivAt
          |>.comp_hasDerivAt t hct
      have hMd : HasDerivAt (fun t => M s (c t))
          (fderiv ℝ g (c t) w + τ s • (fderiv ℝ g 0 w - fderiv ℝ g (c t) w)) t :=
        hgd.add ((((fderiv ℝ g 0).hasFDerivAt.comp_hasDerivAt t hct).sub hgd).const_smul (τ s))
      rw [hMd.deriv] at hd
      have hw0 : w = 0 := by
        refine hkey (fderiv ℝ g (c t) w) w 0 (τ s) (Real.smoothTransition.nonneg s)
          (Real.smoothTransition.le_one s) ?_ (by simpa using hd)
        have hop := (fderiv ℝ g (c t) - fderiv ℝ g 0).le_opNorm w
        have hlt := (hball' (y := c t) (by rw [dist_zero_right, hcn]; exact hrlt.2)).2
        simp only [sub_zero]
        exact hop.trans (mul_le_mul_of_nonneg_right hlt.le (norm_nonneg w))
      have hn := congrArg (‖·‖) hw0
      simp [hw, norm_unitCircle, hr.ne', Real.pi_ne_zero] at hn
  choose Φ hΦ using hcurve
  obtain ⟨γ, hγ, hγiso⟩ := h'.exists_radialLoop B contDiff_const (fun _ => rfl) (fun _ => hr)
      one_pos
    (k := fun _ => r)
  refine ⟨r, hr, γ, ⟨Φ, ?_, funext fun t => Subtype.ext ?_, ?_⟩, hγiso⟩
  · refine (ContMDiff.subtypeVal_comp_iff U _).1 ?_
    have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ => M p.1 (c p.2) := contDiff_iff_contDiffAt.2 fun p => by
      have h1 := (hgs.contDiffAt (hT.mem_nhds (hcT p.2))).comp p
        (hcs.comp contDiff_snd).contDiffAt
      exact h1.add (((Real.smoothTransition.contDiff.comp contDiff_fst).contDiffAt).smul
        ((((fderiv ℝ g 0).contDiff.comp (hcs.comp contDiff_snd)).contDiffAt).sub h1))
    exact (h'.contMDiff.comp (hsm.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd))).congr
      fun p => hΦ p.1 p.2
  · show (Φ 0 t : S) = h.loop hr t
    rw [hΦ, loop_apply, ← heg _ (hcT t)]
    simp [M, hτ, hc]
  · refine congrArg Set.range (funext fun t => Subtype.ext ?_)
    show (Φ 1 t : S) = γ t
    rw [hΦ, hγ]
    simp [M, hτ, hc, hB]

end IsPunctureChart

end Canon.Skein

end

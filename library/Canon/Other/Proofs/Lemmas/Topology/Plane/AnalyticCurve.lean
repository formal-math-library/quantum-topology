import Canon.Other.Proofs.Lemmas.Topology.Plane.SmoothStraightening
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The conformal map inside an analytic Jordan curve

The Riemann map of the inside of an analytic Jordan curve, given by an entire function of period
one on the real axis, is near each point of the closed disc a holomorphic map with non-zero
derivative: reflection in the curve continues it across the circle.
-/

noncomputable section

open Complex Set Filter Metric Function
open scoped Topology ContDiff

namespace Canon

/-- A map of the line of period one, injective up to periods, as a map of the circle. -/
lemma exists_circle_parametrisation {γ : ℝ → ℂ} (hc : Continuous γ) (hp : Periodic γ 1)
    (hinj : ∀ s t, γ s = γ t → ∃ n : ℤ, t = s + n) :
    ∃ η : Circle → ℂ, Continuous η ∧ Injective η ∧ range η = range γ := by
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  have hcont : Continuous (hp.lift : AddCircle (1 : ℝ) → ℂ) :=
    continuous_quot_lift _ hc
  refine ⟨hp.lift ∘ e.symm, hcont.comp e.symm.continuous, ?_, ?_⟩
  · refine Injective.comp ?_ e.symm.injective
    intro u v huv
    induction u using QuotientAddGroup.induction_on with
    | _ s =>
    induction v using QuotientAddGroup.induction_on with
    | _ t =>
    obtain ⟨n, rfl⟩ := hinj s t huv
    exact QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨n, by simp⟩)
  · rw [range_comp, e.symm.surjective.range_eq, image_univ]
    ext z
    exact ⟨fun ⟨u, hu⟩ => by
      induction u using QuotientAddGroup.induction_on with | _ s => exact ⟨s, hu⟩,
      fun ⟨s, hs⟩ => ⟨(s : AddCircle (1 : ℝ)), hs⟩⟩

/-- An open connected set which misses the frontier of another lies inside it or outside it. -/
lemma subset_or_disjoint_closure {X : Type*} [TopologicalSpace X] {S U : Set X}
    (hS : IsPreconnected S) (hU : IsOpen U) (h : Disjoint S (frontier U)) :
    S ⊆ U ∨ Disjoint S (closure U) := by
  refine (hS.subset_or_subset hU isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) fun x hx => ?_).imp_right
      fun h' => disjoint_left.2 fun x hx hx' => h' hx hx'
  by_cases hcl : x ∈ closure U
  · exact .inl (by_contra fun hxU => disjoint_left.1 h hx (hU.frontier_eq ▸ ⟨hcl, hxU⟩))
  · exact .inr hcl

variable {c : ℂ → ℂ}

/-- The Riemann map of the inside of an analytic Jordan curve is, near every point of the closed
disc, a holomorphic map with non-zero derivative. -/
theorem exists_conformal_of_analytic (hc : Differentiable ℂ c) (hper : ∀ t : ℝ, c (t + 1) = c t)
    (hinj : ∀ s t : ℝ, c s = c t → ∃ n : ℤ, t = s + n) (hd : ∀ t : ℝ, deriv c t ≠ 0) :
    ∃ (F g : ℂ → ℂ) (U : Set ℂ), DifferentiableOn ℂ F (ball 0 1) ∧ MapsTo F (ball 0 1) U ∧
      IsOpen U ∧ DifferentiableOn ℂ g U ∧ MapsTo g U (ball 0 1) ∧ InvOn g F (ball 0 1) U ∧
      ContinuousOn F (closedBall 0 1) ∧ InjOn F (closedBall 0 1) ∧
      F '' sphere 0 1 = range (fun t : ℝ => c t) ∧
      ∀ ζ ∈ closedBall (0 : ℂ) 1, ∃ L : ℂ → ℂ, ContDiffAt ℂ ∞ L ζ ∧ deriv L ζ ≠ 0 ∧
        L =ᶠ[𝓝[closedBall 0 1] ζ] F := by
  have hcR : Continuous fun t : ℝ => c t := hc.continuous.comp continuous_ofReal
  have hpR : Periodic (fun t : ℝ => c t) 1 := fun t => by simpa using hper t
  obtain ⟨η, hη, hηinj, hηr⟩ := exists_circle_parametrisation hcR hpR hinj
  obtain ⟨F₀, hF₀c, -, -, hUo, hUb, hUcc, hfr₀⟩ := exists_jordan_disc hη hηinj
  set U := F₀ '' ball 0 1
  have hJ : IsJordanDomain U :=
    { isOpen := hUo
      isConnected := (isConnected_ball one_pos).image _ (hF₀c.mono ball_subset_closedBall)
      isBounded := hUb
      hasLogOn := fun f hf h0 =>
        hasLogOn_of_isPreconnected_compl hUo hUb hUcc hf.continuousOn h0
      exists_curve := ⟨η, hη, hηinj, hfr₀⟩ }
  obtain ⟨F, hFc, hFi, hFd, ⟨g, hg, hgm, hinv⟩, hFU, hFS, hFcl⟩ := hJ.exists_conformal_closedBall
  have hfr : frontier U = range fun t : ℝ => c t := hfr₀.trans hηr
  refine ⟨F, g, U, hFd, fun z hz => hFU ▸ mem_image_of_mem F hz, hUo, hg, hgm, hinv, hFc, hFi,
    hFS.trans hfr, fun ζ hζ => ?_⟩
  rcases (mem_closedBall_zero_iff.1 hζ).lt_or_eq with hlt | hζ1
  · have hζb : ζ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hlt
    refine ⟨F, (hFd.analyticAt (isOpen_ball.mem_nhds hζb)).contDiffAt, fun h0 => ?_, .rfl⟩
    have h1 := ((hg.differentiableAt (hUo.mem_nhds (hFU ▸ mem_image_of_mem F hζb))).hasDerivAt.comp
      ζ (hFd.differentiableAt (isOpen_ball.mem_nhds hζb)).hasDerivAt).unique
        ((hasDerivAt_id ζ).congr_of_eventuallyEq (eventually_of_mem (isOpen_ball.mem_nhds hζb)
          fun y hy => hinv.1 hy))
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  -- a point of the circle
  obtain ⟨x, hx⟩ : F ζ ∈ range fun t : ℝ => c t :=
    hfr ▸ hFS ▸ mem_image_of_mem F (mem_sphere_zero_iff_norm.2 hζ1)
  -- near `x` only real points go to the curve
  obtain ⟨δ, hδ, hreal, hcinj⟩ : ∃ δ > 0,
      (∀ z ∈ ball (x : ℂ) δ, c z ∈ frontier U → z.im = 0) ∧ InjOn c (ball (x : ℂ) δ) := by
    set A : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ (hd x))
    have hAd : HasStrictFDerivAt c (A : ℂ →L[ℂ] ℂ) (x : ℂ) :=
      ((hc.analyticAt _).contDiffAt (n := ∞)).hasStrictFDerivAt'
        ((hc _).hasDerivAt.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [A]))
        (by simp)
    obtain ⟨δ₁, hδ₁, hinj₁⟩ := Metric.eventually_nhds_iff_ball.1 hAd.eventually_left_inverse
    have hinj₁' : InjOn c (ball (x : ℂ) δ₁) := fun a ha b hb hab => by
      rw [← hinj₁ a ha, ← hinj₁ b hb, hab]
    set K := {t : ℝ | t ∈ Icc (x - 1 / 2) (x + 1 / 2) ∧ δ₁ ≤ |t - x|}
    have hK : IsCompact K := isCompact_Icc.inter_right
      (isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
    have hKne : c x ∉ (fun t : ℝ => c t) '' K := by
      rintro ⟨t, ⟨ht, hδt⟩, he⟩
      obtain ⟨n, hn⟩ := hinj x t he.symm
      have hn0 : n = 0 := by
        have h1 : |(n : ℝ)| ≤ 1 / 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have h2 : ((|n| : ℤ) : ℝ) < (1 : ℤ) := by push_cast; linarith
        exact Int.abs_lt_one_iff.1 (Int.cast_lt.1 h2)
      rw [hn, hn0] at hδt
      simp at hδt
      linarith
    have hev : ∀ᶠ z in 𝓝 (x : ℂ), c z ∉ (fun t : ℝ => c t) '' K :=
      hc.continuous.continuousAt.eventually_mem
        ((hK.image hcR).isClosed.isOpen_compl.mem_nhds hKne)
    obtain ⟨δ₂, hδ₂, hout⟩ := Metric.eventually_nhds_iff_ball.1 hev
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz hzc => ?_,
      hinj₁'.mono (ball_subset_ball (min_le_left _ _))⟩
    obtain ⟨t, ht⟩ := hfr ▸ hzc
    set n := round (t - x)
    have hn : c ((t - n : ℝ) : ℂ) = c z := by
      rw [← ht]
      simpa using hpR.sub_int_mul_eq n (x := t)
    have hn2 : |(t - n : ℝ) - x| ≤ 1 / 2 := by
      rw [sub_sub, add_comm (n : ℝ) x, ← sub_sub]
      exact abs_sub_round _
    have hlt : |(t - n : ℝ) - x| < δ₁ := by
      by_contra hge
      exact hout z (ball_subset_ball (min_le_right _ _) hz) ⟨t - n,
        ⟨⟨by linarith [(abs_le.1 hn2).1], by linarith [(abs_le.1 hn2).2]⟩, not_lt.1 hge⟩, hn⟩
    have hmem : ((t - n : ℝ) : ℂ) ∈ ball (x : ℂ) δ₁ := by
      rw [mem_ball, Complex.dist_eq, ← ofReal_sub, norm_real, Real.norm_eq_abs]
      exact hlt
    rw [← hinj₁' hmem (ball_subset_ball (min_le_left _ _) hz) hn]
    simp
  -- one side goes inside: after a half turn about `x`, the upper one
  have hxU : c x ∈ frontier U := hfr ▸ mem_range_self x
  obtain ⟨σ, hσ, hup⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ z ∈ ball (x : ℂ) δ, 0 < σ * z.im → c z ∈ U := by
    have hside : ∀ σ : ℝ, σ ≠ 0 →
        (∀ z ∈ ball (x : ℂ) δ, 0 < σ * z.im → c z ∈ U) ∨
          ∀ z ∈ ball (x : ℂ) δ, 0 < σ * z.im → c z ∉ closure U := fun σ hσ => by
      set H := ball (x : ℂ) δ ∩ {z | 0 < σ * z.im}
      have hconv : Convex ℝ H :=
        (convex_ball _ _).inter (convex_halfSpace_gt ((σ • Complex.imLm).isLinear) 0)
      rcases subset_or_disjoint_closure (hconv.isPreconnected.image c hc.continuous.continuousOn)
          hUo (disjoint_left.2 fun y hy hyf => by
            obtain ⟨z, ⟨hz, hzi⟩, rfl⟩ := hy
            simp [hreal z hz hyf] at hzi) with h | h
      · exact .inl fun z hz hzi => h ⟨z, ⟨hz, hzi⟩, rfl⟩
      · exact .inr fun z hz hzi hcl => disjoint_left.1 h ⟨z, ⟨hz, hzi⟩, rfl⟩ hcl
    rcases hside 1 one_ne_zero with h | h
    · exact ⟨1, .inl rfl, h⟩
    rcases hside (-1) (by norm_num) with h' | h'
    · exact ⟨-1, .inr rfl, h'⟩
    exfalso
    have hnhds : c '' ball (x : ℂ) δ ∈ 𝓝 (c x) :=
      (isOpen_image_of_continuousOn_injOn isOpen_ball hc.continuous.continuousOn hcinj).mem_nhds
        (mem_image_of_mem c (mem_ball_self hδ))
    obtain ⟨_, ⟨z, hz, rfl⟩, hzU⟩ :=
      mem_closure_iff_nhds.1 (frontier_subset_closure hxU) _ hnhds
    rcases lt_trichotomy z.im 0 with hi | hi | hi
    · exact h' z hz (by linarith) (subset_closure hzU)
    · have hzc : c z ∈ frontier U := by
        rw [show z = ((z.re : ℝ) : ℂ) from Complex.ext rfl (by simpa using hi), hfr]
        exact mem_range_self z.re
      exact (hUo.frontier_eq ▸ hzc).2 hzU
    · exact h z hz (by linarith) (subset_closure hzU)
  let v : ℂ → ℂ := fun z => c (x + σ * (z - x))
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσn : ‖(σ : ℂ)‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  have hvmem : ∀ z ∈ ball (x : ℂ) δ, (x : ℂ) + σ * (z - x) ∈ ball (x : ℂ) δ := fun z hz => by
    rw [mem_ball, Complex.dist_eq] at hz ⊢
    rwa [add_sub_cancel_left, norm_mul, hσn, one_mul]
  have hvim : ∀ z : ℂ, ((x : ℂ) + σ * (z - x)).im = σ * z.im := fun z => by simp
  have hv : Differentiable ℂ v := hc.comp (by fun_prop)
  have hvU : ∀ z ∈ ball (x : ℂ) δ, 0 < z.im → v z ∈ U := fun z hz hi => by
    refine hup _ (hvmem z hz) ?_
    rw [hvim, ← mul_assoc, hσ2, one_mul]
    exact hi
  have hvC : ∀ z : ℂ, z.im = 0 → v z ∈ frontier U := fun z hz => by
    rw [hfr]
    refine ⟨x + σ * (z.re - x), ?_⟩
    show c _ = c _
    congr 1
    apply Complex.ext <;> simp [hz]
  have hvcl : MapsTo v (ball (x : ℂ) δ ∩ {z | 0 ≤ z.im}) (closure U) := fun z hz => by
    rcases (show (0 : ℝ) ≤ z.im from hz.2).lt_or_eq with h | h
    · exact subset_closure (hvU z hz.1 h)
    · exact frontier_subset_closure (hvC z h.symm)
  set G := invFunOn F (closedBall 0 1)
  have hGm : ∀ y ∈ closure U, G y ∈ closedBall 0 1 ∧ F (G y) = y := fun y hy =>
    by
    rw [← hFcl] at hy
    exact ⟨invFunOn_mem hy, invFunOn_eq hy⟩
  have hGF : ∀ w ∈ closedBall (0 : ℂ) 1, G (F w) = w := fun w hw => hFi.leftInvOn_invFunOn hw
  have hGc : ContinuousOn G (closure U) := by
    refine continuousOn_iff_isClosed.2 fun s hs =>
      ⟨F '' (closedBall 0 1 ∩ s), (((isCompact_closedBall _ _).inter_right hs).image_of_continuousOn
        (hFc.mono inter_subset_left)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, hyU⟩
      exact ⟨⟨G y, ⟨(hGm y hyU).1, hy⟩, (hGm y hyU).2⟩, hyU⟩
    · rintro ⟨⟨w, ⟨hw, hws⟩, rfl⟩, hyU⟩
      exact ⟨show G (F w) ∈ s by rwa [hGF w hw], hyU⟩
  have hGU : ∀ y ∈ U, G y = g y := fun y hy => by
    rw [← hGF (g y) (ball_subset_closedBall (hgm hy)), hinv.2 hy]
  have hGfr : ∀ y ∈ frontier U, ‖G y‖ = 1 := fun y hy => by
    obtain ⟨w, hw, rfl⟩ := hFS.ge hy
    rw [hGF w (sphere_subset_closedBall hw), mem_sphere_zero_iff_norm.1 hw]
  have hx' : v x = F ζ := by simp [v, ← hx]
  obtain ⟨K, hK, hKx, hKd, hKl⟩ := exists_localInverse_cayley (g := v) (G := G) (x := (x : ℂ))
    (ζ := ζ) (N := ball (x : ℂ) δ) (ofReal_im x) (ball_mem_nhds _ hδ)
    (hGc.comp hv.continuous.continuousOn hvcl)
    (((hg.comp hv.differentiableOn fun z hz => hvU z hz.1 hz.2)).congr fun z hz =>
      hGU _ (hvU z hz.1 hz.2))
    (fun z hz hi => by
      rw [hGU _ (hvU z hz hi)]
      exact mem_ball_zero_iff.1 (hgm (hvU z hz hi)))
    (fun z _ hi => hGfr _ (hvC z hi)) (by rw [hx', hGF ζ hζ])
  refine ⟨v ∘ K, (((hv.analyticAt _).contDiffAt (n := ∞))).comp ζ hK, ?_, ?_⟩
  · rw [deriv_comp ζ (hv _) (hK.differentiableAt (by simp)), hKx]
    refine mul_ne_zero ?_ hKd
    have h1 : HasDerivAt v (deriv c x * σ) x := by
      have h2 : HasDerivAt (fun z : ℂ => (x : ℂ) + σ * (z - x)) (σ : ℂ) x := by
        simpa using
          (((hasDerivAt_id (x : ℂ)).sub_const (x : ℂ)).const_mul (σ : ℂ)).const_add (x : ℂ)
      exact (show HasDerivAt c (deriv c x) ((x : ℂ) + σ * ((x : ℂ) - x)) by
        simpa using (hc (x : ℂ)).hasDerivAt).comp (x : ℂ) h2
    rw [h1.deriv]
    exact mul_ne_zero (hd x) fun h => by simp [h] at hσn
  -- the continuation agrees with the map near `ζ` in the closed disc
  set A : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hKd)
  have hAd : HasStrictFDerivAt K (A : ℂ →L[ℂ] ℂ) ζ :=
    hK.hasStrictFDerivAt' ((hK.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun v => by simp [A])) (by simp)
  obtain ⟨ε, hε, hKinj⟩ := Metric.eventually_nhds_iff_ball.1 hAd.eventually_left_inverse
  have hcw : ContinuousWithinAt (fun z => G (v z)) {z | 0 ≤ z.im} (x : ℂ) :=
    ((hGc.comp hv.continuous.continuousOn hvcl) x ⟨mem_ball_self hδ, (ofReal_im x).ge⟩
      ).mono_of_mem_nhdsWithin
        (inter_mem (nhdsWithin_le_nhds (ball_mem_nhds _ hδ)) self_mem_nhdsWithin)
  have hnear : ∀ᶠ z in 𝓝[{z | 0 ≤ z.im}] (x : ℂ),
      G (v z) ∈ ball ζ ε ∧ K (G (v z)) = z ∧ z ∈ ball (x : ℂ) δ :=
    (hcw.eventually_mem (by
      show ball ζ ε ∈ 𝓝 (G (v x))
      rw [hx', hGF ζ hζ]
      exact ball_mem_nhds ζ hε)).and
      (hKl.and (nhdsWithin_le_nhds (ball_mem_nhds _ hδ)))
  obtain ⟨δ', hδ', hnear'⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 hnear)
  obtain ⟨ε', hε', hKε⟩ := Metric.eventually_nhds_iff_ball.1
    ((hK.continuousAt.eventually_mem (by rw [hKx]; exact ball_mem_nhds (x : ℂ) hδ')).and
      ((hK.of_le (m := 1) (by simp)).eventually (by simp)))
  set r := min ε ε'
  have hr : 0 < r := lt_min hε hε'
  set D := ball ζ r ∩ ball 0 1
  have hz : ∀ w ∈ D, 0 ≤ (K w).im → w = G (v (K w)) := fun w hw hi => by
    obtain ⟨h1, h2, -⟩ := hnear' _ (hKε w (ball_subset_ball (min_le_right _ _) hw.1)).1 hi
    refine (hKinj w (ball_subset_ball (min_le_left _ _) hw.1)).symm.trans ?_
    conv_lhs => rw [← h2]
    exact hKinj _ h1
  have hne : ∀ w ∈ D, (K w).im ≠ 0 := fun w hw hi => by
    have h := hGfr _ (hvC (K w) hi)
    rw [← hz w hw hi.ge] at h
    exact (mem_ball_zero_iff.1 hw.2).ne h
  have hKr : ∀ w ∈ ball ζ r, ContinuousAt K w := fun w hw =>
    (hKε w (ball_subset_ball (min_le_right _ _) hw)).2.continuousAt
  -- some point of `D`, so every one, comes from above the axis
  obtain ⟨w₀, hw₀, hw₀i⟩ : ∃ w ∈ D, 0 < (K w).im := by
    have hev : ∀ᶠ z in 𝓝[{z | 0 ≤ z.im}] (x : ℂ), G (v z) ∈ ball ζ r ∧ K (G (v z)) = z ∧
        z ∈ ball (x : ℂ) δ :=
      (hcw.eventually_mem (by
        show ball ζ r ∈ 𝓝 (G (v x))
        rw [hx', hGF ζ hζ]
        exact ball_mem_nhds ζ hr)).and (hnear.mono fun z hz => hz.2)
    obtain ⟨d, hd0, hd'⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 hev)
    set z : ℂ := x + (d / 2 : ℝ) * I with hzdef
    have hzim : 0 < z.im := by simpa [hzdef] using half_pos hd0
    obtain ⟨h1, h2, h3⟩ := hd' z (by
      rw [mem_ball, Complex.dist_eq, hzdef, add_sub_cancel_left, norm_mul, norm_I, mul_one,
        norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hd0)]
      exact half_lt_self hd0) hzim.le
    exact ⟨G (v z), ⟨h1, by rw [hGU _ (hvU z h3 hzim)]; exact hgm (hvU z h3 hzim)⟩, by rwa [h2]⟩
  have hpos : ∀ w ∈ D, 0 < (K w).im := fun w hw => by
    by_contra hle
    obtain ⟨u, hu, hu0⟩ := (((convex_ball ζ r).inter (convex_ball 0 1)).isPreconnected.image
      (fun w => (K w).im) fun y hy => (continuous_im.continuousAt.comp
        (hKr y hy.1)).continuousWithinAt).Icc_subset (mem_image_of_mem _ hw)
          (mem_image_of_mem _ hw₀) ⟨not_lt.1 hle, hw₀i.le⟩
    exact hne u hu hu0
  have heq : EqOn (v ∘ K) F D := fun w hw => by
    obtain ⟨-, -, h3⟩ := hnear' _ (hKε w (ball_subset_ball (min_le_right _ _) hw.1)).1
      (hpos w hw).le
    have h := (hGm _ (hvcl ⟨h3, (hpos w hw).le⟩)).2
    rw [← hz w hw (hpos w hw).le] at h
    exact h.symm
  have hsub : ball ζ r ∩ closedBall 0 1 ⊆ closure D := by
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact isOpen_ball.inter_closure
  exact (heq.of_subset_closure (fun w hw => (hv.continuous.continuousAt.comp
    (hKr w hw.1)).continuousWithinAt) (hFc.mono inter_subset_right)
      (inter_subset_inter_right _ ball_subset_closedBall) hsub).eventuallyEq_of_mem
    (inter_mem (nhdsWithin_le_nhds (ball_mem_nhds ζ hr)) self_mem_nhdsWithin)

end Canon

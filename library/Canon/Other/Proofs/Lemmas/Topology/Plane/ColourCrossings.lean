import Canon.Other.Proofs.Lemmas.Topology.Plane.CrossedBand

/-!
# Jordan curves that change colour where they meet a curve

Let two closed colours of the plane meet in a closed set `C` which near its points on a Jordan
curve is an arc. Where the curve changes colour the arc crosses it, since otherwise a thin sector
on one side of the curve would have one colour. So the curve has a band that `C` meets straight.

## Main results

* `Canon.exists_crossedBand_of_colours`
-/

noncomputable section

open Set Metric Function Filter
open scoped Topology

namespace Canon

/-- A point of the circle turned and moved along its ray. -/
private def polar (q : ℂ) (p : ℝ × ℝ) : ℂ := p.1 • (Complex.exp (p.2 * Complex.I) * q)

private theorem norm_polar {q : ℂ} (hq : ‖q‖ = 1) (p : ℝ × ℝ) : ‖polar q p‖ = |p.1| := by
  simp [polar, Complex.norm_exp_ofReal_mul_I, hq]

private theorem continuous_polar (q : ℂ) : Continuous (polar q) := by
  unfold polar
  fun_prop

/-- Two closed colours, meeting in a closed set `C` which crosses a Jordan curve along arcs
wherever the curve changes colour, give the curve a band that `C` meets straight. -/
theorem exists_crossedBand_of_colours {γ : sphere (0 : ℂ) 1 → ℂ} (hγ : Continuous γ)
    (hi : Injective γ) {A B C U : Set ℂ} (hA : IsClosed A) (hB : IsClosed B) (hC : IsClosed C)
    (hAB : A ∩ B ⊆ C) (hU : IsOpen U) (hγU : range γ ⊆ U) (hfin : (C ∩ range γ).Finite)
    (hcov : ∀ x ∈ C ∩ range γ, ∀ᶠ y in 𝓝 x, y ∈ A ∪ B)
    (harc : ∀ x ∈ C ∩ range γ, ∃ g : ℝ → ℂ, ContinuousOn g (Icc (-1) 1) ∧
      InjOn g (Icc (-1) 1) ∧ g 0 = x ∧ g '' Icc (-1) 1 ⊆ C ∧
      ∀ᶠ z in 𝓝 x, z ∈ C → z ∈ g '' Icc (-1) 1)
    (hchange : ∀ x ∈ C ∩ range γ, x ∈ closure (range γ \ A) ∧ x ∈ closure (range γ \ B)) :
    ∃ a : sphere (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → ℂ, Topology.IsEmbedding a ∧ range a ⊆ U ∧
      range (fun u => a (u, ⟨0, by norm_num⟩)) = range γ ∧
      ∀ u t, (a (u, t) ∈ C ↔ a (u, ⟨0, by norm_num⟩) ∈ C) := by
  refine exists_crossedBand hγ hi hC hU hγU hfin fun x hx => ?_
  obtain ⟨g, hg, hgi, hg0, hgC, hnear⟩ := harc x hx
  refine ⟨g, hg, hgi, hg0, hgC, hnear, ?_⟩
  -- coordinates in which the curve is the unit circle
  let γ' : Circle → ℂ := fun z => γ ⟨z, mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)⟩
  have hγ' : range γ' = range γ := by
    ext y
    exact ⟨fun ⟨z, e⟩ => ⟨_, e⟩, fun ⟨z, e⟩ => ⟨⟨z, z.2⟩, e⟩⟩
  obtain ⟨F, hFc, hFi, hFS, -⟩ := exists_jordan_disc (γ := γ') (hγ.comp (by fun_prop))
    fun a b h => Subtype.ext (congrArg (fun u : sphere (0 : ℂ) 1 => (u : ℂ)) (hi h))
  obtain ⟨Ψ, hΨ, hΨF⟩ := exists_isOpenEmbedding_eqOn_closedBall hFc hFi
  have hR : range γ = Ψ '' sphere 0 1 := by
    rw [← hγ', ← hFS]
    exact (image_congr fun z hz => hΨF (sphere_subset_closedBall hz)).symm
  set R := range γ
  obtain ⟨q, hq, hqx⟩ := hR.subset hx.2
  have hq1 : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
  have hRc : IsClosed R := (isCompact_range hγ).isClosed
  -- the inside is a piece of the complement
  have hin : ∀ {y}, y ∈ Ψ '' ball 0 1 → connectedComponentIn Rᶜ y ⊆ Ψ '' ball 0 1 := by
    intro y hy
    have hyR : y ∉ R := by
      obtain ⟨v, hv, rfl⟩ := hy
      rw [hR, hΨ.injective.mem_set_image]
      exact fun h => (mem_ball_zero_iff.1 hv).ne (mem_sphere_zero_iff_norm.1 h)
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (hΨ.isOpenMap _ isOpen_ball)
      ((isCompact_closedBall (0 : ℂ) 1).image hΨ.continuous).isClosed.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall))
      (fun v hv => ?_) ⟨y, mem_connectedComponentIn hyR, hy⟩
    by_contra hn
    simp only [Set.mem_union, mem_compl_iff, not_or, not_not] at hn
    obtain ⟨u, hu, rfl⟩ := hn.2
    refine connectedComponentIn_subset _ _ hv (hR ▸ mem_image_of_mem Ψ ?_)
    exact mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hu).antisymm
      (not_lt.1 fun h => hn.1 (mem_image_of_mem Ψ (mem_ball_zero_iff.2 h))))
  -- a short piece of the arc, off the curve but at the point
  obtain ⟨δ, hδ, hδ1, hδR⟩ : ∃ δ > 0, δ ≤ 1 ∧ ∀ s : ℝ, |s| ≤ δ → g s ∈ R → s = 0 := by
    have hS : ((Icc (-1 : ℝ) 1 ∩ g ⁻¹' R) \ {0}).Finite := by
      refine (Finite.of_finite_image (hfin.subset ?_) (hgi.mono inter_subset_left)).sdiff
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨hgC (mem_image_of_mem g hs.1), hs.2⟩
    obtain ⟨ε, hε, hεS⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (hS.isClosed.isOpen_compl.mem_nhds (show (0 : ℝ) ∉ _ \ {0} from fun h => h.2 rfl))
    refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, fun s hs hsR => ?_⟩
    by_contra hne
    exact hεS (mem_closedBall_zero_iff.2 (hs.trans (min_le_left _ _)))
      ⟨⟨abs_le.1 (hs.trans (min_le_right _ _)), hsR⟩, hne⟩
  have hI : ∀ {s : ℝ}, |s| ≤ δ → s ∈ Icc (-1 : ℝ) 1 := fun hs => abs_le.1 (hs.trans hδ1)
  -- near the point the meeting set is in the short piece
  have hshort : ∀ᶠ y in 𝓝 x, y ∈ C → y ∈ g '' Icc (-δ) δ := by
    have hfar : x ∉ g '' (Icc (-1) 1 \ Ioo (-δ) δ) := fun ⟨s, hs, e⟩ => hs.2 <| by
      rw [hgi hs.1 (by norm_num) (e.trans hg0.symm)]
      exact ⟨neg_lt_zero.2 hδ, hδ⟩
    have hK : IsCompact (g '' (Icc (-1) 1 \ Ioo (-δ) δ)) :=
      (isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn (hg.mono sdiff_subset)
    filter_upwards [hnear, hK.isClosed.isOpen_compl.mem_nhds hfar] with y hy hy' hyC
    obtain ⟨s, hs, rfl⟩ := hy hyC
    by_contra hn
    exact hy' ⟨s, ⟨hs, fun h => hn (mem_image_of_mem g (Ioo_subset_Icc_self h))⟩, rfl⟩
  obtain ⟨N, hN, hNo, hxN⟩ := _root_.eventually_nhds_iff.1 (hshort.and (hcov x hx))
  obtain ⟨ρ, hρ, hρ1, hρN⟩ : ∃ ρ > 0, ρ < 1 ∧
      ∀ p : ℝ × ℝ, |p.1 - 1| < ρ → |p.2| < ρ → Ψ (polar q p) ∈ N := by
    have h1 : ∀ᶠ p in 𝓝 ((1 : ℝ), (0 : ℝ)), Ψ (polar q p) ∈ N :=
      (hΨ.continuous.comp (continuous_polar q)).continuousAt.eventually (hNo.mem_nhds
        (show Ψ (polar q (1, 0)) ∈ N by simpa [polar, hqx] using hxN))
    obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨min ρ (1 / 2), lt_min hρ one_half_pos, (min_le_right _ _).trans_lt one_half_lt_one,
      fun p h₁ h₂ => h ?_⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
    exact ⟨h₁.trans_le (min_le_left _ _), h₂.trans_le (min_le_left _ _)⟩
  have hnin : ∀ {p : ℝ × ℝ}, 1 ≤ |p.1| → Ψ (polar q p) ∉ Ψ '' ball 0 1 := fun hp h => by
    rw [hΨ.injective.mem_set_image, mem_ball_zero_iff, norm_polar hq1] at h
    exact hp.not_gt h
  -- one side with one colour would leave the curve in one colour
  have key : ∀ I : Set ℝ, IsPreconnected I → (∀ r ∈ I, |r - 1| < ρ) → (1 : ℝ) ∈ closure I →
      (∀ r ∈ I, ∀ θ ∈ Ioo (-ρ) ρ, Ψ (polar q (r, θ)) ∉ g '' Icc (-δ) δ) → False := by
    intro I hIc hI1 hcl hoff
    set S := (fun p => Ψ (polar q p)) '' (I ×ˢ Ioo (-ρ) ρ)
    have hS : IsPreconnected S := (hIc.prod isPreconnected_Ioo).image _
      (hΨ.continuous.comp (continuous_polar q)).continuousOn
    have hSN : ∀ y ∈ S, y ∈ A ∪ B ∧ y ∉ C := by
      rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
      have h := hN _ (hρN p (hI1 _ hp1) (abs_lt.2 hp2))
      exact ⟨h.2, fun hc => hoff _ hp1 _ hp2 (h.1 hc)⟩
    have hnot : ∀ X : Set ℂ, IsClosed X → S ⊆ X → x ∉ closure (R \ X) := fun X hX hSX hcl' => by
      set O := (fun z : ℂ => Ψ z) '' (polar q '' (Ioo (1 - ρ) (1 + ρ) ×ˢ Ioo (-ρ) ρ))
      have hsec : R ∩ O ⊆ X := by
        rintro _ ⟨hR', _, ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩, rfl⟩
        rw [hR, hΨ.injective.mem_set_image, mem_sphere_zero_iff_norm, norm_polar hq1,
          abs_of_pos (show 0 < r by linarith [hr.1])] at hR'
        subst hR'
        refine hX.closure_subset_iff.2 hSX ?_
        have := image_closure_subset_closure_image
          (hΨ.continuous.comp (continuous_polar q) : Continuous fun p => Ψ (polar q p))
          (mem_image_of_mem _ (show ((1 : ℝ), θ) ∈ closure (I ×ˢ Ioo (-ρ) ρ) by
            rw [closure_prod_eq]; exact ⟨hcl, subset_closure hθ⟩))
        exact this
      have hO : O ∈ 𝓝 x := by
        rw [← hqx]
        refine hΨ.isOpenMap.image_mem_nhds ?_
        obtain ⟨η, hη, hsub⟩ : ∃ η > 0, ball q η ⊆
            polar q '' (Ioo (1 - ρ) (1 + ρ) ×ˢ Ioo (-ρ) ρ) := by
          have hlog : ∀ᶠ y in 𝓝 q, |‖y‖ - 1| < ρ ∧ |(Complex.log (y / q)).im| < ρ ∧ y ≠ 0 := by
            have hq0 : q ≠ 0 := norm_ne_zero_iff.1 (by rw [hq1]; exact one_ne_zero)
            have h2 : ContinuousAt (fun y => (Complex.log (y / q)).im) q :=
              Complex.continuous_im.continuousAt.comp ((continuousAt_id.div_const q).clog (by
                simp [hq0]))
            refine (((continuous_norm.continuousAt.sub continuousAt_const).abs.eventually
              (gt_mem_nhds (show |‖q‖ - 1| < ρ by simpa [hq1] using hρ))).and
              ((h2.abs.eventually (gt_mem_nhds (show |(Complex.log (q / q)).im| < ρ by
                simpa [hq0] using hρ))).and (continuousAt_id.eventually_ne hq0)))
          obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff_ball.1 hlog
          refine ⟨η, hη, fun y hy => ?_⟩
          obtain ⟨h1, h2, h3⟩ := h y hy
          have hq0 : q ≠ 0 := norm_ne_zero_iff.1 (by rw [hq1]; exact one_ne_zero)
          refine ⟨(‖y‖, (Complex.log (y / q)).im), ⟨⟨?_, ?_⟩, abs_lt.1 h2⟩, ?_⟩
          · linarith [(abs_lt.1 h1).1]
          · linarith [(abs_lt.1 h1).2]
          · have he := Complex.exp_log (div_ne_zero h3 hq0)
            rw [Complex.exp_eq_exp_re_mul_sin_add_cos, ← Complex.ofReal_exp] at he
            have hre : Real.exp (Complex.log (y / q)).re = ‖y‖ := by
              rw [Complex.log_re, Real.exp_log (by simp [h3, hq0]), norm_div, hq1, div_one]
            rw [hre] at he
            simp only [polar, Complex.exp_mul_I, Complex.real_smul]
            rw [← mul_assoc, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
            rw [← Complex.ofReal_sin, ← Complex.ofReal_cos] at he
            rw [he, div_mul_cancel₀ _ hq0]
        exact mem_of_superset (ball_mem_nhds q hη) hsub
      obtain ⟨y, hyO, hyR, hyX⟩ := mem_closure_iff_nhds.1 hcl' O hO
      exact hyX (hsec ⟨hyR, hyO⟩)
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hS A B hA hB (fun y hy => (hSN y hy).1)
      (eq_empty_of_forall_notMem fun y hy => (hSN y hy.1).2 (hAB hy.2)) with h | h
    exacts [hnot A hA h (hchange x hx).1, hnot B hB h (hchange x hx).2]
  -- each half of the short piece is on one side
  have hhalf : ∀ J : Set ℝ, IsPreconnected J → (∀ s ∈ J, |s| ≤ δ ∧ s ≠ 0) →
      g '' J ⊆ Ψ '' ball 0 1 ∨ Disjoint (g '' J) (Ψ '' ball 0 1) := by
    intro J hJ hJδ
    refine or_iff_not_imp_right.2 fun h => ?_
    obtain ⟨y, hyJ, hyb⟩ := not_disjoint_iff.1 h
    refine ((hJ.image g (hg.mono fun s hs => hI (hJδ s hs).1)).subset_connectedComponentIn hyJ
      ?_).trans (hin hyb)
    rintro _ ⟨s, hs, rfl⟩ hR'
    exact (hJδ s hs).2 (hδR s (hJδ s hs).1 hR')
  have hJp : ∀ s ∈ Ioc 0 δ, |s| ≤ δ ∧ s ≠ 0 := fun s hs =>
    ⟨(abs_of_pos hs.1).trans_le hs.2, hs.1.ne'⟩
  have hJm : ∀ s ∈ Ico (-δ) 0, |s| ≤ δ ∧ s ≠ 0 := fun s hs =>
    ⟨(abs_of_neg hs.2).trans_le (neg_le.1 hs.1), hs.2.ne⟩
  have hsplit : ∀ y, y ∈ g '' Icc (-δ) δ → y = x ∨ y ∈ g '' Ioc 0 δ ∨ y ∈ g '' Ico (-δ) 0 := by
    rintro _ ⟨s, hs, rfl⟩
    rcases lt_trichotomy s 0 with h | h | h
    exacts [.inr (.inr ⟨s, ⟨hs.1, h⟩, rfl⟩), .inl (h ▸ hg0), .inr (.inl ⟨s, ⟨h, hs.2⟩, rfl⟩)]
  have hxI : ∀ {p : ℝ × ℝ}, |p.1| ≠ 1 → Ψ (polar q p) ≠ x := fun hp e => hp <| by
    rw [← norm_polar hq1, hΨ.injective (e.trans hqx.symm), hq1]
  have hboth : ¬ (g '' Ioc 0 δ ⊆ Ψ '' ball 0 1 ∧ g '' Ico (-δ) 0 ⊆ Ψ '' ball 0 1) := by
    rintro ⟨hp, hm⟩
    refine key (Ioo 1 (1 + ρ)) isPreconnected_Ioo (fun r hr => abs_lt.2 ⟨by linarith [hr.1],
      by linarith [hr.2]⟩) (by rw [closure_Ioo (by linarith : (1 : ℝ) ≠ 1 + ρ)]; exact
        ⟨le_rfl, by linarith⟩) fun r hr θ _ hmem => ?_
    have hr1 : 1 < |r| := hr.1.trans_le (le_abs_self r)
    rcases hsplit _ hmem with h | h | h
    exacts [hxI (p := (r, θ)) hr1.ne' h, hnin (p := (r, θ)) hr1.le (hp h),
      hnin (p := (r, θ)) hr1.le (hm h)]
  have hnone : ¬ (Disjoint (g '' Ioc 0 δ) (Ψ '' ball 0 1) ∧
      Disjoint (g '' Ico (-δ) 0) (Ψ '' ball 0 1)) := by
    rintro ⟨hp, hm⟩
    refine key (Ioo (1 - ρ) 1) isPreconnected_Ioo (fun r hr => abs_lt.2 ⟨by linarith [hr.1],
      by linarith [hr.2]⟩) (by rw [closure_Ioo (by linarith : (1 - ρ : ℝ) ≠ 1)]; exact
        ⟨by linarith, le_rfl⟩) fun r hr θ _ hmem => ?_
    have hr1 : |r| < 1 := abs_lt.2 ⟨by linarith [hr.1], hr.2⟩
    have hb : Ψ (polar q (r, θ)) ∈ Ψ '' ball 0 1 :=
      mem_image_of_mem Ψ (mem_ball_zero_iff.2 (by rw [norm_polar hq1]; exact hr1))
    rcases hsplit _ hmem with h | h | h
    exacts [hxI (p := (r, θ)) hr1.ne h, disjoint_left.1 hp h hb, disjoint_left.1 hm h hb]
  filter_upwards [Ioc_mem_nhdsGT hδ] with s hs hmem
  have hms : -s ∈ Ico (-δ) 0 := ⟨neg_le_neg hs.2, neg_lt_zero.2 hs.1⟩
  have hne : g (-s) ∉ R := fun h => (hJm _ hms).2 (hδR _ (hJm _ hms).1 h)
  have hns : g s ∉ R := fun h => (hJp _ hs).2 (hδR _ (hJp _ hs).1 h)
  rcases hhalf _ isPreconnected_Ioc hJp with hp | hp <;>
    rcases hhalf _ isPreconnected_Ico hJm with hm | hm
  · exact hboth ⟨hp, hm⟩
  · exact disjoint_left.1 hm (mem_image_of_mem g hms)
      (hin (hp (mem_image_of_mem g hs)) hmem)
  · refine disjoint_left.1 hp (mem_image_of_mem g hs) (hin (hm (mem_image_of_mem g hms)) ?_)
    rw [← connectedComponentIn_eq hmem]
    exact mem_connectedComponentIn hns
  · exact hnone ⟨hp, hm⟩

end Canon

end

import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.BoxControl

/-!
# Transferring closeness between boxes

Curves that are close to a diagram in one box at a compact set of parameters, the inner ones in
the core, are close to it at these parameters in every box: at an end there is only one box, and
otherwise points and velocities pass from one box to another by the change of coordinates and its
differential, which are uniformly continuous near the compact set.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- The differential of a change of coordinates carries one differential to the other. -/
lemma PlaneCoords.fderiv_comp_invFun (κ κ' : PlaneCoords S) {p : S.carrier} (hp : p ∈ κ.source)
    (hp' : p ∈ κ'.source) (hd : DifferentiableAt ℝ (κ' ∘ κ.invFun) (κ p))
    (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (κ' ∘ κ.invFun) (κ p) (κ.differential p v) = κ'.differential p v := by
  have h := ((hasMFDerivAt_iff_hasFDerivAt.2 hd.hasFDerivAt).comp p (κ.hasMFDerivAt hp))
  have he : κ' =ᶠ[𝓝 p] (κ' ∘ κ.invFun) ∘ κ :=
    eventually_of_mem (κ.open_source.mem_nhds hp) fun q hq => (congrArg κ' (κ.left_inv hq)).symm
  exact DFunLike.congr_fun ((h.congr_of_eventuallyEq he).mfderiv.symm.trans
    (κ'.hasMFDerivAt hp').mfderiv) v

namespace CurveDiagram

variable {A B : CurveDiagram S}

/-- A box which contains a translate of an end of an arc in its parameters is the box of that
end. -/
lemma BoxSystem.eq_endBox_of_mem_domain (W : BoxSystem A B) {x : B.ends ⊕ Fin W.numInner}
    {i : Fin B.numCurves} (hi : B.isArc i = true) {b : Bool} (hx : (W.box x).curve = i)
    (hb : endParam b ∈ (W.box x).domain) :
    x = .inl ⟨(i, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩ := by
  rcases x with ⟨⟨j, b'⟩, he⟩ | m
  · have hX := W.endBox_isAtEnd ⟨(j, b'), he⟩
    obtain rfl : j = i := hX.curve_eq.symm.trans hx
    congr 2
    by_contra hne
    obtain rfl : b = !b' := by revert hne; cases b <;> cases b' <;> simp
    exact hX.other_end hb.1
  · have := (W.innerBox_isInner m).2 hb.1
    rw [show (W.innerBox m).curve = i from hx, hi] at this
    cases b <;> simp [innerDomain, endParam] at this

/-- Closeness in one box at a compact set of parameters, the inner ones in its core, gives
closeness at these parameters in every box. -/
theorem BoxSystem.eventually_transfer (W : BoxSystem A B) (y : B.ends ⊕ Fin W.numInner)
    {J : Set ℝ} (hJ : IsCompact J)
    (hsub : ∀ t ∈ J, t ∈ Ioo (W.box y).left (W.box y).right ∧
      t ∈ paramDomain (B.isArc (W.box y).curve) ∧
      (t ∈ innerDomain (B.isArc (W.box y).curve) → t ∈ (W.box y).core))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c, B.IsShapedCurves c → ∀ x, (W.box x).curve = (W.box y).curve →
      ∀ k : ℤ, IsShift (B.isArc (W.box y).curve) k → ∀ t ∈ (W.box x).domain, t + k ∈ J →
      c (W.box y).curve (t + k) ∈ (W.box y).region.coords.source →
      ‖(W.box y).point c (t + k) - (W.box y).point B.curve (t + k)‖ ≤ η →
      ‖(W.box y).velocity c (t + k) - (W.box y).velocity B.curve (t + k)‖ ≤ η →
      c (W.box x).curve t ∈ (W.box x).region.coords.source ∧
        ‖(W.box x).point c t - (W.box x).point B.curve t‖ ≤ ε ∧
        ‖(W.box x).velocity c t - (W.box x).velocity B.curve t‖ ≤ ε := by
  -- only finitely many shifts occur
  have hfin : ∀ x, {k : ℤ | ∃ t ∈ (W.box x).domain, t + k ∈ J}.Finite := fun x =>
    (Set.finite_Icc ⌈(W.box y).left - (W.box x).right⌉ ⌊(W.box y).right - (W.box x).left⌋).subset
      fun k ⟨t, ht, htk⟩ => by
        obtain ⟨h1, h2⟩ := (hsub _ htk).1
        exact ⟨Int.ceil_le.2 (by linarith [ht.1.2]), Int.le_floor.2 (by linarith [ht.1.1])⟩
  suffices main : ∀ x, (W.box x).curve = (W.box y).curve → ∀ k : ℤ,
      IsShift (B.isArc (W.box y).curve) k → ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c, B.IsShapedCurves c →
      ∀ t ∈ (W.box x).domain, t + k ∈ J →
      c (W.box y).curve (t + k) ∈ (W.box y).region.coords.source →
      ‖(W.box y).point c (t + k) - (W.box y).point B.curve (t + k)‖ ≤ η →
      ‖(W.box y).velocity c (t + k) - (W.box y).velocity B.curve (t + k)‖ ≤ η →
      c (W.box x).curve t ∈ (W.box x).region.coords.source ∧
        ‖(W.box x).point c t - (W.box x).point B.curve t‖ ≤ ε ∧
        ‖(W.box x).velocity c t - (W.box x).velocity B.curve t‖ ≤ ε by
    have h : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x, ∀ k ∈ (hfin x).toFinset,
        (W.box x).curve = (W.box y).curve → IsShift (B.isArc (W.box y).curve) k →
        ∀ c, B.IsShapedCurves c → ∀ t ∈ (W.box x).domain, t + k ∈ J →
        c (W.box y).curve (t + k) ∈ (W.box y).region.coords.source →
        ‖(W.box y).point c (t + k) - (W.box y).point B.curve (t + k)‖ ≤ η →
        ‖(W.box y).velocity c (t + k) - (W.box y).velocity B.curve (t + k)‖ ≤ η →
        c (W.box x).curve t ∈ (W.box x).region.coords.source ∧
          ‖(W.box x).point c t - (W.box x).point B.curve t‖ ≤ ε ∧
          ‖(W.box x).velocity c t - (W.box x).velocity B.curve t‖ ≤ ε :=
      eventually_all.2 fun x => (eventually_all_finset _).2 fun k _ => by
        by_cases hxk : (W.box x).curve = (W.box y).curve ∧ IsShift (B.isArc (W.box y).curve) k
        · exact (main x hxk.1 k hxk.2).mono fun η h _ _ => h
        · exact .of_forall fun _ h h' => absurd ⟨h, h'⟩ hxk
    filter_upwards [h] with η h c hc x hx k hk t ht htk
    exact h x k ((hfin x).mem_toFinset.2 ⟨t, ht, htk⟩) hx hk c hc t ht htk
  intro x hx k hk
  by_cases hsame : x = y ∧ k = 0
  · obtain ⟨rfl, rfl⟩ := hsame
    filter_upwards [eventually_le_of_pos hε] with η hη c _ t ht _ h1 h2 h3
    simp only [Int.cast_zero, add_zero] at h1 h2 h3
    exact ⟨h1, h2.trans hη, h3.trans hη⟩
  set X := W.box x
  set Y := W.box y
  set T : Set ℝ := X.domain ∩ (fun t => t + (k : ℝ)) ⁻¹' J
  have hT : IsCompact T :=
    X.isCompact_domain.inter_right (hJ.isClosed.preimage (continuous_add_const _))
  have hcurve : ∀ {c : Fin B.numCurves → ℝ → S.carrier}, B.IsShapedCurves c → ∀ t,
      c Y.curve (t + k) = c X.curve t := fun hc t => by rw [hx]; exact hc.apply_add hk t
  have hinner : ∀ t ∈ T, t + k ∈ innerDomain (B.isArc Y.curve) := by
    rintro t ⟨ht, htk⟩
    change t + (k : ℝ) ∈ J at htk
    refine (mem_innerDomain_or_eq_endParam (hsub _ htk).2.1).resolve_right fun ⟨hi, b, hb⟩ => ?_
    obtain rfl : k = 0 := hk hi
    simp only [Int.cast_zero, add_zero] at hb
    have hy := W.eq_endBox hi rfl (by simpa [hb] using (hsub _ htk).1)
    have hx' := W.eq_endBox_of_mem_domain hi hx (hb ▸ ht)
    exact hsame ⟨hx'.trans hy.symm, rfl⟩
  set U := bandRegion Y.region.a Y.region.b Y.region.lo Y.region.hi ∩
    Y.region.coords.invFun ⁻¹' X.region.coords.source
  have htarget : bandRegion Y.region.a Y.region.b Y.region.lo Y.region.hi ⊆
      Y.region.coords.target :=
    Y.region.bandRegion_subset_closedBand.trans Y.region.closedBand_subset_target
  have hU : IsOpen U := (Y.region.coords.contMDiffOn_invFun.continuousOn.mono htarget
    ).isOpen_inter_preimage Y.region.isOpen_bandRegion X.region.coords.open_source
  set τ := X.region.coords ∘ Y.region.coords.invFun
  have hτ : ContDiffOn ℝ ∞ τ U := contMDiffOn_iff_contDiffOn.1
    (X.region.coords.contMDiffOn_toFun.comp
      (Y.region.coords.contMDiffOn_invFun.mono (inter_subset_left.trans htarget))
      fun z hz => hz.2)
  set G : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    fun p => (τ p.1, fderiv ℝ τ p.1 p.2)
  set P : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    fun t => (Y.point B.curve (t + k), Y.velocity B.curve (t + k))
  have hPU : ∀ t ∈ T, (P t).1 ∈ U := fun t ht => by
    have hd : t + k ∈ Y.domain :=
      ⟨Ioo_subset_Icc_self (hsub _ ht.2).1, (hsub _ ht.2).2.1⟩
    obtain ⟨-, hu⟩ := (hsub _ ht.2).2.2 (hinner t ht)
    refine ⟨⟨hu, Y.mem_band _ hd (Ioo_subset_Icc_self hu) fun _ => hu.1.ne'⟩, ?_⟩
    rw [mem_preimage]
    show Y.region.coords.invFun (Y.region.coords (B.curve Y.curve (t + k))) ∈ _
    rw [show Y.region.coords.invFun (Y.region.coords (B.curve Y.curve (t + k))) =
      B.curve Y.curve (t + k) from Y.region.coords.left_inv (Y.source _ hd),
      hcurve B.isShapedCurves t]
    exact X.source t ht.1
  have hP : ContinuousOn P T :=
    ((Y.continuousOn_point B.isShapedCurves Y.source).comp (continuous_add_const _).continuousOn
      fun t ht => ⟨Ioo_subset_Icc_self (hsub _ ht.2).1, (hsub _ ht.2).2.1⟩).prodMk
      ((Y.continuousOn_velocity B.isShapedCurves (W.uniqueDiffOn_domain y) Y.source).comp
        (continuous_add_const _).continuousOn
        fun t ht => ⟨Ioo_subset_Icc_self (hsub _ ht.2).1, (hsub _ ht.2).2.1⟩)
  have hG : ContinuousOn G (U ×ˢ univ) :=
    (hτ.continuousOn.comp continuousOn_fst fun p hp => hp.1).prodMk
      (((hτ.continuousOn_fderiv_of_isOpen hU (by simp)).comp continuousOn_fst
        fun p hp => hp.1).clm_apply continuousOn_snd)
  obtain ⟨η₁, hη₁, hmargin⟩ := GraphRegion.exists_margin hT
    (continuous_fst.comp_continuousOn hP) (G := U) fun t ht => hU.mem_nhds (hPU t ht)
  obtain ⟨η₂, hη₂, hunif⟩ := Metric.mem_uniformity_dist.1
    ((hT.image_of_continuousOn hP).uniformContinuousAt_of_continuousAt G (by
      rintro _ ⟨t, ht, rfl⟩
      exact hG.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨hPU t ht, trivial⟩))
      (Metric.dist_mem_uniformity hε))
  filter_upwards [eventually_le_of_pos hη₁, eventually_le_of_pos (half_pos hη₂)]
    with η h1 h2 c hc t ht htk hs hp hv
  have htT : t ∈ T := ⟨ht, htk⟩
  have hd : t + k ∈ Y.domain := ⟨Ioo_subset_Icc_self (hsub _ htk).1, (hsub _ htk).2.1⟩
  have key : ∀ {d : Fin B.numCurves → ℝ → S.carrier}, B.IsShapedCurves d →
      d Y.curve (t + k) ∈ Y.region.coords.source → Y.point d (t + k) ∈ U →
      d X.curve t ∈ X.region.coords.source ∧
        G (Y.point d (t + k), Y.velocity d (t + k)) = (X.point d t, X.velocity d t) := by
    intro d hd' hsd hUd
    have hl : Y.region.coords.invFun (Y.point d (t + k)) = d Y.curve (t + k) :=
      Y.region.coords.left_inv hsd
    have hsx : d Y.curve (t + k) ∈ X.region.coords.source := hl ▸ hUd.2
    refine ⟨hcurve hd' t ▸ hsx, Prod.ext ?_ ?_⟩
    · show X.region.coords (Y.region.coords.invFun (Y.point d (t + k))) = X.point d t
      rw [hl, hcurve hd' t]
      rfl
    · show fderiv ℝ τ (Y.point d (t + k)) (Y.velocity d (t + k)) = X.velocity d t
      refine (PlaneCoords.fderiv_comp_invFun Y.region.coords X.region.coords hsd hsx
        ((hτ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hUd)) _).trans ?_
      show _ = X.region.coords.differential (d X.curve t)
        (curveVelocityWithin S (B.isArc X.curve) (d X.curve) t)
      rw [← hcurve hd' t, hd'.velocity_add hk, hx]
  have hcU : Y.point c (t + k) ∈ U := hmargin t htT _ (hp.trans h1)
  obtain ⟨hcs, hcG⟩ := key hc hs hcU
  obtain ⟨-, hBG⟩ := key B.isShapedCurves (Y.source _ hd) (hPU t htT)
  have hlt : dist (P t) (Y.point c (t + k), Y.velocity c (t + k)) < η₂ := by
    rw [dist_comm, dist_eq_norm, Prod.norm_def, max_lt_iff]
    exact ⟨lt_of_le_of_lt (hp.trans h2) (half_lt_self hη₂),
      lt_of_le_of_lt (hv.trans h2) (half_lt_self hη₂)⟩
  have := hunif hlt (mem_image_of_mem P htT)
  simp only [mem_ofPred_eq, P, hcG, hBG] at this
  rw [dist_comm, dist_eq_norm, Prod.norm_def, max_lt_iff] at this
  exact ⟨hcs, this.1.le, this.2.le⟩

end CurveDiagram

end Canon.MarkedSurface

end

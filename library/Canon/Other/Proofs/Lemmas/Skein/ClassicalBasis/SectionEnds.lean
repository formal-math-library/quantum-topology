import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.SectionStep

/-!
# The ends of arcs at the vertex of a graph region

An end of an arc of a diagram that runs through a region along one section either stays outside
near the end or leaves the vertex along the section. A small step of sections keeps the first kind
and turns the second to the slope of the interpolated section.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

namespace GraphRegion

variable {R : GraphRegion S} {g g' : ℝ → ℝ} {τ : ℝ} {D : CurveDiagram S}

/-- The image of the turned velocity at an end of an arc. -/
lemma differential_endVelocity {c : ℝ → S.carrier} {β : Bool} (κ : PlaneCoords S)
    (hc : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain true) (endParam β))
    (hx : c (endParam β) ∈ κ.source) {v : (EuclideanSpace ℝ (Fin 2))}
    (h : HasDerivWithinAt (κ ∘ c) v (paramDomain true) (endParam β)) :
    κ.differential (c (endParam β)) (endVelocity S c β) =
      (bif β then (-1 : ℝ) else 1) • v := by
  have h' : HasFDerivWithinAt (κ ∘ c) (_ : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 2))) (paramDomain true)
    (endParam β) :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 ((κ.hasMFDerivAt hx).comp_hasMFDerivWithinAt _
      (hc.mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt)
  rw [endVelocity]
  refine (map_smul _ _ _).trans ?_
  congr 1
  exact (uniqueDiffOn_paramDomain true _ (endParam_mem_paramDomain β)).eq_deriv _
    h'.hasDerivWithinAt h

/-- On a punctured neighbourhood of an end at the vertex a diagram is either nowhere or everywhere
in the region. -/
lemma end_dichotomy (hg : R.IsSection g) (hD : D.image ∩ R.carrier = R.graph g)
    {i : Fin D.numCurves} (hi : D.isArc i = true) (β : Bool) (hclosed : R.lo R.a = R.hi R.a)
    (hvert : D.curve i (endParam β) = R.vertex) :
    ∃ T ⊆ paramDomain true, T ∪ {endParam β} ∈ 𝓝[paramDomain true] (endParam β) ∧
      ((∀ t ∈ T, D.curve i t ∈ R.carrier) ∨ ∀ t ∈ T, D.curve i t ∉ R.carrier) := by
  set e := endParam β
  set P := paramDomain true
  set c := D.curve i
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c P := by
    have := D.isTransverse.contMDiffOn i
    rwa [hi] at this
  have heP : e ∈ P := endParam_mem_paramDomain β
  have hm : c e ∈ S.marked := D.isTransverse.end_mem_marked hi β
  have hsec := hg.2.2.2 hclosed
  set v₀ := planePoint R.a (R.lo R.a)
  have hz₀ : v₀ ∈ R.closedBand := ⟨by simpa [v₀] using R.lt.le, by simp [v₀, hclosed]⟩
  have hce : R.coords.invFun v₀ = c e := hvert.symm
  set z₁ := planePoint R.b (g R.b)
  have hz₁ : z₁ ∈ R.closedBand := hg.mem_closedBand (right_mem_Icc.2 R.lt.le)
  have hne : R.coords.invFun z₁ ≠ c e := fun h => by
    rw [← hce] at h
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0)
      (R.coords.symm.injOn (R.closedBand_subset_target hz₁) (R.closedBand_subset_target hz₀) h)
    exact R.lt.ne' (by simpa [z₁, v₀] using h0)
  -- on a punctured neighbourhood of the end the region is either met nowhere or everywhere
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((hsm e heP).continuousWithinAt.preimage_mem_nhdsWithin
      (isOpen_ne.mem_nhds hne.symm : {x | x ≠ R.coords.invFun z₁} ∈ 𝓝 (c e)))
  set T := Ioo (0 : ℝ) 1 ∩ Metric.ball e (min ε 1)
  have hT : IsPreconnected T := by
    rw [show T = Ioo 0 1 ∩ Ioo (e - min ε 1) (e + min ε 1) by rw [← Real.ball_eq_Ioo]]
    exact (ordConnected_Ioo.inter ordConnected_Ioo).isPreconnected
  have hTP : T ⊆ P := fun t ht => Ioo_subset_Icc_self ht.1
  have hTn : T ∪ {e} ∈ 𝓝[P] e := by
    refine Metric.mem_nhdsWithin_iff.2 ⟨min ε 1, lt_min hε one_pos, fun t ⟨ht, htP⟩ => ?_⟩
    by_cases h : t = e
    · exact .inr h
    · refine .inl ⟨?_, ht⟩
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have ht1 := ht.trans_le (min_le_right ε 1)
      have hP : (0 : ℝ) ≤ t ∧ t ≤ 1 := htP
      cases β
      · have he0 : e = 0 := rfl
        rw [he0] at h ht1
        exact ⟨lt_of_le_of_ne hP.1 (Ne.symm h), by linarith [(abs_lt.1 ht1).2]⟩
      · have he1 : e = 1 := rfl
        rw [he1] at h ht1
        exact ⟨by linarith [(abs_lt.1 ht1).1], lt_of_le_of_ne hP.2 h⟩
  have hclose : ∀ t ∈ T, c t ∈ closure (R.graph g) → c t ∈ R.carrier := by
    intro t ht hcl
    have hsub : closure (R.graph g) ⊆
        (fun u => R.coords.invFun (planePoint u (g u))) '' Icc R.a R.b := by
      refine closure_minimal (image_mono Ioo_subset_Icc_self) (IsCompact.isClosed ?_)
      refine isCompact_Icc.image_of_continuousOn ?_
      exact R.coords.contMDiffOn_invFun.continuousOn.comp
        (contDiffOn_planePoint contDiffOn_id hg.1).continuousOn
        fun u hu => R.closedBand_subset_target (hg.mem_closedBand hu)
    obtain ⟨u, hu, hcu⟩ := hsub hcl
    rcases eq_or_lt_of_le hu.1 with rfl | h1
    · refine absurd (show c t ∈ S.marked from ?_) (D.isTransverse.notMem_marked (i := i)
        (by rw [hi]; exact ht.1))
      rw [← hcu]
      show R.coords.invFun (planePoint R.a (g R.a)) ∈ S.marked
      rw [hsec.1]; exact (hce.symm ▸ hm : R.coords.invFun v₀ ∈ S.marked)
    rcases eq_or_lt_of_le hu.2 with rfl | h2
    · exact absurd hcu.symm (hball ⟨Metric.ball_subset_ball (min_le_left _ _) ht.2, hTP ht⟩)
    · exact ⟨_, hg.mem_band ⟨h1, h2⟩, hcu⟩
  have hall : (∀ t ∈ T, c t ∈ R.carrier) ∨ ∀ t ∈ T, c t ∉ R.carrier := by
    by_contra hcon
    simp only [not_or, not_forall, not_not] at hcon
    obtain ⟨⟨t₁, ht₁, hn₁⟩, t₂, ht₂, hn₂⟩ := hcon
    have hcT : ContinuousOn c T := hsm.continuousOn.mono hTP
    obtain ⟨V, hV, hVe⟩ := continuousOn_iff'.1 hcT _ R.isOpen_carrier
    have hcompl : ∀ t ∈ T, c t ∉ R.carrier → c t ∉ closure (R.graph g) := fun t ht h h' =>
      h (hclose t ht h')
    obtain ⟨W, hW, hWe⟩ := continuousOn_iff'.1 hcT _ (isClosed_closure (s := R.graph
      g)).isOpen_compl
    obtain ⟨t, ht, htV, htW⟩ := hT V W hV hW (fun t ht => by
      by_cases h : c t ∈ R.carrier
      · exact .inl (hVe.subset ⟨h, ht⟩).1
      · exact .inr (hWe.subset ⟨hcompl t ht h, ht⟩).1)
      ⟨t₂, ht₂, (hVe.subset ⟨hn₂, ht₂⟩).1⟩ ⟨t₁, ht₁, (hWe.subset ⟨hcompl t₁ ht₁ hn₁, ht₁⟩).1⟩
    exact (hWe.symm.subset ⟨htW, ht⟩).1 (subset_closure (hD.subset
      ⟨D.apply_mem_image i (by rw [hi]; exact hTP ht), (hVe.symm.subset ⟨htV, ht⟩).1⟩))
  exact ⟨T, hTP, hTn, hall⟩

/-- Near an end of an arc a diagram is either outside the region or runs along its section. -/
lemma end_cases (hg : R.IsSection g) (hD : D.image ∩ R.carrier = R.graph g)
    {i : Fin D.numCurves} (hi : D.isArc i = true) (β : Bool) :
    (∀ᶠ t in 𝓝[paramDomain true] (endParam β), D.curve i t ∉ R.carrier) ∨
      R.lo R.a = R.hi R.a ∧ D.curve i (endParam β) = R.vertex ∧
      ∃ d : ℝ, 0 < (bif β then (-1 : ℝ) else 1) * d ∧
        HasDerivWithinAt (fun t => R.coords (D.curve i t) 0) d (paramDomain true) (endParam β) ∧
        HasDerivWithinAt (fun t => R.coords (D.curve i t) 1)
          (d * derivWithin g (Icc R.a R.b) R.a) (paramDomain true) (endParam β) ∧
        ∀ᶠ t in 𝓝[paramDomain true] (endParam β), D.curve i t ∈ R.coords.source ∧
          R.coords (D.curve i t) 0 ∈ Icc R.a R.b ∧
          R.coords (D.curve i t) =
            planePoint (R.coords (D.curve i t) 0) (g (R.coords (D.curve i t) 0)) := by
  set e := endParam β
  set P := paramDomain true
  set c := D.curve i
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c P := by
    have := D.isTransverse.contMDiffOn i
    rwa [hi] at this
  have heP : e ∈ P := endParam_mem_paramDomain β
  have hm : c e ∈ S.marked := D.isTransverse.end_mem_marked hi β
  have hcar : ∀ {z}, z ∈ R.closedBand → R.coords.invFun z ∈ R.closedCarrier := fun hz =>
    ⟨_, hz, rfl⟩
  by_cases hin : c e ∈ R.closedCarrier
  swap
  · refine .inl (Filter.Eventually.mono ((hsm e heP).continuousWithinAt.preimage_mem_nhdsWithin
      (R.isCompact_closedCarrier.isClosed.isOpen_compl.mem_nhds hin)) fun t ht hc => ht ?_)
    obtain ⟨z, hz, e'⟩ := hc
    exact e' ▸ hcar (R.bandRegion_subset_closedBand hz)
  obtain ⟨z₀, hz₀, hce⟩ := hin
  obtain ⟨hclosed, rfl⟩ := R.eq_of_invFun_mem_marked hz₀ (by rw [hce]; exact hm)
  have hsec := hg.2.2.2 hclosed
  set v₀ := planePoint R.a (R.lo R.a)
  obtain ⟨T, hTP, hTn, hall⟩ := end_dichotomy hg hD hi β hclosed hce.symm
  rcases hall with hall | hnone
  swap
  · refine .inl (eventually_of_mem hTn fun t ht => ?_)
    rcases ht with ht | rfl
    · exact hnone t ht
    · exact fun h => (R.carrier_subset_freePoints h).2 hm
  refine .inr ⟨hclosed, hce.symm, ?_⟩
  have hv₀ : R.coords (c e) = v₀ := by
    rw [← hce]; exact R.coords.right_inv (R.closedBand_subset_target hz₀)
  have hev : ∀ᶠ t in 𝓝[P] e, c t ∈ R.coords.source ∧ R.coords (c t) 0 ∈ Icc R.a R.b ∧
      R.coords (c t) = planePoint (R.coords (c t) 0) (g (R.coords (c t) 0)) := by
    refine eventually_of_mem hTn fun t ht => ?_
    rcases ht with ht | rfl
    · obtain ⟨u, hu, hcu⟩ := hD.subset ⟨D.apply_mem_image i (by rw [hi]; exact hTP ht), hall t ht⟩
      have htg := R.bandRegion_subset_target (hg.mem_band hu)
      have h1 : R.coords (c t) = planePoint u (g u) :=
        (congrArg R.coords hcu.symm).trans (R.coords.right_inv htg)
      have h2 : c t ∈ R.coords.source := mem_of_eq_of_mem hcu.symm (R.coords.map_target htg)
      refine ⟨h2, ?_, ?_⟩
      · rw [h1]; simpa using Ioo_subset_Icc_self hu
      · rw [h1]; simp
    · refine ⟨mem_of_eq_of_mem hce.symm (R.coords.map_target (R.closedBand_subset_target hz₀)),
        ?_, ?_⟩
      · rw [hv₀]; simpa [v₀] using R.lt.le
      · rw [hv₀]; simp [v₀, hsec.1]
  have hx : c e ∈ R.coords.source := (hev.self_of_nhdsWithin heP).1
  have hcd : HasDerivWithinAt (R.coords ∘ c)
      (R.coords.differential (c e) (curveVelocityWithin S true c e)) P e :=
    PlaneCoords.hasDerivWithinAt_comp hsm heP hx
  set w := R.coords.differential (c e) (curveVelocityWithin S true c e)
  have hU : HasDerivWithinAt (fun t => R.coords (c t) 0) (w 0) P e := by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt e hcd
  have hU0 : R.coords (c e) 0 = R.a := by rw [hv₀]; rfl
  obtain ⟨V, hV, hVsub⟩ := eventually_iff_exists_mem.1 (hev.mono fun t h => h.2.1)
  have hgU : HasDerivWithinAt (fun t => g (R.coords (c t) 0))
      (derivWithin g (Icc R.a R.b) R.a * w 0) P e := by
    have hgd : HasDerivWithinAt g (derivWithin g (Icc R.a R.b) R.a) (Icc R.a R.b)
        (R.coords (c e) 0) := hU0.symm ▸ hg.hasDerivWithinAt
    exact (hasDerivWithinAt_inter' hV).1
      (hgd.comp e (hU.mono inter_subset_left) fun t (ht : t ∈ P ∩ V) => hVsub t ht.2)
  have hV1 : HasDerivWithinAt (fun t => R.coords (c t) 1)
      (derivWithin g (Icc R.a R.b) R.a * w 0) P e := by
    refine hgU.congr_of_eventuallyEq (hev.mono fun t ht => ?_) (by rw [hv₀]; simp [v₀, hsec.1])
    simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) ht.2.2
  have hw1 : w 1 = derivWithin g (Icc R.a R.b) R.a * w 0 := by
    refine (uniqueDiffOn_paramDomain true _ heP).eq_deriv _ ?_ hV1
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (1 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt e hcd
  refine ⟨w 0, lt_of_le_of_ne (endSlope_nonneg hU (hev.mono fun t ht => by
    rw [hU0]; exact ht.2.1.1)) fun h0 => ?_, hU, by rwa [mul_comm], hev⟩
  have hw0 : w 0 = 0 := by cases β <;> simpa using h0.symm
  have hw : w = 0 := by ext k; fin_cases k <;> simp [hw0, hw1]
  refine D.isTransverse.2.2.1 i e (by rw [hi]; exact heP) ?_
  rw [hi]
  exact R.coords.injective_differential hx (hw.trans (map_zero _).symm)

/-- The surface map of a small step. -/
def surfaceStep (R : GraphRegion S) (g g' : ℝ → ℝ) (τ s : ℝ) : S.carrier → S.carrier :=
  R.openCoords.extend (R.stepMap g g' τ s)

/-- The slope at the left end of the interpolation of two sections. -/
def slopeAt (R : GraphRegion S) (g g' : ℝ → ℝ) (s : ℝ) : ℝ :=
  derivWithin g (Icc R.a R.b) R.a + Real.smoothTransition s *
    (derivWithin g' (Icc R.a R.b) R.a - derivWithin g (Icc R.a R.b) R.a)

lemma surfaceStep_of_notMem {s : ℝ} {x : S.carrier} (hx : x ∉ R.carrier) :
    R.surfaceStep g g' τ s x = x :=
  R.openCoords.extend_of_notMem (openCoords_source R ▸ hx)

lemma surfaceStep_end {i : Fin D.numCurves} (hi : D.isArc i = true) (β : Bool) (s : ℝ) :
    R.surfaceStep g g' τ s (D.curve i (endParam β)) = D.curve i (endParam β) :=
  surfaceStep_of_notMem fun hc =>
    (R.carrier_subset_freePoints hc).2 (D.isTransverse.end_mem_marked hi β)

/-- At an end along the section the moved arc is a graph of an interpolated section. -/
lemma IsSmallStep.moved_end (h : R.IsSmallStep g g' τ) {i : Fin D.numCurves}
    (hi : D.isArc i = true) (β : Bool) {d : ℝ} (hclosed : R.lo R.a = R.hi R.a)
    (hvert : D.curve i (endParam β) = R.vertex)
    (hU : HasDerivWithinAt (fun t => R.coords (D.curve i t) 0) d (paramDomain true) (endParam β))
    (hev : ∀ᶠ t in 𝓝[paramDomain true] (endParam β), D.curve i t ∈ R.coords.source ∧
      R.coords (D.curve i t) 0 ∈ Icc R.a R.b ∧ R.coords (D.curve i t) =
        planePoint (R.coords (D.curve i t) 0) (g (R.coords (D.curve i t) 0))) (s : ℝ) :
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
        (fun p : ℝ × ℝ => R.surfaceStep g g' τ p.1 (D.curve i p.2)) (univ ×ˢ paramDomain true)
        (s, endParam β) ∧
      R.coords.differential R.vertex
          (endVelocity S (fun t => R.surfaceStep g g' τ s (D.curve i t)) β) =
        ((bif β then (-1 : ℝ) else 1) * d) • planePoint 1 (slopeAt R g g' s) := by
  set F := R.surfaceStep g g' τ
  set slope := slopeAt R g g' with hslope
  have hg := h.isSection
  have hg' := h.isSection'
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (D.curve i) (paramDomain true) := by
    have := D.isTransverse.contMDiffOn i
    rwa [hi] at this
  have hFid : ∀ s, ∀ x ∉ R.carrier, F s x = x := fun s x hx => surfaceStep_of_notMem hx
  set c := D.curve i
  set e := endParam β
  set P := paramDomain true
  set U := fun t => R.coords (c t) 0
  have heP : e ∈ P := endParam_mem_paramDomain β
  have hx : c e ∈ R.coords.source := (hev.self_of_nhdsWithin heP).1
  have hsec := hg.2.2.2 hclosed
  have hsec' := hg'.2.2.2 hclosed
  have hUe : U e = R.a := by
    show R.coords (c e) 0 = R.a
    rw [hvert]
    exact congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) (R.coords.right_inv
      (R.closedBand_subset_target
      (show planePoint R.a (R.lo R.a) ∈ R.closedBand from hsec.1 ▸ hg.mem_closedBand
        (left_mem_Icc.2 R.lt.le))))
  have hat : R.coords.invFun (planePoint R.a (g R.a)) = R.vertex := by rw [hsec.1]; rfl
  have hpt : ∀ s, ∀ t, c t ∈ R.coords.source → U t ∈ Icc R.a R.b →
      R.coords (c t) = planePoint (U t) (g (U t)) → U t < R.b →
      F s (c t) = R.coords.invFun (planePoint (U t)
        (g (U t) + Real.smoothTransition s * (g' (U t) - g (U t)))) := by
    intro s t h1 h2 h3 h4
    rcases eq_or_lt_of_le h2.1 with hua | hua
    · have hct : c t = R.vertex := by
        rw [← hat, ← R.coords.left_inv h1]; exact congrArg _ (h3.trans (by rw [← hua]))
      rw [hFid s _ fun h => (R.carrier_subset_freePoints h).2
        (hct ▸ hvert ▸ D.isTransverse.end_mem_marked hi β), hct, ← hua, hsec.1, hsec'.1, sub_self,
        mul_zero, add_zero]
      rfl
    · have hmem : c t ∈ R.carrier := by
        rw [R.carrier_eq]
        exact ⟨h1, by rw [mem_preimage, h3]; exact hg.mem_band ⟨hua, h4⟩⟩
      refine (R.openCoords.extend_of_mem (openCoords_source R ▸ hmem)).trans ?_
      show R.coords.invFun (R.stepMap g g' τ s (R.coords (c t))) = _
      rw [h3, h.stepMap_graph s ⟨hua, h4⟩]
  have hgood : ∀ᶠ t in 𝓝[P] e, U t ∈ Icc R.a R.b ∧ ∀ s, F s (c t) = R.coords.invFun
      (planePoint (U t) (g (U t) + Real.smoothTransition s * (g' (U t) - g (U t)))) := by
    filter_upwards [hev, hU.continuousWithinAt.eventually_lt_const (hUe.trans_lt R.lt)] with t ht
      ht'
    exact ⟨ht.2.1, fun s => hpt s t ht.1 ht.2.1 ht.2.2 ht'⟩
  obtain ⟨V, hV, hVsub⟩ := eventually_iff_exists_mem.1 hgood
  have htgt : ∀ t ∈ V, ∀ s, planePoint (U t)
      (g (U t) + Real.smoothTransition s * (g' (U t) - g (U t))) ∈ R.coords.target := fun t ht s =>
    R.closedBand_subset_target ((hg.combination hg' ⟨Real.smoothTransition.nonneg s,
      Real.smoothTransition.le_one s⟩).mem_closedBand (hVsub t ht).1)
  have hUsm : ContDiffWithinAt ℝ ∞ U P e := by
    have h := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := ∞)).contMDiff
      _).comp_contMDiffWithinAt
      e ((R.coords.contMDiffOn_toFun.contMDiffAt (R.coords.open_source.mem_nhds
        hx)).comp_contMDiffWithinAt
        e (hsm e heP))
    exact contMDiffWithinAt_iff_contDiffWithinAt.1 h
  have hpath : ∀ s₀, ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
      (fun p : ℝ × ℝ => F p.1 (c p.2)) (univ ×ˢ P) (s₀, e) := by
    intro s₀
    have hW' : (univ : Set ℝ) ×ˢ (P ∩ V) ∈ 𝓝[univ ×ˢ P] (s₀, e) := by
      rw [nhdsWithin_prod_eq]
      exact prod_mem_prod (by simp) (inter_mem self_mem_nhdsWithin hV)
    have hU2 : ContDiffWithinAt ℝ ∞ (fun p : ℝ × ℝ => U p.2) (univ ×ˢ (P ∩ V)) (s₀, e) :=
      hUsm.comp (s₀, e) contDiffWithinAt_snd fun p hp => hp.2.1
    have hmU : MapsTo (fun p : ℝ × ℝ => U p.2) (univ ×ˢ (P ∩ V)) (Icc R.a R.b) :=
      fun p hp => (hVsub _ hp.2.2).1
    have hmemU : U e ∈ Icc R.a R.b := by rw [hUe]; exact left_mem_Icc.2 R.lt.le
    have h1 := (hg.1 _ hmemU).comp (s₀, e) hU2 hmU
    have h2 := (hg'.1 _ hmemU).comp (s₀, e) hU2 hmU
    have hP2 : ContDiffWithinAt ℝ ∞ (fun p : ℝ × ℝ => planePoint (U p.2)
        (g (U p.2) + Real.smoothTransition p.1 * (g' (U p.2) - g (U p.2))))
        (univ ×ˢ (P ∩ V)) (s₀, e) := by
      refine contDiffWithinAt_euclidean.2 fun k => ?_
      fin_cases k
      · simpa using hU2
      · simpa using h1.add (((Real.smoothTransition.contDiff.comp
          contDiff_fst).contDiffWithinAt).mul
          (h2.sub h1))
    have h3 := hP2.contMDiffWithinAt.comp (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (s₀, e)
      (f := fun p : ℝ × ℝ => (p.1, p.2))
      (contMDiffWithinAt_fst.prodMk_space contMDiffWithinAt_snd) (mapsTo_id _)
    refine (((R.coords.contMDiffOn_invFun _ (htgt e (mem_of_mem_nhdsWithin heP hV) s₀)).comp
      (s₀, e) (f := fun p : ℝ × ℝ => planePoint (U p.2)
        (g (U p.2) + Real.smoothTransition p.1 * (g' (U p.2) - g (U p.2)))) h3
      fun p hp => htgt _ hp.2.2 _).mono_of_mem_nhdsWithin hW').congr_of_eventuallyEq
      (eventually_of_mem hW' fun p hp => (hVsub _ hp.2.2).2 _)
      ((hVsub e (mem_of_mem_nhdsWithin heP hV)).2 s₀)
  refine ⟨hpath s, ?_⟩
  have hfix : F s (c e) = c e := surfaceStep_end hi β s
  have hcm : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t => F s (c t)) P e :=
    (hpath s).comp e (f := fun t : ℝ => (s, t))
      (contMDiffWithinAt_const.prodMk contMDiffWithinAt_id) fun t ht => ⟨trivial, ht⟩
  have hder : HasDerivWithinAt (fun t => R.coords (F s (c t))) (d • planePoint 1 (slope s)) P e :=
    by
    have hmU : MapsTo U (P ∩ V) (Icc R.a R.b) := fun t ht => (hVsub t ht.2).1
    have hgd : HasDerivWithinAt (fun u => g u + Real.smoothTransition s * (g' u - g u)) (slope s)
        (Icc R.a R.b) (U e) := by
      rw [hUe]
      exact hg.hasDerivWithinAt.add
        ((hg'.hasDerivWithinAt.sub hg.hasDerivWithinAt).const_mul _)
    have h := hasDerivWithinAt_planePoint (hU.mono inter_subset_left)
      (hgd.comp e (hU.mono inter_subset_left) hmU)
    rw [planePoint_smul, mul_one, mul_comm]
    refine ((hasDerivWithinAt_inter' hV).1 h).congr_of_eventuallyEq
      (eventually_of_mem hV fun t ht => ?_) ?_
    · exact (congrArg R.coords ((hVsub t ht).2 s)).trans (R.coords.right_inv (htgt t ht s))
    · exact (congrArg R.coords ((hVsub e (mem_of_mem_nhdsWithin heP hV)).2 s)).trans
        (R.coords.right_inv (htgt e (mem_of_mem_nhdsWithin heP hV) s))
  have := differential_endVelocity R.coords (c := fun t => F s (c t)) hcm
    (show F s (c e) ∈ _ from hfix.symm ▸ hx) hder
  rw [smul_smul] at this
  rw [show R.coords.differential (F s (c (endParam β))) = R.coords.differential R.vertex by
    rw [show F s (c (endParam β)) = R.vertex from hfix.trans hvert]] at this
  exact this

/-- At the other ends nothing changes. -/
lemma still_end {i : Fin D.numCurves} (hi : D.isArc i = true) (β : Bool)
    (hev : ∀ᶠ t in 𝓝[paramDomain true] (endParam β), D.curve i t ∉ R.carrier) (s : ℝ) :
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
        (fun p : ℝ × ℝ => R.surfaceStep g g' τ p.1 (D.curve i p.2)) (univ ×ˢ paramDomain true)
        (s, endParam β) ∧
      endVelocity S (fun t => R.surfaceStep g g' τ s (D.curve i t)) β =
        endVelocity S (D.curve i) β := by
  set F := R.surfaceStep g g' τ
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (D.curve i) (paramDomain true) := by
    have := D.isTransverse.contMDiffOn i
    rwa [hi] at this
  have hFid : ∀ s, ∀ x ∉ R.carrier, F s x = x := fun s x hx => surfaceStep_of_notMem hx
  have hfix : F s (D.curve i (endParam β)) = D.curve i (endParam β) := surfaceStep_end hi β s
  refine ⟨?_, ?_⟩
  · have hlim : Tendsto Prod.snd (𝓝[univ ×ˢ paramDomain true] (s, endParam β))
        (𝓝[paramDomain true] (endParam β)) := by
      rw [nhdsWithin_prod_eq]; exact tendsto_snd
    exact ((hsm _ (endParam_mem_paramDomain β)).comp (s, endParam β)
      (f := fun p : ℝ × ℝ => p.2) contMDiffWithinAt_snd fun p hp => hp.2).congr_of_eventuallyEq
      ((hlim.eventually hev).mono fun p hp => hFid _ _ hp) hfix
  · have he : (fun t => F s (D.curve i t)) =ᶠ[𝓝[paramDomain true] (endParam β)] D.curve i :=
      hev.mono fun t ht => hFid s _ ht
    rw [endVelocity, endVelocity, curveVelocityWithin, curveVelocityWithin,
      he.mfderivWithin_eq hfix]
    rfl

/-- A still end has no direction of a moved one. -/
lemma false_of_common_direction {F : ℝ → S.carrier → S.carrier} {i j : Fin D.numCurves} {α β :
    Bool} {s r k : ℝ}
    {σ : ℝ} (hαβ : D.curve i (endParam α) = D.curve j (endParam β)) (hr : 0 < r)
    (hsame : endVelocity S (fun t => F s (D.curve i t)) α = endVelocity S (D.curve i) α)
    (hout : ∀ᶠ t in 𝓝[paramDomain true] (endParam α), D.curve i t ∉ R.carrier)
    (hvj : D.curve j (endParam β) = R.vertex)
    (hk : 0 < (bif β then (-1 : ℝ) else 1) * k)
    (hmv : R.coords.differential R.vertex (endVelocity S (fun t => F s (D.curve j t)) β) =
      ((bif β then (-1 : ℝ) else 1) * k) • planePoint 1 σ)
    (hσ : σ ∈ Ioo (derivWithin R.lo (Icc R.a R.b) R.a) (derivWithin R.hi (Icc R.a R.b) R.a))
    (hcl : R.lo R.a = R.hi R.a)
    (hv : endVelocity S (fun t => F s (D.curve i t)) α =
      r • endVelocity S (fun t => F s (D.curve j t)) β)
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (D.curve i) (paramDomain true)) : False := by
  have hvi : D.curve i (endParam α) = R.vertex := hαβ.trans hvj
  have hat : planePoint R.a (R.lo R.a) ∈ R.closedBand := ⟨by simpa using R.lt.le, by simp [hcl]⟩
  have hx : D.curve i (endParam α) ∈ R.coords.source :=
    mem_of_eq_of_mem hvi (R.coords.map_target (R.closedBand_subset_target hat))
  have hcd := PlaneCoords.hasDerivWithinAt_comp hsm (endParam_mem_paramDomain α) hx
  set sgn : ℝ := bif α then -1 else 1
  set k' : ℝ := (bif β then (-1 : ℝ) else 1) * k
  have hsgn : sgn * sgn = 1 := by cases α <;> simp [sgn]
  have hvel : R.coords.differential R.vertex (endVelocity S (D.curve i) α) =
      (r * k') • planePoint 1 σ := by
    rw [← hsame, hv]
    exact (map_smul _ _ _).trans (by rw [hmv, smul_smul])
  have hvel' : R.coords.differential (D.curve i (endParam α))
      (curveVelocityWithin S true (D.curve i) (endParam α)) = (sgn * (r * k')) • planePoint 1 σ :=
        by
    rw [hvi, ← smul_smul, ← hvel, endVelocity]
    refine Eq.trans ?_ (congrArg (sgn • ·) (map_smul _ _ _).symm)
    rw [smul_smul, hsgn, one_smul]
  rw [hvel'] at hcd
  have hin := R.eventually_mem_carrier hcl (hsm.continuousOn _ (endParam_mem_paramDomain α)) hvi
    hcd (by rw [← mul_assoc, hsgn, one_mul]; exact mul_pos hr hk) hσ
  have hne : (𝓝[paramDomain true \ {endParam α}] (endParam α)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    cases α <;> simp [endParam, paramDomain]
  obtain ⟨t, h1, h2⟩ :=
    (hin.and (hout.filter_mono (nhdsWithin_mono _ sdiff_subset))).exists
  exact h2 h1

end GraphRegion

end Canon.MarkedSurface

end

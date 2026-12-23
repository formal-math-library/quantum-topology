/-
The node of a field continuing a field of the face.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Exists
import Canon.Trisection.Proofs.Node.FaceField

/-!
# The node of a diagram field

A field of a diagram leaves the face invariant, so the orbits into one of its saddles reach it
within the face and cross the cut on the surface, at the points of one curve of the last colour.
So the cut along the first opened piece has a node for the field.

## Main results

* `HandleCalculus.IsFaceMap.flow_mem`: the flow of a face field keeps the side.
* `HandleCalculus.IsFaceMap.flow_apply`: the flow of a diagram field continues it.
* `HandleCalculus.IsDiagramField.eventually_mem_face`: orbits into a saddle lie in the face at the end.
* `HandleCalculus.IsDiagramField.exists_fieldNode`: the node and its descending circles.
-/

open Set Filter Metric Topology Function
open Canon (IsFlowOf IsFlowCut IsLinearZero differential)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

variable {T : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
  {Φ : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → X.carrier} {piece : Fin 3 → Set X.carrier}
  {c : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → (PieceSplitting.boundary (T.k 1)).carrier}
  {A U : Set (PieceSplitting.boundary (T.k 1)).carrier}
  {J : (PieceSplitting.boundary (T.k 1)).carrier → X.carrier}
  {ψ : (PieceSplitting.boundary (T.k 1)).carrier → ℝ}
  {V : (PieceSplitting.boundary (T.k 1)).carrier → EuclideanSpace ℝ (Fin 3)}
  {φ : ℝ → (PieceSplitting.boundary (T.k 1)).carrier → (PieceSplitting.boundary (T.k 1)).carrier}
  {p : Fin T.genus → (PieceSplitting.boundary (T.k 1)).carrier}
  {τ : X.carrier → ℝ} {Z : X.carrier → EuclideanSpace ℝ (Fin 4)}
  {χ : ℝ → X.carrier → X.carrier}

namespace IsFaceMap

variable (hJ : IsFaceMap T Φ piece c A U J)
include hJ

/-- The side is closed. -/
theorem isClosed : IsClosed A := by
  refine closure_subset_iff_isClosed.1 ?_
  rw [closure_eq_self_union_frontier, hJ.frontier_eq]
  rintro y (hy | ⟨x, rfl⟩)
  exacts [hy, (hJ.mem_iff x 0).2 (by simp)]

/-- The map is smooth at the points of the side. -/
theorem contMDiffAt {y : (PieceSplitting.boundary (T.k 1)).carrier} (hy : y ∈ A) :
    ContMDiffAt (𝓡 3) (𝓡 4) ∞ J y :=
  hJ.contMDiffOn.contMDiffAt (hJ.isOpen.mem_nhds (hJ.subset hy))

/-- The surface goes to the centre of the tube. -/
theorem apply_center (x : T.surface.carrier) : J (c (x, 0)) = Φ (x, 0) := by
  rw [hJ.apply_surface]
  simp [shrink]

/-- The flow of a field of the face keeps the side. -/
theorem flow_mem (hV : IsFaceField T c A ψ V φ p)
    {y : (PieceSplitting.boundary (T.k 1)).carrier} (hy : y ∈ A) {t : ℝ} (ht : 0 ≤ t) :
    φ t y ∈ A := by
  have hc : Continuous fun s => φ s y :=
    hV.isFlow.continuous.comp (continuous_id.prodMk continuous_const)
  have hclosed : IsClosed {s | φ s y ∈ A} := hJ.isClosed.preimage hc
  refine (hclosed.inter isClosed_Icc).Icc_subset_of_forall_exists_gt (a := 0) (b := t)
    (by rw [mem_ofPred_eq, hV.isFlow.map_zero]; exact hy) ?_ ⟨ht, le_rfl⟩
  rintro s ⟨hs : φ s y ∈ A, -⟩ b (hb : s < b)
  suffices ∀ᶠ v in 𝓝[>] s, φ v y ∈ A by
    obtain ⟨v, hv, hvI⟩ := (this.and (Ioc_mem_nhdsGT hb)).exists
    exact ⟨v, hv, hvI⟩
  by_cases hi : φ s y ∈ interior A
  · exact nhdsWithin_le_nhds ((hc.tendsto s).eventually (mem_interior_iff_mem_nhds.1 hi))
  obtain ⟨x, hx : c (x, 0) = φ s y⟩ := hJ.frontier_eq.subset (hJ.isClosed.frontier_eq.ge ⟨hs, hi⟩)
  -- the coordinate across the surface falls along the orbit
  have hl := hJ.isLocalDiffeomorph (x, 0)
  set L := hl.localInverse
  set ρ : (PieceSplitting.boundary (T.k 1)).carrier → ℝ := fun z => (L z).2 0
  have hxs : φ s y ∈ L.source := hx ▸ hl.localInverse_mem_source
  have hρ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) ρ (c (x, 0)) :=
    ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).mdifferentiableAt.comp
      (c (x, 0)) (mdifferentiableAt_snd.comp (c (x, 0))
        ((hl.contmdiffOn_localInverse.contMDiffAt
          (hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source)).mdifferentiableAt
            (by simp))))
  have hrate : differential (𝓡 3) 𝓘(ℝ, ℝ) ρ (c (x, 0)) (V (c (x, 0))) < 0 := by
    obtain ⟨u, hu⟩ := (hl.mfderivToContinuousLinearEquiv (by simp)).surjective (V (c (x, 0)))
    refine lt_of_eq_of_lt ?_ (hV.inward x u hu)
    have h1 := mfderiv_comp (x, (0 : EuclideanSpace ℝ (Fin 1))) hρ
      (hl.mdifferentiableAt (by simp))
    have he : ρ ∘ c =ᶠ[𝓝 (x, 0)]
        fun q : T.surface.carrier × EuclideanSpace ℝ (Fin 1) => q.2 0 := by
      filter_upwards [hl.localInverse_eventuallyEq_left] with q hq
      show (L (c q)).2 0 = _
      rw [show L (c q) = q from hq]
    rw [he.mfderiv_eq] at h1
    have h2 := DFunLike.congr_fun h1 u
    refine ((congrArg (differential (𝓡 3) 𝓘(ℝ, ℝ) ρ (c (x, 0))) hu.symm).trans h2.symm).trans ?_
    rw [show (fun q : T.surface.carrier × EuclideanSpace ℝ (Fin 1) => q.2 0) =
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) ∘ Prod.snd from rfl,
      mfderiv_comp _ (ContinuousLinearMap.mdifferentiableAt _) mdifferentiableAt_snd,
      mfderiv_eq_fderiv, ContinuousLinearMap.fderiv, mfderiv_snd]
    rfl
  have hder : HasDerivAt (fun v => ρ (φ v y))
      (differential (𝓡 3) 𝓘(ℝ, ℝ) ρ (φ s y) (V (φ s y))) s := by
    have h := (hx ▸ hρ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) ρ (φ s y)).hasMFDerivAt.comp s
      (hV.isFlow.isIntegralCurve y s)
    rw [hasMFDerivAt_iff_hasFDerivAt] at h
    have h1 : HasFDerivAt (fun v => ρ (φ v y)) ((differential (𝓡 3) 𝓘(ℝ, ℝ) ρ (φ s y)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (V (φ s y)))) s := h
    simpa using h1.hasDerivAt
  have h0 : ρ (φ s y) = 0 := by
    rw [← hx]
    show (L (c (x, 0))).2 0 = 0
    rw [show L (c (x, 0)) = (x, 0) from hl.localInverse_eventuallyEq_left.self_of_nhds]
    simp
  filter_upwards [((hasDerivAt_iff_tendsto_slope.1 hder).mono_left
      (nhdsWithin_mono s fun v (hv : s < v) => (hv.ne' : v ≠ s))).eventually
      (eventually_lt_nhds (hx ▸ hrate)), self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((hc.tendsto s).eventually
      (hl.localInverse_open_source.mem_nhds hxs)),
    nhdsWithin_le_nhds ((hc.tendsto s).eventually
      (hx ▸ hl.localInverse_eventuallyEq_right : ∀ᶠ z in 𝓝 (φ s y), c (L z) = z))]
    with v hv (hsv : s < v) hvs hvc
  rw [slope_def_field, h0, sub_zero] at hv
  have hneg : ρ (φ v y) < 0 := by
    by_contra hge
    exact absurd (div_nonneg (not_lt.1 hge) (sub_pos.2 hsv).le) hv.not_ge
  rw [← hvc]
  exact (hJ.mem_iff _ _).2 hneg.le

/-- On the side the flow of a diagram field is the flow of the field of the face. -/
theorem flow_apply (hV : IsFaceField T c A ψ V φ p) (hZ : IsDiagramField T τ A J V p Z χ)
    {y : (PieceSplitting.boundary (T.k 1)).carrier} (hy : y ∈ A) {t : ℝ} (ht : 0 ≤ t) :
    χ t (J y) = J (φ t y) := by
  rcases ht.eq_or_lt with rfl | ht'
  · rw [hZ.isFlow.map_zero, hV.isFlow.map_zero]
  set a : ℝ := t / 2
  have ha : a ∈ Ioo (0 : ℝ) t := ⟨half_pos ht', half_lt_self ht'⟩
  have hmem : ∀ s ∈ Icc (0 : ℝ) t, φ s y ∈ A := fun s hs => hJ.flow_mem hV hy hs.1
  have hcurve : IsMIntegralCurveOn (I := 𝓡 4) (fun s => J (φ s y)) (fun z => Z z) (Ioo 0 t) := by
    intro s hs
    refine ((((hJ.contMDiffAt (hmem s (Ioo_subset_Icc_self hs))).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp s (hV.isFlow.isIntegralCurve y s)).congr_mfderiv
        ?_).hasMFDerivWithinAt
    refine ContinuousLinearMap.ext fun (r : ℝ) => ?_
    show mfderiv (𝓡 3) (𝓡 4) J (φ s y) (r • V (φ s y)) = r • Z (J (φ s y))
    rw [hZ.apply_face _ (hmem s (Ioo_subset_Icc_self hs))]
    exact (mfderiv (𝓡 3) (𝓡 4) J (φ s y)).map_smul r _
  have hχ : IsMIntegralCurveOn (I := 𝓡 4) (fun s => χ (s - a) (J (φ a y))) (fun z => Z z)
      (Ioo 0 t) :=
    ((isMIntegralCurve_comp_sub (dt := a)).2 (hZ.isFlow.isIntegralCurve _)).isMIntegralCurveOn _
  have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless ha
    (hZ.contMDiff_field.of_le (by simp)) hcurve hχ (by simp [hZ.isFlow.map_zero])
  have heq' : EqOn (fun s => J (φ s y)) (fun s => χ (s - a) (J (φ a y))) (Icc 0 t) := by
    refine heq.of_subset_closure (fun s hs => ?_) ((hZ.isFlow.continuous.comp
      ((continuous_id.sub continuous_const).prodMk continuous_const)).continuousOn)
      Ioo_subset_Icc_self (closure_Ioo ht'.ne).ge
    exact (ContinuousAt.comp (f := fun v => φ v y) (hJ.contMDiffAt (hmem s hs)).continuousAt
      (hV.isFlow.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousAt).continuousWithinAt
  have e0 : J y = χ (0 - a) (J (φ a y)) := by
    simpa [hV.isFlow.map_zero] using heq' (left_mem_Icc.2 ht)
  have e1 : J (φ t y) = χ (t - a) (J (φ a y)) := heq' (right_mem_Icc.2 ht)
  rw [e1, e0, ← hZ.isFlow.map_add, show t + (0 - a) = t - a by ring]

end IsFaceMap

/-- An orbit tending to a saddle lies in the face at the end. -/
theorem IsDiagramField.eventually_mem_face (hZ : IsDiagramField T τ A J V p Z χ)
    (hV : IsFaceField T c A ψ V φ p) {z : X.carrier} {i : Fin T.genus}
    (hz : Tendsto (fun t => χ t z) atTop (𝓝 (J (p i)))) :
    ∃ a : ℝ → (PieceSplitting.boundary (T.k 1)).carrier, Tendsto a atTop (𝓝 (p i)) ∧
      ∀ᶠ t in atTop, a t ∈ A ∧ χ t z = J (a t) := by
  obtain ⟨hpA, hp2⟩ := hV.saddle i
  have hint : p i ∈ interior A := (hV.zero _ hpA hp2.field_eq_zero).1
  obtain ⟨θ, hθ, hθJ, hθZ⟩ := hZ.exists_chart i
  obtain ⟨Ψ, hΨ, heqΨ⟩ := id hθ
  set L := hθ.localInverse
  have hθ0 : θ (p i, 0) = J (p i) := hθJ.self_of_nhds
  have hL0 : L (J (p i)) = (p i, 0) := by
    rw [← hθ0]
    exact hθ.localInverse_eventuallyEq_left.self_of_nhds
  have hLs : L.source ∈ 𝓝 (J (p i)) :=
    hθ0 ▸ hθ.localInverse_open_source.mem_nhds hθ.localInverse_mem_source
  have hLc : ContinuousAt L (J (p i)) :=
    (hθ.contmdiffOn_localInverse.contMDiffAt hLs).continuousAt
  have hLl : Tendsto (fun t => L (χ t z)) atTop (𝓝 (p i, 0)) := hL0 ▸ hLc.tendsto.comp hz
  set g : ℝ → ℝ := fun t => (L (χ t z)).2
  have hg0 : Tendsto g atTop (𝓝 0) := (continuous_snd.tendsto _).comp hLl
  -- the normal coordinate grows exponentially
  have hev : ∀ᶠ t in atTop, HasDerivAt g (g t) t := by
    filter_upwards [hz.eventually hLs, hz.eventually (hθ0 ▸ hθ.localInverse_eventuallyEq_right :
        ∀ᶠ x in 𝓝 (J (p i)), θ (L x) = x),
      hLl.eventually hθ.localInverse_eventuallyEq_left.eventuallyEq_nhds,
      hLl.eventually hθZ,
      hLl.eventually (Ψ.open_source.mem_nhds hΨ)]
      with t hts htr htl htZ htt
    have hLd : MDifferentiableAt (𝓡 4) ((𝓡 3).prod 𝓘(ℝ, ℝ)) L (χ t z) :=
      (hθ.contmdiffOn_localInverse.contMDiffAt
        (hθ.localInverse_open_source.mem_nhds hts)).mdifferentiableAt (by simp)
    have hη : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (fun x => (L x).2) (χ t z) :=
      mdifferentiableAt_snd.comp _ hLd
    have hval : differential (𝓡 4) 𝓘(ℝ, ℝ) (fun x => (L x).2) (χ t z) (Z (χ t z)) = g t := by
      have hθd : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) θ (L (χ t z)) :=
        ((IsLocalDiffeomorphAt.contMDiffAt ⟨Ψ, htt, heqΨ⟩).mdifferentiableAt (by simp))
      have key : ∀ x, x = χ t z → differential (𝓡 4) 𝓘(ℝ, ℝ) (fun x => (L x).2) x (Z x) =
          differential (𝓡 4) 𝓘(ℝ, ℝ) (fun x => (L x).2) (χ t z) (Z (χ t z)) := by
        rintro x rfl; rfl
      rw [← key _ htr, htZ]
      have h1 := mfderiv_comp (L (χ t z))
        (g := fun x => (L x).2) (by rw [htr]; exact hη) hθd
      have he : (fun x => (L x).2) ∘ θ =ᶠ[𝓝 (L (χ t z))] Prod.snd := by
        filter_upwards [htl] with w hw
        show (L (θ w)).2 = w.2
        rw [show L (θ w) = w from hw]
      rw [he.mfderiv_eq, mfderiv_snd] at h1
      exact (DFunLike.congr_fun h1 _).symm
    have h := hη.hasMFDerivAt.comp t (hZ.isFlow.isIntegralCurve z t)
    rw [hasMFDerivAt_iff_hasFDerivAt] at h
    have h2 : HasFDerivAt g ((differential (𝓡 4) 𝓘(ℝ, ℝ) (fun x => (L x).2) (χ t z)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (Z (χ t z)))) t := h
    refine h2.hasDerivAt.congr_deriv ?_
    show differential (𝓡 4) 𝓘(ℝ, ℝ) (fun x => (L x).2) (χ t z) ((1 : ℝ) • Z (χ t z)) = g t
    rw [one_smul, hval]
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 hev
  have hzero : ∀ a, t₀ ≤ a → g a = 0 := by
    intro a ha
    have hgrow : ∀ b, a ≤ b → |g a| ≤ |g b| := fun b hb => by
      have hk : ∀ v ∈ Icc a b, HasDerivAt (fun v => g v * Real.exp (-v)) 0 v := fun v hv => by
        refine ((ht₀ v (ha.trans hv.1)).mul ((hasDerivAt_neg v).exp)).congr_deriv ?_
        ring
      have hconst := constant_of_has_deriv_right_zero
        (fun v hv => (hk v hv).continuousAt.continuousWithinAt)
        (fun v hv => (hk v (Ico_subset_Icc_self hv)).hasDerivWithinAt) b (right_mem_Icc.2 hb)
      have hb' : g b = g a * Real.exp (b - a) := by
        have e := congrArg (· * Real.exp b) hconst
        simp only [mul_assoc, ← Real.exp_add] at e
        rw [neg_add_cancel, Real.exp_zero, mul_one] at e
        rw [e, show b - a = -a + b by ring]
      rw [hb', abs_mul, Real.abs_exp]
      exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by linarith))
    exact abs_nonpos_iff.1 (ge_of_tendsto (by simpa using hg0.abs)
      (eventually_atTop.2 ⟨a, hgrow⟩))
  refine ⟨fun t => (L (χ t z)).1, (continuous_fst.tendsto _).comp hLl, ?_⟩
  have ha1 : Tendsto (fun t => (L (χ t z)).1) atTop (𝓝 (p i)) :=
    (continuous_fst.tendsto _).comp hLl
  filter_upwards [eventually_ge_atTop t₀, ha1.eventually (mem_interior_iff_mem_nhds.1 hint),
    ha1.eventually hθJ, hz.eventually (hθ0 ▸ hθ.localInverse_eventuallyEq_right :
        ∀ᶠ x in 𝓝 (J (p i)), θ (L x) = x)] with t ht htA htJ htr
  refine ⟨htA, ?_⟩
  rw [← htJ, ← hzero t ht]
  exact htr.symm

namespace IsDiagramField

variable (hZ : IsDiagramField T τ A J V p Z χ) (h : IsDiagramTube T X Φ piece)
  (hJ : IsFaceMap T Φ piece c A U J) (hV : IsFaceField T c A ψ V φ p)
include hZ h hJ hV

omit h in
/-- An orbit tending to a saddle is that saddle or passes through its circle on the surface. -/
theorem eq_or_exists_cross [T2Space X.carrier] {z : X.carrier} {i : Fin T.genus}
    (hz : Tendsto (fun t => χ t z) atTop (𝓝 (J (p i)))) :
    z = J (p i) ∨ ∃ x ∈ range (T.curve 2 i), ∃ t, χ t z = Φ (x, 0) := by
  obtain ⟨a, ha, hev⟩ := hZ.eventually_mem_face hV hz
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 hev
  obtain ⟨hy, hyz⟩ := ht₀ t₀ le_rfl
  set y := a t₀
  have hflow : ∀ s, 0 ≤ s → φ s y = a (s + t₀) := fun s hs => by
    obtain ⟨hsA, hsz⟩ := ht₀ (s + t₀) (le_add_of_nonneg_left hs)
    refine hJ.injOn (hJ.subset (hJ.flow_mem hV hy hs)) (hJ.subset hsA) ?_
    rw [← hJ.flow_apply hV hZ hy hs, ← hyz, ← hZ.isFlow.map_add, hsz]
  have hlim : Tendsto (fun s => φ s y) atTop (𝓝 (p i)) :=
    (ha.comp (tendsto_atTop_add_const_right _ t₀ tendsto_id)).congr'
      ((eventually_ge_atTop 0).mono fun s hs => (hflow s hs).symm)
  by_cases hall : ∀ s, φ s y ∈ A
  · refine Or.inl ?_
    have hfix : χ (-t₀) (J (p i)) = J (p i) :=
      hZ.isFlow.eq_self_of_field_eq_zero hZ.contMDiff_field
        ((hZ.two_iff _).2 ⟨i, rfl⟩).field_eq_zero _
    rw [hV.eq_of_tendsto y (p i) hall (hV.saddle i).2 hlim] at hyz
    rw [← hfix, ← hyz, hZ.isFlow.neg_apply]
  push Not at hall
  obtain ⟨s₁, hs₁⟩ := hall
  refine Or.inr ?_
  set S : Set ℝ := {s | φ s y ∈ A}
  have hc : Continuous fun s => φ s y :=
    hV.isFlow.continuous.comp (continuous_id.prodMk continuous_const)
  have hSc : IsClosed S := hJ.isClosed.preimage hc
  have hup : ∀ s ∈ S, ∀ t, s ≤ t → t ∈ S := fun s hs t hst => by
    have := hJ.flow_mem hV hs (sub_nonneg.2 hst)
    rwa [← hV.isFlow.map_add, sub_add_cancel] at this
  have hbdd : BddBelow S := ⟨s₁, fun s hs => le_of_lt (not_le.1 fun hle => hs₁ (hup s hs s₁ hle))⟩
  have h0 : (0 : ℝ) ∈ S := by
    show φ 0 y ∈ A
    rw [hV.isFlow.map_zero]
    exact hy
  set s₀ := sInf S
  have hs₀ : φ s₀ y ∈ A := hSc.csInf_mem ⟨0, h0⟩ hbdd
  have hs0 : s₀ ≤ 0 := csInf_le hbdd h0
  have hni : φ s₀ y ∉ interior A := fun hi => by
    have hev : ∀ᶠ v in 𝓝[<] s₀, v ∈ S := nhdsWithin_le_nhds ((hc.tendsto s₀).eventually
      (mem_interior_iff_mem_nhds.1 hi))
    obtain ⟨v, hv, hvlt⟩ := (hev.and eventually_mem_nhdsWithin).exists
    exact absurd (csInf_le hbdd hv) (not_le.2 hvlt)
  obtain ⟨x, hx : c (x, 0) = φ s₀ y⟩ :=
    hJ.frontier_eq.subset (hJ.isClosed.frontier_eq.ge ⟨hs₀, hni⟩)
  refine ⟨x, (hV.tendsto_iff i x).1 ?_, s₀ + t₀, ?_⟩
  · rw [hx]
    refine (hlim.comp (tendsto_atTop_add_const_right _ s₀ tendsto_id)).congr fun t => ?_
    exact hV.isFlow.map_add t s₀ y
  · have e : χ (-s₀) (J (φ s₀ y)) = J y := by
      rw [hJ.flow_apply hV hZ hs₀ (neg_nonneg.2 hs0), hV.isFlow.neg_apply]
    rw [hZ.isFlow.map_add, hyz, ← e, hZ.isFlow.apply_neg, ← hx, hJ.apply_center]

/-- **The node of a diagram field.** -/
theorem exists_fieldNode (hle : ∀ y, τ y ≤ 0 ↔ y ∈ openedPart Φ piece 0)
    (hlt : ∀ y, τ y < 0 ↔ y ∈ interior (openedPart Φ piece 0)) :
    ∃ N : Cerf.Node X.carrier, N.cut = τ ∧ Cerf.IsFieldNode Z χ N ∧
      ∀ i z, τ z = 0 → (Tendsto (fun t => χ t z) atTop (𝓝 (J (p i))) ↔
        ∃ x ∈ range (T.curve 2 i), Φ (x, 0) = z) := by
  have := h.compactSpace
  obtain ⟨f, hf, hps⟩ := hZ.exists_pseudoGradient
  have hsurf : ∀ x : T.surface.carrier, τ (Φ (x, 0)) = 0 := fun x => by
    have hx : Φ (x, 0) ∈ openedPart Φ piece 0 ∩ openedPart Φ piece 1 ∩ openedPart Φ piece 2 :=
      h.iInter_openedPart.ge ⟨(x, 0), ⟨mem_univ _, rfl⟩, rfl⟩
    refine le_antisymm ((hle _).2 hx.1.1) (not_lt.1 fun hneg => ?_)
    exact disjoint_left.1 (h.disjoint_interior_openedPart (show (0 : Fin 3) ≠ 1 by decide))
      ((hlt _).1 hneg) hx.1.2
  have hzp : ∀ i, Z (J (p i)) = 0 := fun i => ((hZ.two_iff _).2 ⟨i, rfl⟩).field_eq_zero
  have hno : ∀ x a q i, IsLinearZero Z a i → 2 ≤ i → IsLinearZero Z q 2 →
      Tendsto (fun t => χ t x) atBot (𝓝 a) → Tendsto (fun t => χ t x) atTop (𝓝 q) → x = q := by
    intro x a q j ha hj hq hbot htop
    obtain ⟨i, rfl⟩ := (hZ.two_iff q).1 hq
    rcases hZ.eq_or_exists_cross hJ hV htop with e | ⟨x', -, t, ht⟩
    · exact e
    · exfalso
      have hcr : x ∈ IsFlowCut.crossed χ τ := ⟨t, by rw [ht, hsurf]⟩
      have := (hZ.neg_iff a j ha).1
        ((hZ.isFlowCut.mem_crossed_iff hZ.isFlow ha.field_eq_zero (hzp i) hbot htop).1 hcr).1
      omega
  obtain ⟨N, hN, hnode⟩ := Cerf.exists_isFieldNode_of_cut hps hf hZ.isFlow hZ.isLinearZero
    hZ.isFlowCut hZ.neg_iff hno
  refine ⟨N, hN, hnode, fun i z hz => ⟨fun htop => ?_, ?_⟩⟩
  · rcases hZ.eq_or_exists_cross hJ hV htop with e | ⟨x, hx, t, ht⟩
    · exact absurd (e ▸ hz) (hZ.isFlowCut.ne_zero_of_field_eq_zero (hzp i))
    · have ht0 : t = 0 := hZ.isFlowCut.eq_of_zero hZ.isFlow (x := z) (by rw [ht, hsurf])
        (by rwa [hZ.isFlow.map_zero])
      rw [ht0, hZ.isFlow.map_zero] at ht
      exact ⟨x, hx, ht.symm⟩
  · rintro ⟨x, hx, rfl⟩
    have hA : c (x, 0) ∈ A := (hJ.mem_iff x 0).2 (by simp)
    refine (((hJ.contMDiffAt (hV.saddle i).1).continuousAt.tendsto.comp
      ((hV.tendsto_iff i x).2 hx)).congr' ?_)
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [comp_apply, ← hJ.flow_apply hV hZ hA ht, hJ.apply_center]

end IsDiagramField

end HandleCalculus

end

import Canon.Geometry.Manifold.EmbeddedSubmanifoldWithCorners
import Canon.Lemmas.Links2.RegularDomain.FirstCoordinate
import Canon.Lemmas.Links2.RegularDomain.NormSq
import Canon.Published2.RegularDomain.Basic
import Canon.Published2.RegularDomain.DefiningFunction
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Tests of regular domains

* Properties of the charts and of the manifold with boundary that they form: it is smooth, the
  inclusion is an embedding with bijective differentials, maps into the domain are smooth exactly
  when they are smooth in `M`, and the boundary is the frontier of the domain.
* It is enough to have the charts at the points of the frontier.
* Examples: the regular sublevel sets, so the closed ball; all of `M`.
* Non-examples: an open ball; a point; a quadrant of the plane, because of its corner.
-/

namespace Published2.IsRegularDomain.Sanity

open Set Topology
open scoped ContDiff Manifold

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {D : Set M}

section Charts

variable {e e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
  (h : Submanifold.IsBoundarySliceChart e D 0 ∅) (h' : Submanifold.IsBoundarySliceChart e' D 0 ∅)
  (x₀ x₀' : D)

/-- Property.  The half-space chart has the coordinates of the chart of `M`. -/
theorem coe_halfSpaceChart {x : D} (hx : (x : M) ∈ e.source) :
    (𝓡∂ n) (halfSpaceChart h x₀ x) = e x :=
  (𝓡∂ n).right_inv (by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact ((h.mem_iff x hx).1 x.2).1)

/-- Property.  The inverse of the half-space chart is that of the chart of `M`. -/
theorem coe_halfSpaceChart_symm {y : EuclideanHalfSpace n} (hy : (𝓡∂ n) y ∈ e.target) :
    ((halfSpaceChart h x₀).symm y : M) = e.symm ((𝓡∂ n) y) := by
  have h1 := coe_halfSpaceChart h x₀ ((halfSpaceChart h x₀).map_target hy)
  rw [(halfSpaceChart h x₀).right_inv hy] at h1
  rw [h1, e.left_inv ((halfSpaceChart h x₀).map_target hy)]

private theorem contDiffOn_halfSpaceChart :
    ContDiffOn ℝ ∞ ((𝓡∂ n) ∘ (halfSpaceChart h x₀).symm ≫ₕ halfSpaceChart h' x₀' ∘ (𝓡∂ n).symm)
      ((𝓡∂ n).symm ⁻¹' ((halfSpaceChart h x₀).symm ≫ₕ halfSpaceChart h' x₀').source ∩
        range (𝓡∂ n)) := by
  have hc : ContDiffOn ℝ ∞ (e' ∘ e.symm) (e.symm ≫ₕ e').source := by
    have := (contDiffGroupoid ∞ (𝓡 n)).compatible_of_mem_maximalAtlas h.mem_maximalAtlas
      h'.mem_maximalAtlas
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at this
    simpa [contDiffPregroupoid] using this.1
  refine (hc.mono ?_).congr ?_
  · rintro y ⟨hy, z, rfl⟩
    rw [mem_preimage, (𝓡∂ n).left_inv] at hy
    have h2 : ((halfSpaceChart h x₀).symm z : M) ∈ e'.source := hy.2
    rw [coe_halfSpaceChart_symm h x₀ hy.1] at h2
    exact ⟨hy.1, h2⟩
  · rintro y ⟨hy, z, rfl⟩
    rw [mem_preimage, (𝓡∂ n).left_inv] at hy
    have h2 : ((halfSpaceChart h x₀).symm z : M) ∈ e'.source := hy.2
    simp only [Function.comp_apply, (𝓡∂ n).left_inv, OpenPartialHomeomorph.coe_trans]
    rw [coe_halfSpaceChart h' x₀' h2, coe_halfSpaceChart_symm h x₀ hy.1]

end Charts

/-- Property.  A regular domain is a smooth manifold with boundary. -/
theorem isManifold (hD : IsRegularDomain n D) :
    @IsManifold ℝ _ _ _ _ _ _ (𝓡∂ n) ∞ D _ hD.chartedSpace := by
  let := hD.chartedSpace
  refine isManifold_of_contDiffOn (𝓡∂ n) ∞ D ?_
  rintro _ _ ⟨e, h, x₀, rfl⟩ ⟨e', h', x₀', rfl⟩
  exact contDiffOn_halfSpaceChart h h' x₀ x₀'

/-- Property.  A map to a regular domain is smooth exactly when it is smooth as a map to `M`. -/
theorem contMDiffWithinAt_iff [IsManifold (𝓡 n) ∞ M] (hD : IsRegularDomain n D) {F G N : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    [TopologicalSpace N] [ChartedSpace G N] {f : N → D} {s : Set N} {y : N} :
    @ContMDiffWithinAt ℝ _ _ _ _ _ _ J N _ _ _ _ _ _ _ (𝓡∂ n) D _ hD.chartedSpace ∞ f s y ↔
      ContMDiffWithinAt J (𝓡 n) ∞ (fun z => (f z : M)) s y := by
  let := hD.chartedSpace
  have := isManifold hD
  obtain ⟨e, hye, he⟩ := hD.2 (f y) (f y).2
  have hφ : halfSpaceChart he (f y) ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ D :=
    IsManifold.subset_maximalAtlas ⟨e, he, f y, rfl⟩
  rw [contMDiffWithinAt_iff_target_of_mem_maximalAtlas hφ hye,
    contMDiffWithinAt_iff_target_of_mem_maximalAtlas (f := fun z => (f z : M))
      he.mem_maximalAtlas hye]
  have h1 : ContinuousWithinAt f s y ↔ ContinuousWithinAt (fun z => (f z : M)) s y :=
    Topology.IsInducing.subtypeVal.continuousWithinAt_iff
  rw [h1]
  refine and_congr_right fun hc => ?_
  refine Filter.EventuallyEq.contMDiffWithinAt_iff ?_ ?_
  · filter_upwards [hc.preimage_mem_nhdsWithin (e.open_source.mem_nhds hye)] with z hz
    exact coe_halfSpaceChart he (f y) hz
  · exact coe_halfSpaceChart he (f y) hye

private theorem contMDiff_val [IsManifold (𝓡 n) ∞ M] (hD : IsRegularDomain n D) :
    @ContMDiff ℝ _ _ _ _ _ _ (𝓡∂ n) D _ hD.chartedSpace _ _ _ _ _ (𝓡 n) M _ _ ∞
      (Subtype.val : D → M) := by
  let := hD.chartedSpace
  have := isManifold hD
  exact fun x => (contMDiffWithinAt_iff hD (f := id)).1 contMDiffAt_id

/-- Property.  The differential of the inclusion is bijective at every point, boundary points
included: the domain has the dimension of `M`. -/
theorem bijective_mfderiv_val [IsManifold (𝓡 n) ∞ M] (hD : IsRegularDomain n D) (x : D) :
    Function.Bijective (@mfderiv ℝ _ _ _ _ _ _ (𝓡∂ n) D _ hD.chartedSpace _ _ _ _ _ (𝓡 n) M _ _
      (Subtype.val : D → M) x) := by
  let := hD.chartedSpace
  have := isManifold hD
  obtain ⟨hxe, he⟩ := (hD.2 x x.2).choose_spec
  set e := (hD.2 x x.2).choose
  have h1 : (e.extend (𝓡 n)) ∘ (Subtype.val : D → M) =ᶠ[nhds x] extChartAt (𝓡∂ n) x := by
    filter_upwards [(e.open_source.preimage continuous_subtype_val).mem_nhds hxe] with y hy
    exact (coe_halfSpaceChart he x hy).symm
  have h2 : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (e.extend (𝓡 n)) (x : M) :=
    (e.contMDiffAt_extend he.mem_maximalAtlas hxe).mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt (𝓡∂ n) (𝓡 n) (Subtype.val : D → M) x :=
    (contMDiff_val hD).mdifferentiableAt (by simp)
  have h4 := isInvertible_mfderiv_extChartAt (I := 𝓡∂ n) (mem_extChartAt_source (I := 𝓡∂ n) x)
  rw [← h1.mfderiv_eq, mfderiv_comp x h2 h3] at h4
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    mfderiv (𝓡∂ n) (𝓡 n) (Subtype.val : D → M) x
  have h5 : Function.Injective L.toLinearMap :=
    Function.Injective.of_comp (f := mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (e.extend (𝓡 n)) (x : M)) h4.injective
  have h6 : Function.Surjective L.toLinearMap := LinearMap.injective_iff_surjective.1 h5
  exact ⟨h5, h6⟩

/-- Property.  A regular domain with its inclusion is a submanifold in the sense of
`Manifold.IsEmbeddedSubmanifold`. -/
theorem isEmbeddedSubmanifold_val [IsManifold (𝓡 n) ∞ M] (hD : IsRegularDomain n D) :
    @Manifold.IsEmbeddedSubmanifold _ _ _ _ _ _ _ _ _ _ (𝓡∂ n) (𝓡 n) M _ _ _ D _ hD.chartedSpace
      (isManifold hD) Subtype.val := by
  let := hD.chartedSpace
  have := isManifold hD
  exact ⟨.subtypeVal, contMDiff_val hD, fun x => (bijective_mfderiv_val hD x).injective⟩

private theorem isImage {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : Submanifold.IsBoundarySliceChart e D 0 ∅) : e.IsImage D {y | 0 ≤ y 0} :=
  fun y hy => by simp [he.mem_iff y hy]

/-- Property.  In a boundary slice chart the frontier of the domain is the hyperplane where the
first coordinate vanishes. -/
theorem mem_frontier_iff {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : Submanifold.IsBoundarySliceChart e D 0 ∅) {x : M} (hx : x ∈ e.source) :
    x ∈ frontier D ↔ e x 0 = 0 := by
  rw [← (isImage he).frontier hx, frontier_halfSpace]
  exact eq_comm

/-- Property.  A regular domain is the closure of its interior. -/
theorem closure_interior (hD : IsRegularDomain n D) : closure (interior D) = D := by
  refine (hD.1.closure_interior_subset).antisymm fun x hx => ?_
  obtain ⟨e, hxe, he⟩ := hD.2 x hx
  rw [← (isImage he).interior.closure hxe, interior_halfSpace, closure_open_halfSpace]
  exact (isImage he hxe).2 hx

/-- Property.  The boundary of a regular domain, as a manifold, is its frontier. -/
theorem mem_boundary_iff (hD : IsRegularDomain n D) {x : D} :
    x ∈ @ModelWithCorners.boundary ℝ _ _ _ _ _ _ (𝓡∂ n) D _ hD.chartedSpace ↔
      (x : M) ∈ frontier D := by
  let := hD.chartedSpace
  have := isManifold hD
  obtain ⟨e, hxe, he⟩ := hD.2 x x.2
  have h : halfSpaceChart he x ∈ atlas (EuclideanHalfSpace n) D := ⟨e, he, x, rfl⟩
  have h0 : (halfSpaceChart he x).extend (𝓡∂ n) x = e x := coe_halfSpaceChart he x hxe
  have h1 : (𝓡∂ n).IsInteriorPoint x ↔ 0 < e x 0 := by
    rw [ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) h hxe, h0]
    constructor
    · intro hi
      have := (halfSpaceChart he x).interior_extend_target_subset_interior_range hi
      rwa [interior_range_modelWithCornersEuclideanHalfSpace] at this
    · intro hi
      rw [← h0]
      refine (halfSpaceChart he x).mem_interior_extend_target
        ((halfSpaceChart he x).map_source hxe) ?_
      rw [interior_range_modelWithCornersEuclideanHalfSpace]
      change 0 < (halfSpaceChart he x).extend (𝓡∂ n) x 0
      rwa [h0]
  rw [mem_frontier_iff he hxe, ← ModelWithCorners.compl_interior, mem_compl_iff]
  exact (not_congr h1).trans ⟨fun hx => le_antisymm (not_lt.1 hx) ((he.mem_iff x hxe).1 x.2).1,
    fun hx => hx.not_gt⟩

/-- Property.  A subset with a boundary slice chart at each point of its frontier is a regular
domain: it is closed, and there are charts at its interior points too. -/
theorem isRegularDomain_iff_frontier [IsManifold (𝓡 n) ∞ M] :
    IsRegularDomain n D ↔ ∀ x ∈ frontier D, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
      x ∈ e.source ∧ Submanifold.IsBoundarySliceChart e D 0 ∅ := by
  refine ⟨fun h x hx => h.2 x (h.1.frontier_subset hx), fun h => ⟨?_, fun x hx => ?_⟩⟩
  · refine isClosed_of_closure_subset fun x hx => by_contra fun hxD => ?_
    obtain ⟨e, hxe, he⟩ := h x ⟨hx, fun hi => hxD (interior_subset hi)⟩
    rw [← (isImage he).closure hxe, closure_halfSpace] at hx
    exact hxD ((isImage he hxe).1 hx)
  · by_cases hi : x ∈ interior D
    · obtain ⟨e, he, hxe, heD, hpos⟩ :=
        Manifold.exists_mem_maximalAtlas_apply_zero_pos (n := n) isOpen_interior hi
      exact ⟨e, hxe, he, notMem_empty _, fun y hy => by
        simp [interior_subset (heD hy), (hpos y hy).le]⟩
    · exact h x ⟨subset_closure hx, hi⟩

/-- Example.  Every regular sublevel set of a smooth function is a regular domain. -/
theorem of_isRegularSublevelSet [IsManifold (𝓡 n) ∞ M] {f : M → ℝ} {b : ℝ}
    (hD : RegularDomain.IsRegularSublevelSet (𝓡 n) f b D) : IsRegularDomain n D := by
  obtain ⟨hf, hb, rfl⟩ := hD
  refine isRegularDomain_iff_frontier.2 fun x hx => ?_
  have hx : f x = b := by
    have := hf.continuous.frontier_preimage_subset _ hx
    rwa [frontier_Iic] at this
  have hφ : ContDiff ℝ ∞ fun t : ℝ => b - t := contDiff_const.sub contDiff_id
  have hd : HasMFDerivAt (𝓡 n) 𝓘(ℝ) ((fun t => b - t) ∘ f) x
      ((-ContinuousLinearMap.id ℝ ℝ).comp (mfderiv (𝓡 n) 𝓘(ℝ) f x)) :=
    ((hasFDerivAt_id (f x)).const_sub b).hasMFDerivAt.comp x (hb x hx).1.hasMFDerivAt
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := mfderiv (𝓡 n) 𝓘(ℝ) f x
  obtain ⟨v, hv⟩ : ∃ v, L v = 1 := (hb x hx).2 (1 : ℝ)
  obtain ⟨e, he, hxe, -, hef⟩ := Manifold.exists_mem_maximalAtlas_apply_zero_eq (n := n)
    isOpen_univ (mem_univ x) (hφ.contMDiff.comp hf).contMDiffOn (fun h0 => by
      have h1 : -L v = 0 := DFunLike.congr_fun (hd.mfderiv.symm.trans h0) v
      exact one_ne_zero (hv.symm.trans (neg_eq_zero.1 h1)))
  exact ⟨e, hxe, he, notMem_empty _, fun y hy => by simp [hef y hy]⟩

/-- Example.  The closed unit ball of `ℝⁿ` is a regular domain. -/
theorem isRegularDomain_closedBall :
    IsRegularDomain n (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  of_isRegularSublevelSet (f := fun x => ‖x‖ ^ 2) (b := 1)
    ⟨(contDiff_norm_sq ℝ).contMDiff, RegularDomain.isRegularValue_norm_sq one_ne_zero, by
      ext x
      simp⟩

/-- Example.  The whole manifold is a regular domain, without boundary. -/
theorem isRegularDomain_univ [IsManifold (𝓡 n) ∞ M] : IsRegularDomain n (univ : Set M) :=
  isRegularDomain_iff_frontier.2 (by simp)

/-- Non-example.  The open unit ball is not closed. -/
theorem not_isRegularDomain_ball :
    ¬ IsRegularDomain n (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := fun h => by
  have h1 := h.1.closure_eq
  rw [closure_ball _ one_ne_zero] at h1
  have h2 : EuclideanSpace.single 0 1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by simp
  rw [h1] at h2
  simp at h2

/-- Non-example.  A point has no interior. -/
theorem not_isRegularDomain_singleton (x : EuclideanSpace ℝ (Fin n)) :
    ¬ IsRegularDomain n {x} := fun h => by
  have := closure_interior h
  simp at this

/-- Non-example.  A quadrant of the plane has a corner. -/
theorem not_isRegularDomain_quadrant :
    ¬ IsRegularDomain 2 {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0 ∧ 0 ≤ y 1} := fun h => by
  obtain ⟨e, h0, he⟩ := h.2 0 (by simp)
  let p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y => p (e y)
  have he1 : DifferentiableAt ℝ e 0 :=
    ((contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_maximalAtlas he.mem_maximalAtlas)).contDiffAt
      (e.open_source.mem_nhds h0)).differentiableAt (by simp)
  have he2 : DifferentiableAt ℝ e.symm (e 0) :=
    ((contMDiffOn_iff_contDiffOn.1
      (contMDiffOn_symm_of_mem_maximalAtlas he.mem_maximalAtlas)).contDiffAt
      (e.open_target.mem_nhds (e.map_source h0))).differentiableAt (by simp)
  have hg : HasFDerivAt g (fderiv ℝ g 0) 0 := (p.differentiableAt.comp 0 he1).hasFDerivAt
  -- the first coordinate vanishes on both half-axes, so its derivative at the corner is zero
  have h1 : ∀ i : Fin 2, fderiv ℝ g 0 (EuclideanSpace.single i 1) = 0 := by
    intro i
    let c : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => t • EuclideanSpace.single i 1
    have hc0 : c 0 = 0 := zero_smul ℝ _
    have hc : HasDerivAt c (EuclideanSpace.single i 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))
    have hgc : HasDerivAt (g ∘ c) (fderiv ℝ g 0 (EuclideanSpace.single i 1)) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 (hc0.symm ▸ hg) hc
    have hz : g ∘ c =ᶠ[𝓝[≥] 0] fun _ => 0 := by
      have hs : ∀ᶠ t in 𝓝[≥] (0 : ℝ), c t ∈ e.source :=
        (hc.continuousAt.eventually (e.open_source.mem_nhds (hc0.symm ▸ h0))).filter_mono
          nhdsWithin_le_nhds
      filter_upwards [hs, self_mem_nhdsWithin] with t ht ht0
      have hQ : ∀ k, 0 ≤ c t k := fun k => by
        by_cases hk : k = i <;> simp [c, hk, mem_Ici.1 ht0]
      refine (mem_frontier_iff he ht).1 ⟨subset_closure ⟨hQ 0, hQ 1⟩, fun hi => ?_⟩
      obtain ⟨k, hk⟩ := exists_ne i
      have h3 : {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0 ∧ 0 ≤ y 1} ⊆ {y | 0 ≤ y k} :=
        fun y hy => (Fin.forall_fin_two (p := fun k => 0 ≤ y k)).2 hy k
      have h4 := interior_mono h3 hi
      rw [interior_halfSpace] at h4
      simp [c, hk] at h4
    exact (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ hgc.hasDerivWithinAt
      ((hasDerivWithinAt_const 0 _ 0).congr_of_eventuallyEq hz (hz.self_of_nhdsWithin self_mem_Ici))
  have h2 : fderiv ℝ g 0 = 0 := by
    refine ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext ?_)
    simpa using h1
  have h3 : HasFDerivAt (g ∘ e.symm) (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (e 0) := by
    rw [h2] at hg
    have := HasFDerivAt.comp (e 0) (g := g) (by rwa [e.left_inv h0]) he2.hasFDerivAt
    rwa [ContinuousLinearMap.zero_comp] at this
  have h4 : g ∘ e.symm =ᶠ[𝓝 (e 0)] p := by
    filter_upwards [e.open_target.mem_nhds (e.map_source h0)] with y hy
    exact congrArg p (e.right_inv hy)
  have h5 : p = 0 := (p.hasFDerivAt.congr_of_eventuallyEq h4).unique h3
  have h6 : p (EuclideanSpace.single 0 1) = 0 := by rw [h5]; rfl
  simp [p] at h6

end Published2.IsRegularDomain.Sanity

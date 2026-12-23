/-
The common face of the second and third piece as a piece of a smooth hypersurface.
-/
import Canon.Trisection.Proofs.LevelConfiguration
import Canon.Trisection.Proofs.Node.OpenedPieces

/-!
# The face between the second and the third piece

The opened map of the second model carries one side of the surface in the boundary of its model,
a smooth handlebody in which the curves of the last colour bound discs, onto the common face of
the opened pieces.  Past the surface it continues along the vertical axis of the tube as an
immersion.

## Main definitions

* `HandleCalculus.vertical`: the second axis of the plane.
* `HandleCalculus.IsFaceMap`: the face with its continuation.

## Main results

* `HandleCalculus.eventually_mem_image_iff`: membership in the image of a compact set, locally.
* `HandleCalculus.IsDiagramTube.exists_faceMap`: the face of a diagram.
-/

open Set Filter Metric Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

/-- The second axis of the plane. -/
def vertical : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[0, v 0]
      map_add' := fun v w => by ext i; fin_cases i <;> simp
      map_smul' := fun a v => by ext i; fin_cases i <;> simp }

/-- The coordinates on the second axis. -/
theorem vertical_apply (v : EuclideanSpace ℝ (Fin 1)) : vertical v = !₂[0, v 0] :=
  rfl

/-- The second axis is injective. -/
theorem vertical_injective : Injective vertical := fun v w h => by
  ext i
  fin_cases i
  simpa [vertical_apply] using congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) h

/-- The second axis keeps the norm. -/
theorem norm_vertical (v : EuclideanSpace ℝ (Fin 1)) : ‖vertical v‖ = ‖v‖ := by
  simp [vertical_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_one]

section Generic

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

omit [IsManifold (𝓡 4) ∞ M] in
/-- A map which is injective and continuous on a compact set and near a point of it a local
diffeomorphism meets its image near that point only from the set. -/
theorem eventually_mem_image_iff {K : Set (EuclideanSpace ℝ (Fin 4))} (hK : IsCompact K)
    {F : EuclideanSpace ℝ (Fin 4) → M} (hF : ContinuousOn F K) (hi : InjOn F K)
    {q : EuclideanSpace ℝ (Fin 4)} (hq : q ∈ K) (hl : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ F q) :
    ∀ᶠ p in 𝓝 q, F p ∈ F '' K ↔ p ∈ K := by
  obtain ⟨Ψ, hΨ, heq⟩ := hl
  have hK' : IsCompact (K \ Ψ.source) := hK.diff Ψ.open_source
  have hq' : F q ∉ F '' (K \ Ψ.source) := fun ⟨p, hp, e⟩ => hp.2 (hi hp.1 hq e ▸ hΨ)
  have hcont : ContinuousAt F q :=
    ((Ψ.contMDiffOn_toFun.continuousOn.congr heq).continuousAt (Ψ.open_source.mem_nhds hΨ))
  filter_upwards [Ψ.open_source.mem_nhds hΨ, hcont.eventually_mem
    ((hK'.image_of_continuousOn (hF.mono Set.diff_subset)).isClosed.isOpen_compl.mem_nhds hq')]
    with p hp hp'
  refine ⟨fun ⟨r, hr, e⟩ => ?_, fun h => mem_image_of_mem F h⟩
  have hrs : r ∈ Ψ.source := by_contra fun hrs => hp' ⟨r, ⟨hr, hrs⟩, e⟩
  exact Ψ.toPartialEquiv.injOn hrs hp ((heq hrs).symm.trans (e.trans (heq hp))) ▸ hr

end Generic

variable {T : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}

/-- The map `J` on the open set `U` about the side `A` of the thickened surface `c` in the
boundary of the second model parametrises the common face of the second and third opened piece,
continued past the surface along the vertical axis of the tube. -/
structure IsFaceMap (T : Trisection.Diagram) {X : Manifold.OrientedManifold.{0} (𝓡 4)}
    (Φ : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → X.carrier)
    (piece : Fin 3 → Set X.carrier)
    (c : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → (PieceSplitting.boundary (T.k 1)).carrier)
    (A U : Set (PieceSplitting.boundary (T.k 1)).carrier)
    (J : (PieceSplitting.boundary (T.k 1)).carrier → X.carrier) : Prop where
  /-- The thickened surface is open. -/
  isOpenEmbedding : IsOpenEmbedding c
  /-- It is smooth. -/
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ c
  /-- The side is a smooth handlebody. -/
  isSmoothHandlebody : Manifold3.IsSmoothHandlebody T.genus A
  /-- It is the negative side. -/
  mem_iff : ∀ x w, c (x, w) ∈ A ↔ w 0 ≤ 0
  /-- It is bounded by the surface. -/
  frontier_eq : frontier A = range fun x => c (x, 0)
  /-- The curves of the last colour bound discs in it. -/
  exists_disc : ∀ i, ∃ F : closedBall (0 : ℂ) 1 → (PieceSplitting.boundary (T.k 1)).carrier,
    IsEmbedding F ∧ range F ⊆ A ∧
      (∀ z : closedBall (0 : ℂ) 1, F z ∈ range (fun x => c (x, 0)) ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = c (T.curve 2 i u, 0)
  /-- The set is open. -/
  isOpen : IsOpen U
  /-- It contains the side. -/
  subset : A ⊆ U
  /-- It contains the thickened surface. -/
  range_subset : range c ⊆ U
  /-- The map is smooth. -/
  contMDiffOn : ContMDiffOn (𝓡 3) (𝓡 4) ∞ J U
  /-- It is an immersion. -/
  injective_mfderiv : ∀ y ∈ U, Injective (mfderiv (𝓡 3) (𝓡 4) J y)
  /-- It is injective. -/
  injOn : InjOn J U
  /-- The side goes onto the face. -/
  image_eq : J '' A = openedPart Φ piece 1 ∩ openedPart Φ piece 2
  /-- On the thickened surface it is the vertical axis. -/
  apply_surface : ∀ x w, J (c (x, w)) = Φ (x, vertical (shrink 1 w))
  /-- Past the side it enters the first piece. -/
  mem_interior : ∀ y ∈ U, y ∉ A → J y ∈ interior (openedPart Φ piece 0)
  /-- Inside the side it has charts in which the two pieces are the two half spaces. -/
  exists_chart : ∀ y ∈ interior A,
    ∃ θ : (PieceSplitting.boundary (T.k 1)).carrier × ℝ → X.carrier,
      IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ θ (y, 0) ∧
        (∀ᶠ y' in 𝓝 y, θ (y', 0) = J y') ∧
        ∀ᶠ z in 𝓝 (y, (0 : ℝ)), (θ z ∈ openedPart Φ piece 1 ↔ z.2 ≤ 0) ∧
          (θ z ∈ openedPart Φ piece 2 ↔ 0 ≤ z.2) ∧ θ z ∉ openedPart Φ piece 0

variable {Φ : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → X.carrier}
  {piece : Fin 3 → Set X.carrier}

/-- On the negative half of the axis the opened map of the second piece is vertical. -/
theorem IsPieceData.openedMap_vertical {f : EuclideanSpace ℝ (Fin 4) → X.carrier}
    {e : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)}
    (hd : IsPieceData T Φ piece 1 f e) (h : IsDiagramTube T X Φ piece) (x : T.surface.carrier)
    {v : EuclideanSpace ℝ (Fin 1)} (hv : ‖v‖ < 1) (hv0 : v 0 ≤ 0) :
    openedMap Φ f (e (x, horizontal v)) = Φ (x, vertical v) := by
  have habs : |v 0| < 1 := by
    simpa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs] using hv
  rcases hv0.eq_or_lt with h0 | h0
  · rw [show v = 0 by ext i; fin_cases i; simpa using h0, map_zero, map_zero, openedMap,
      hd.apply_axis, tubeBend_core _ h.isOpenEmbedding.injective]
  · rw [horizontal_eq_polar, if_neg h0.not_ge,
      hd.openedMap_polar h x ⟨abs_nonneg _, habs⟩ ⟨Real.pi_pos.le, le_rfl⟩, openedAngle_one_pi]
    congr 2
    have hs : Real.sin (3 * π / 2) = -1 := by
      rw [show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
    have hc : Real.cos (3 * π / 2) = 0 := by
      rw [show 3 * π / 2 = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    ext i
    fin_cases i <;> simp [vertical_apply, Trisection.polar, hs, hc, abs_of_neg h0]

/-- **The face of a diagram.** -/
theorem IsDiagramTube.exists_faceMap (h : IsDiagramTube T X Φ piece) :
    ∃ c A U J, IsFaceMap T Φ piece c A U J := by
  have := h.compactSpace
  have := h.compactSpace_surface
  have : T2Space T.surface.carrier :=
    (h.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft (0 :
      EuclideanSpace ℝ (Fin 2)))).t2Space
  obtain ⟨f, e, hd⟩ := h.exists_pieceData 1
  obtain ⟨c, hco, hcl, hce⟩ :=
    exists_levelSurface hd.isLocalDiffeomorphOn_chart hd.injOn_chart hd.mem_iff
  set j : (PieceSplitting.boundary (T.k 1)).carrier → X.carrier :=
    fun y => openedMap Φ f (PieceSplitting.incl y)
  have hinM : ∀ y : (PieceSplitting.boundary (T.k 1)).carrier,
      PieceSplitting.incl y ∈ Trisection.model (T.k 1) := fun y =>
    (Model.isClosed_model _).frontier_subset (PieceSplitting.range_incl ▸ mem_range_self y)
  have hjc : Continuous j :=
    (hd.continuousOn_openedMap h).comp_continuous PieceSplitting.continuous_incl hinM
  have hji : Injective j := fun y z e' =>
    PieceSplitting.incl_injective (hd.injOn_openedMap h (hinM y) (hinM z) e')
  have hjP : ∀ y, j y ∈ openedPart Φ piece 1 := fun y =>
    (hd.image_openedMap h).subset (mem_image_of_mem _ (hinM y))
  have hmem : ∀ y d, j y ∈ openedPart Φ piece d ↔ f (PieceSplitting.incl y) ∈ piece d := fun y d =>
    by rw [openedPart, mem_preimage]
       show tubeBend Φ (sectorFamily 0) (tubeBend Φ (sectorFamily 0).symm _) ∈ _ ↔ _
       rw [tubeBend_symm_tubeBend _ h.isOpenEmbedding.injective]
  have hfr : ∀ y, j y ∈ openedPart Φ piece 2 ∨ j y ∈ openedPart Φ piece 0 := fun y => by
    rw [hmem, hmem]
    exact (h.mem_frontier_model_iff 1 hd.continuousOn hd.injOn hd.image_eq (hinM y)).1
      (PieceSplitting.range_incl ▸ mem_range_self y)
  set A : Set (PieceSplitting.boundary (T.k 1)).carrier := j ⁻¹' openedPart Φ piece 2
  set B : Set (PieceSplitting.boundary (T.k 1)).carrier := j ⁻¹' openedPart Φ piece 0
  have hAc : IsClosed A := (h.isClosed_openedPart 2).preimage hjc
  have hBc : IsClosed B := (h.isClosed_openedPart 0).preimage hjc
  have hAB : A ∪ B = univ := eq_univ_of_forall hfr
  have hcenter : ∀ x, j (c (x, 0)) = Φ (x, 0) := fun x => by
    show openedMap Φ f (PieceSplitting.incl _) = _
    rw [hce, show horizontal (shrink 1 (0 : EuclideanSpace ℝ (Fin 1))) = 0 by simp [shrink],
      openedMap, hd.apply_axis, tubeBend_core _ h.isOpenEmbedding.injective]
  have hinter : A ∩ B = range fun x => c (x, 0) := by
    ext y
    constructor
    · rintro ⟨h2, h0⟩
      obtain ⟨⟨x, w⟩, ⟨-, rfl : w = 0⟩, hx⟩ :=
        (h.iInter_openedPart).subset ⟨⟨h0, hjP y⟩, h2⟩
      exact ⟨x, hji ((hcenter x).trans hx)⟩
    · rintro ⟨x, rfl⟩
      have hx : j (c (x, 0)) ∈ openedPart Φ piece 0 ∩ openedPart Φ piece 1 ∩ openedPart Φ piece 2 :=
        h.iInter_openedPart.ge ⟨(x, 0), ⟨mem_univ _, rfl⟩, (hcenter x).symm⟩
      exact ⟨hx.2, hx.1.1⟩
  -- the negative side
  have hneg : ∀ x w, w 0 ≤ 0 → j (c (x, w)) = Φ (x, vertical (shrink 1 w)) := fun x w hw => by
    show openedMap Φ f (PieceSplitting.incl _) = _
    rw [hce]
    refine hd.openedMap_vertical h x (norm_shrink_lt one_pos w) ?_
    rw [shrink, PiLp.smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hw
  have hshr : ∀ w : EuclideanSpace ℝ (Fin 1), ∃ a : ℝ, 0 < a ∧ shrink 1 w = a • w := fun w =>
    ⟨_, by positivity, rfl⟩
  have hAmem : ∀ x w, c (x, w) ∈ A ↔ w 0 ≤ 0 := fun x w => by
    refine ⟨fun hw => not_lt.1 fun hpos => ?_, fun hw => ?_⟩
    · -- the positive side goes to the first piece and meets the third one on the surface only
      have hB : c (x, w) ∈ B := by
        show j (c (x, w)) ∈ openedPart Φ piece 0
        rw [hmem, hce, horizontal_eq_polar]
        obtain ⟨a, ha, hwa⟩ := hshr w
        rw [hwa, PiLp.smul_apply, smul_eq_mul, if_pos (mul_pos ha hpos).le]
        have hn : |a * w 0| < 1 := by
          have := norm_shrink_lt (one_pos : (0 : ℝ) < 1) w
          rw [hwa] at this
          simpa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs] using this
        rw [hd.apply_polar x _ _ (abs_nonneg _) hn le_rfl Real.pi_pos.le,
          ← mem_preimage, h.preimage_eq]
        refine ⟨mem_univ _, _, _, abs_nonneg _, ?_, ?_, rfl⟩ <;>
          simp <;> linarith [Real.pi_pos]
      obtain ⟨x', hx'⟩ := hinter.subset ⟨hw, hB⟩
      have := congrArg (fun q : T.surface.carrier × EuclideanSpace ℝ (Fin 1) => q.2 0)
        (hco.injective hx')
      simp at this
      linarith
    · show j (c (x, w)) ∈ openedPart Φ piece 2
      rw [hmem, hce, horizontal_eq_polar]
      obtain ⟨a, ha, hwa⟩ := hshr w
      rw [hwa, PiLp.smul_apply, smul_eq_mul]
      have hn : |a * w 0| < 1 := by
        have := norm_shrink_lt (one_pos : (0 : ℝ) < 1) w
        rw [hwa] at this
        simpa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs] using this
      rcases hw.eq_or_lt with h0 | h0
      · rw [h0, mul_zero, if_pos le_rfl, abs_zero,
          hd.apply_polar x _ _ le_rfl one_pos le_rfl Real.pi_pos.le, ← mem_preimage, h.preimage_eq]
        refine ⟨mem_univ _, 0, 2 * π * (2 : ℝ) / 3, le_rfl, by simp, ?_, ?_⟩
        · simp; linarith [Real.pi_pos]
        · ext i; fin_cases i <;> simp [Trisection.polar]
      · rw [if_neg (mul_neg_of_pos_of_neg ha h0).not_ge,
          hd.apply_polar x _ _ (abs_nonneg _) hn Real.pi_pos.le le_rfl, ← mem_preimage,
          h.preimage_eq]
        refine ⟨mem_univ _, _, _, abs_nonneg _, ?_, ?_, rfl⟩ <;>
          simp <;> linarith [Real.pi_pos]
  have hfrA : frontier A = range fun x => c (x, 0) := by
    rw [hAc.frontier_eq, ← hinter]
    ext y
    refine ⟨fun hy => ⟨hy.1, ?_⟩, fun hy => ⟨hy.1, fun hi => ?_⟩⟩
    · exact by_contra fun hyB => hy.2 (interior_maximal
        (fun z hz => (hAB.ge (mem_univ z)).resolve_right hz) hBc.isOpen_compl hyB)
    · obtain ⟨x, rfl⟩ := hinter.subset hy
      have ht : Tendsto (fun t : ℝ => c (x, t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) (𝓝[>] 0)
          (𝓝 (c (x, 0))) :=
        ((hco.continuous.comp (continuous_const.prodMk
          (continuous_id.smul continuous_const))).tendsto' 0 _ (by simp)).mono_left
          nhdsWithin_le_nhds
      obtain ⟨t, htA, htpos⟩ :=
        ((ht.eventually (isOpen_interior.mem_nhds hi)).and eventually_mem_nhdsWithin).exists
      have := (hAmem _ _).1 (interior_subset htA)
      simp at this
      linarith [show (0 : ℝ) < t from htpos]
  have hmid : ∀ y ∈ A, y ∈ interior A ∨ y ∈ range c := fun y hy => by
    by_cases hi : y ∈ interior A
    · exact Or.inl hi
    · obtain ⟨x, hx⟩ := hfrA.subset (by rw [hAc.frontier_eq]; exact ⟨hy, hi⟩)
      exact Or.inr ⟨_, hx⟩
  -- the face is the image of the side
  have himg : j '' A = openedPart Φ piece 1 ∩ openedPart Φ piece 2 := by
    refine Subset.antisymm (image_subset_iff.2 fun y hy => ⟨hjP y, hy⟩) fun z hz => ?_
    obtain ⟨q, hq, rfl⟩ := (hd.image_openedMap h).ge hz.1
    have hqf : q ∈ frontier (Trisection.model (T.k 1)) :=
      (h.mem_frontier_model_iff 1 hd.continuousOn hd.injOn hd.image_eq hq).2 (Or.inl (by
        have h2 := hz.2
        rwa [openedPart, mem_preimage, openedMap,
          tubeBend_symm_tubeBend _ h.isOpenEmbedding.injective] at h2))
    obtain ⟨y, rfl⟩ := PieceSplitting.range_incl.ge hqf
    exact ⟨y, hz.2, rfl⟩
  -- the handlebody and its discs
  have hdecide : (2 + 2 : Fin 3) = 1 ∧ (2 + 1 : Fin 3) = 0 := by decide
  have hη : ∃ η : A ≃ₜ ↥(piece (2 + 2) ∩ piece 2), ∀ y, (η y : X.carrier) =
      f (PieceSplitting.incl y.1) := by
    have : CompactSpace A := isCompact_iff_compactSpace.1 hAc.isCompact
    have hin : ∀ y : A, f (PieceSplitting.incl y.1) ∈ piece (2 + 2) ∩ piece 2 := fun y =>
      ⟨by rw [hdecide.1, ← hd.image_eq]; exact mem_image_of_mem f (hinM y), (hmem y 2).1 y.2⟩
    refine ⟨Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun y => ⟨_, hin y⟩) ⟨fun a b hab => Subtype.ext
        (PieceSplitting.incl_injective (hd.injOn (hinM a) (hinM b) (congrArg Subtype.val hab))),
        fun p => ?_⟩) ((hd.continuousOn.comp_continuous
          (PieceSplitting.continuous_incl.comp continuous_subtype_val) fun y : A =>
            hinM y).subtype_mk _), fun y => rfl⟩
    obtain ⟨q, hq, hqp⟩ := hd.image_eq.ge ((congrArg piece hdecide.1).subset p.2.1)
    obtain ⟨y, rfl⟩ := PieceSplitting.range_incl.ge
      ((h.mem_frontier_model_iff 1 hd.continuousOn hd.injOn hd.image_eq hq).2
        (Or.inl (hqp.symm ▸ p.2.2)))
    exact ⟨⟨y, (hmem y 2).2 (hqp.symm ▸ p.2.2)⟩, Subtype.ext hqp⟩
  obtain ⟨η, hηv⟩ := hη
  obtain ⟨ν, hν⟩ := h.face 2
  have hhb : Manifold3.IsSmoothHandlebody T.genus A :=
    isSmoothHandlebody_of_thickening hco hcl hAc hBc hAB hinter (Or.inr rfl)
      (fun x w => by rw [neg_one_mul, neg_nonneg]; exact hAmem x w) (η.trans ν) fun y => by
        refine Iff.trans ?_ (hν (η y))
        rw [hηv, hdecide.2]
        exact hmem y.1 0
  have hdisc : ∀ i, ∃ F : closedBall (0 : ℂ) 1 → (PieceSplitting.boundary (T.k 1)).carrier,
      IsEmbedding F ∧ range F ⊆ A ∧
        (∀ z : closedBall (0 : ℂ) 1, F z ∈ range (fun x => c (x, 0)) ↔ ‖(z : ℂ)‖ = 1) ∧
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = c (T.curve 2 i u, 0) := by
    intro i
    obtain ⟨F, hFe, hFr, hFb, hFc⟩ := h.disc 2 i
    set G : closedBall (0 : ℂ) 1 → A := fun z => η.symm ⟨F z, hFr (mem_range_self z)⟩
    have hG : ∀ z, f (PieceSplitting.incl (G z).1) = F z := fun z => by
      rw [← hηv]
      simp [G]
    refine ⟨fun z => (G z).1, IsEmbedding.subtypeVal.comp (η.symm.isEmbedding.comp
      ((IsEmbedding.subtypeVal.of_comp_iff (f := fun z => (⟨F z, hFr (mem_range_self z)⟩ :
        ↥(piece (2 + 2) ∩ piece 2)))).1 hFe)), range_subset_iff.2 fun z => (G z).2,
      fun z => ?_, fun z u hzu => hji ?_⟩
    · rw [← hinter, ← hFb, hdecide.2, mem_inter_iff, and_iff_right (G z).2]
      show j (G z).1 ∈ openedPart Φ piece 0 ↔ _
      rw [hmem, hG]
    · rw [hcenter]
      show tubeBend Φ (sectorFamily 0).symm (f (PieceSplitting.incl (G z).1)) = _
      rw [hG, hFc z u hzu, tubeBend_core _ h.isOpenEmbedding.injective]
  -- the continuation past the surface
  classical
  set F : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → X.carrier :=
    fun q => Φ (q.1, vertical (shrink 1 q.2))
  set J : (PieceSplitting.boundary (T.k 1)).carrier → X.carrier := Function.extend c F j
  have hJc : ∀ q, J (c q) = F q := fun q => hco.injective.extend_apply F j q
  have hJA : ∀ y ∈ A, J y = j y := fun y hy => by
    by_cases hr : y ∈ range c
    · obtain ⟨⟨x, w⟩, rfl⟩ := hr
      rw [hJc, hneg x w ((hAmem x w).1 hy)]
    · exact Function.extend_apply' F j y hr
  have hpast : ∀ x w, 0 < w 0 → F (x, w) ∈ interior (openedPart Φ piece 0) := fun x w hw => by
    have ho : IsOpen (Φ '' (univ ×ˢ (ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {v | 0 < v 1}))) :=
      h.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod (isOpen_ball.inter
        (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous)))
    refine interior_maximal ?_ ho ⟨(x, vertical (shrink 1 w)), ⟨mem_univ _, ?_, ?_⟩, rfl⟩
    · rintro _ ⟨⟨x', v⟩, ⟨-, hv, hv1⟩, rfl⟩
      exact (h.mem_openedPart_zero_iff x' (mem_ball_zero_iff.1 hv).le).2 (le_of_lt hv1)
    · rw [mem_ball_zero_iff, norm_vertical]
      exact norm_shrink_lt one_pos w
    · obtain ⟨a, ha, hwa⟩ := hshr w
      simp [hwa, vertical_apply, mul_pos ha hw]
  have hFs : ContMDiff ((𝓡 2).prod (𝓡 1)) (𝓡 4) ∞ F :=
    h.isLocalDiffeomorph.contMDiff.comp (contMDiff_fst.prodMk
      ((vertical.contMDiff.comp (isLocalDiffeomorph_shrink one_pos).contMDiff).comp contMDiff_snd))
  have hFd : ∀ q, Injective (mfderiv ((𝓡 2).prod (𝓡 1)) (𝓡 4) F q) := fun q => by
    have hs := (isLocalDiffeomorph_shrink (E := EuclideanSpace ℝ (Fin 1)) one_pos q.2)
    have hm : MDifferentiableAt (𝓡 1) (𝓡 2)
        (fun w : EuclideanSpace ℝ (Fin 1) => vertical (shrink 1 w)) q.2 :=
      vertical.mdifferentiableAt.comp _ (hs.mdifferentiableAt (by simp))
    rw [show F = Φ ∘ Prod.map id (fun w => vertical (shrink 1 w)) from rfl,
      mfderiv_comp q ((h.isLocalDiffeomorph _).mdifferentiableAt (by simp))
        (mdifferentiableAt_id.prodMap hm)]
    refine (((h.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).injective).comp ?_
    rw [mfderiv_prodMap mdifferentiableAt_id hm, mfderiv_id]
    refine Injective.prodMap injective_id ?_
    rw [show (fun w : EuclideanSpace ℝ (Fin 1) => vertical (shrink 1 w)) = vertical ∘ shrink 1
      from rfl, mfderiv_comp q.2 vertical.mdifferentiableAt (hs.mdifferentiableAt (by simp))]
    refine Injective.comp ?_ (hs.mfderivToContinuousLinearEquiv (by simp)).injective
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    exact vertical_injective
  have hFi : Injective F := fun p q e' => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (h.isOpenEmbedding.injective e')
    exact Prod.ext h1 ((isOpenEmbedding_shrink one_pos).injective (vertical_injective h2))
  have haxis : ∀ y ∈ interior A, PieceSplitting.incl y ∉ e '' (univ ×ˢ {0}) := by
    rintro y hy ⟨⟨x, w⟩, ⟨-, rfl : w = 0⟩, hx⟩
    have he : c (x, 0) = y := PieceSplitting.incl_injective (by
      rw [hce, ← hx]
      simp [shrink])
    exact (hfrA.ge ⟨x, rfl⟩ : c (x, 0) ∈ frontier A).2 (he.symm ▸ hy)
  have hgloc : ∀ y ∈ interior A, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (openedMap Φ f)
      (PieceSplitting.incl y) := fun y hy =>
    hd.isLocalDiffeomorphOn_openedMap h ⟨_, hinM y, haxis y hy⟩
  have hJint : ∀ y ∈ interior A, J =ᶠ[𝓝 y] j := fun y hy =>
    Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds hy) fun z hz =>
      hJA z (interior_subset hz)
  have hJs : ∀ y ∈ interior A ∪ range c, ContMDiffAt (𝓡 3) (𝓡 4) ∞ J y ∧
      Injective (mfderiv (𝓡 3) (𝓡 4) J y) := by
    rintro y (hy | ⟨q, rfl⟩)
    · have hl := hgloc y hy
      refine ⟨(hl.contMDiffAt.comp y
        PieceSplitting.contMDiff_incl.contMDiffAt).congr_of_eventuallyEq (hJint y hy), ?_⟩
      rw [(hJint y hy).mfderiv_eq, show j = openedMap Φ f ∘ PieceSplitting.incl from rfl,
        mfderiv_comp y (hl.contMDiffAt.mdifferentiableAt (by simp))
        (PieceSplitting.contMDiff_incl.mdifferentiableAt (by simp))]
      exact ((hl.mfderivToContinuousLinearEquiv (by simp)).injective).comp
        (PieceSplitting.injective_mfderiv_incl y)
    · obtain ⟨Ψ, hΨ, heq⟩ := hcl q
      have hq : Ψ.toPartialEquiv q = c q := (heq hΨ).symm
      have hs : ContMDiffAt (𝓡 3) (𝓡 4) ∞ J (c q) := by
        refine (hFs.contMDiffAt.comp (c q)
          (Ψ.contMDiffOn_invFun.contMDiffAt (Ψ.open_target.mem_nhds
            (hq ▸ Ψ.map_source hΨ)))).congr_of_eventuallyEq ?_
        filter_upwards [Ψ.open_target.mem_nhds (hq ▸ Ψ.map_source hΨ)] with z hz
        show J z = F (Ψ.toPartialEquiv.symm z)
        rw [← hJc, heq (Ψ.map_target hz)]
        exact congrArg J (Ψ.right_inv hz).symm
      refine ⟨hs, fun a b hab => ?_⟩
      have h1 := mfderiv_comp q (hs.mdifferentiableAt (by simp))
        ((hcl q).mdifferentiableAt (by simp))
      rw [show J ∘ c = F from funext hJc] at h1
      obtain ⟨a', rfl⟩ := ((hcl q).mfderivToContinuousLinearEquiv (by simp)).surjective a
      obtain ⟨b', rfl⟩ := ((hcl q).mfderivToContinuousLinearEquiv (by simp)).surjective b
      exact congrArg _ (hFd q ((DFunLike.congr_fun h1 a').trans
        (hab.trans (DFunLike.congr_fun h1 b').symm)))
  refine ⟨c, A, interior A ∪ range c, J, hco, hcl, hhb, hAmem, hfrA, hdisc,
    isOpen_interior.union hco.isOpen_range, hmid, subset_union_right,
    fun y hy => (hJs y hy).1.contMDiffWithinAt, fun y hy => (hJs y hy).2, ?_,
    (image_congr fun y hy => hJA y hy).trans himg, fun x w => hJc (x, w), ?_, fun y hy => ?_⟩
  · -- injectivity
    have hcase : ∀ y ∈ interior A ∪ range c, y ∈ A ∨ ∃ x w, 0 < w 0 ∧ c (x, w) = y := by
      rintro y (hy | ⟨⟨x, w⟩, rfl⟩)
      · exact Or.inl (interior_subset hy)
      · rcases le_or_gt (w 0) 0 with hw | hw
        exacts [Or.inl ((hAmem x w).2 hw), Or.inr ⟨x, w, hw, rfl⟩]
    have hsep : ∀ y ∈ A, ∀ x w, 0 < w 0 → J y ≠ F (x, w) := fun y hy x w hw e' => by
      rw [hJA y hy] at e'
      exact disjoint_left.1 (h.disjoint_interior_openedPart (show (0 : Fin 3) ≠ 1 by decide))
        (e' ▸ hpast x w hw) (hjP y)
    intro y hy z hz e'
    rcases hcase y hy with hyA | ⟨x, w, hw, rfl⟩ <;> rcases hcase z hz with hzA | ⟨x', w', hw', rfl⟩
    · exact hji (by rwa [hJA y hyA, hJA z hzA] at e')
    · exact absurd (e'.trans (hJc _)) (hsep y hyA x' w' hw')
    · exact absurd (e'.symm.trans (hJc _)) (hsep z hzA x w hw)
    · exact congrArg c (hFi (by rwa [hJc, hJc] at e'))
  · rintro y (hy | ⟨⟨x, w⟩, rfl⟩) hyA
    · exact absurd (interior_subset hy) hyA
    · rw [hJc]
      exact hpast x w (not_le.1 fun hw => hyA ((hAmem x w).2 hw))
  -- charts inside
  obtain ⟨col, hcol, -, hcol0, hcolm⟩ := PieceSplitting.exists_collar (T.k 1)
  have hl := hgloc y hy
  have hlc : IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞
      (openedMap Φ f ∘ col) (y, 0) :=
    IsLocalDiffeomorphAt.comp (𝓡 4) X.carrier (hcol (y, 0)) (by rw [hcol0]; exact hl)
  refine ⟨openedMap Φ f ∘ col, hlc, ?_, ?_⟩
  · filter_upwards [hJint y hy] with y' hy'
    rw [comp_apply, hcol0, hy']
  · have hy0 : openedMap Φ f (col (y, 0)) ∉ openedPart Φ piece 0 := fun h0 => by
      rw [hcol0] at h0
      obtain ⟨x, hx⟩ := hinter.subset (⟨interior_subset hy, h0⟩ : y ∈ A ∩ B)
      exact ((hfrA.ge ⟨x, hx⟩ : y ∈ frontier A)).2 hy
    have hout : ∀ᶠ z in 𝓝 (y, (0 : ℝ)), openedMap Φ f (col z) ∉ openedPart Φ piece 0 :=
      hlc.contMDiffAt.continuousAt.eventually_mem
        ((h.isClosed_openedPart 0).isOpen_compl.mem_nhds hy0)
    have hiff : ∀ᶠ z in 𝓝 (y, (0 : ℝ)), openedMap Φ f (col z) ∈ openedPart Φ piece 1 ↔ z.2 ≤ 0 := by
      have h1 := eventually_mem_image_iff (Model.isCompact_model _) (hd.continuousOn_openedMap h)
        (hd.injOn_openedMap h) (hinM y) hl
      rw [hd.image_openedMap h] at h1
      filter_upwards [((hcol.contMDiff.continuous.tendsto (y, (0 : ℝ))).eventually
        (by rw [hcol0]; exact h1))] with z hz
      exact hz.trans (hcolm z.1 z.2)
    have hA' : ∀ᶠ z in 𝓝 (y, (0 : ℝ)), z.1 ∈ A :=
      continuous_fst.continuousAt.eventually_mem
        (mem_interior_iff_mem_nhds.1 hy)
    filter_upwards [hout, hiff, hA', hiff.eventually_nhds] with z h0 h1 hzA hev
    refine ⟨h1, ⟨fun h2 => not_lt.1 fun hlt => ?_, fun hz2 => ?_⟩, h0⟩
    · have hint : col z ∈ interior (Trisection.model (T.k 1)) := by
        refine interior_maximal (s := Trisection.model (T.k 1)) (t := col '' (univ ×ˢ Iio 0)) ?_
          (hcol.isLocalHomeomorph.isOpenMap _ (isOpen_univ.prod isOpen_Iio))
          ⟨z, ⟨mem_univ _, hlt⟩, rfl⟩
        rintro _ ⟨⟨a, t⟩, ⟨-, ht⟩, rfl⟩
        exact (hcolm a t).2 (le_of_lt ht)
      exact disjoint_left.1 (h.disjoint_interior_openedPart (show (1 : Fin 3) ≠ 2 by decide))
        ((hd.mem_interior_iff h (interior_subset hint)).2 hint) h2
    · rcases (hz2 : 0 ≤ z.2).eq_or_lt with h3 | h3
      · rw [show z = (z.1, 0) from Prod.ext rfl h3.symm, comp_apply, hcol0]
        exact hzA
      · obtain ⟨d, hd'⟩ := mem_iUnion.1 (h.iUnion_openedPart.ge (mem_univ ((openedMap Φ f ∘ col) z)))
        fin_cases d
        exacts [absurd hd' h0, absurd (h1.1 hd') h3.not_ge, hd']

end HandleCalculus

end

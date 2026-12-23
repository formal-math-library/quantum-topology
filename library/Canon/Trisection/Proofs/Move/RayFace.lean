/-
The faces of a diagram as pieces of smooth hypersurfaces.
-/
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Trisection.Proofs.Node.FaceMap

/-!
# The faces of a diagram

In a manifold of a diagram the map of a model onto its piece carries one side of the surface in
the boundary of the model, a smooth handlebody, onto a face of the piece.  Past the surface it
continues along the ray of that face in the tube.

## Main definitions

* `HandleCalculus.rayLine`: the line through the ray of a colour.
* `HandleCalculus.IsRayFace`: a face with its continuation past the surface.

## Main results

* `HandleCalculus.IsDiagramTube.exists_rayFace`: every face has one.
-/

open Set Filter Metric Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

/-- A map on the target of a local diffeomorphism which reads as an immersion through it is an
immersion. -/
theorem contMDiffAt_and_injective_mfderiv_of_comp {E H P F G M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace P] [ChartedSpace H P] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace M] [ChartedSpace G M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N] {c : P → M} {g : M → N}
    {F' : P → N} {q : P} (hc : IsLocalDiffeomorphAt I J ∞ c q) (hgc : g ∘ c = F')
    (hF : ContMDiffAt I (𝓡 4) ∞ F' q) (hi : Injective (mfderiv I (𝓡 4) F' q)) :
    ContMDiffAt J (𝓡 4) ∞ g (c q) ∧ Injective (mfderiv J (𝓡 4) g (c q)) := by
  obtain ⟨Ψ, hΨ, heq⟩ := hc
  have hq : Ψ.toPartialEquiv q = c q := (heq hΨ).symm
  have hmem : c q ∈ Ψ.target := hq ▸ Ψ.map_source hΨ
  have hback : Ψ.toPartialEquiv.symm (c q) = q := by rw [← hq]; exact Ψ.left_inv hΨ
  have hs : ContMDiffAt J (𝓡 4) ∞ g (c q) := by
    refine (ContMDiffAt.comp (c q) (g := F')
      (show ContMDiffAt I (𝓡 4) ∞ F' (Ψ.toPartialEquiv.symm (c q)) by rwa [hback])
      (Ψ.contMDiffOn_invFun.contMDiffAt (Ψ.open_target.mem_nhds hmem))).congr_of_eventuallyEq ?_
    filter_upwards [Ψ.open_target.mem_nhds hmem] with z hz
    show g z = F' (Ψ.toPartialEquiv.symm z)
    rw [← hgc, comp_apply, heq (Ψ.map_target hz)]
    exact congrArg g (Ψ.right_inv hz).symm
  have hcl : IsLocalDiffeomorphAt I J ∞ c q := ⟨Ψ, hΨ, heq⟩
  refine ⟨hs, fun a b hab => ?_⟩
  have h1 := mfderiv_comp q (hs.mdifferentiableAt (by simp)) (hcl.mdifferentiableAt (by simp))
  rw [hgc] at h1
  obtain ⟨a', rfl⟩ := (hcl.mfderivToContinuousLinearEquiv (by simp)).surjective a
  obtain ⟨b', rfl⟩ := (hcl.mfderivToContinuousLinearEquiv (by simp)).surjective b
  exact congrArg _ (hi ((DFunLike.congr_fun h1 a').trans
    (hab.trans (DFunLike.congr_fun h1 b').symm)))

/-- The line through the first ray of the sector of a colour, as a map of the line to the
plane. -/
def rayLine (c : Fin 3) : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (0 : Fin 1)).smulRight (Trisection.polar 1 (2 * π * (c : ℝ) / 3))

/-- A nonnegative number goes to the ray at its distance. -/
theorem rayLine_apply (c : Fin 3) (v : EuclideanSpace ℝ (Fin 1)) :
    rayLine c v = Trisection.polar (v 0) (2 * π * (c : ℝ) / 3) := by
  simp [rayLine, smul_polar]

/-- The line of a ray is injective. -/
theorem rayLine_injective (c : Fin 3) : Injective (rayLine c) := fun v w h => by
  ext i
  fin_cases i
  have hne : Trisection.polar 1 (2 * π * (c : ℝ) / 3) ≠ 0 := fun h0 => by
    have := norm_polar zero_le_one (2 * π * (c : ℝ) / 3)
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  simpa using smul_left_injective ℝ hne
    (show (v 0) • Trisection.polar 1 (2 * π * (c : ℝ) / 3) =
      (w 0) • Trisection.polar 1 (2 * π * (c : ℝ) / 3) by simpa [rayLine] using h)

/-- The first ray of a sector is also the last ray of the sector before it. -/
theorem polar_mem_sector_add_two (c : Fin 3) {r : ℝ} (hr : 0 ≤ r) :
    Trisection.polar r (2 * π * (c : ℝ) / 3) ∈ Trisection.sector (c + 2) := by
  have hπ := Real.pi_pos
  fin_cases c
  · exact ⟨r, 2 * π, hr, by simp; linarith, by simp; linarith,
      by ext i; fin_cases i <;> simp [Trisection.polar]⟩
  · exact ⟨r, 2 * π / 3, hr, by simp; linarith, by simp, by simp⟩
  · exact ⟨r, 4 * π / 3, hr, by simp; linarith, by simp; linarith, by simp; ring_nf⟩

/-- The last ray of a sector is also the first ray of the next one. -/
theorem polar_mem_sector_add_one (c : Fin 3) {r : ℝ} (hr : 0 ≤ r) :
    Trisection.polar r (2 * π * (c : ℝ) / 3 + 2 * π / 3) ∈ Trisection.sector (c + 1) := by
  have hπ := Real.pi_pos
  fin_cases c
  · exact ⟨r, 2 * π / 3, hr, by simp, by simp; linarith, by simp⟩
  · exact ⟨r, 4 * π / 3, hr, by simp; linarith, by simp; linarith, by simp; ring_nf⟩
  · exact ⟨r, 0, hr, by simp, by simp; positivity, by
      have h : 2 * π * (2 : ℝ) / 3 + 2 * π / 3 = 2 * π := by ring
      ext i; fin_cases i <;> simp [Trisection.polar, h]⟩

variable {T : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
  {Φ : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → X.carrier} {piece : Fin 3 → Set X.carrier}

/-- The tube of a diagram is a sector tube. -/
theorem IsDiagramTube.isSectorTube (h : IsDiagramTube T X Φ piece) : IsSectorTube piece Φ := by
  refine ⟨h.isOpenEmbedding, h.isLocalDiffeomorph, h.preimage_eq, ?_⟩
  rw [← h.inter_eq]
  ext p
  simp only [mem_iInter, mem_inter_iff, Fin.forall_fin_succ]
  simp [and_assoc]

/-- The common part of the pieces, from any one of them on. -/
theorem IsDiagramTube.inter_cyclic_eq (h : IsDiagramTube T X Φ piece) (c : Fin 3) :
    piece c ∩ (piece (c + 2) ∩ piece (c + 1)) = Φ '' (univ ×ˢ {0}) := by
  rw [← h.inter_eq]
  ext y
  simp only [mem_inter_iff]
  fin_cases c <;> simp <;> tauto

/-- The map `J` parametrises the face of the colour `c` by the side `A` of the thickened surface `χ`
in the boundary of the model, continued past the surface along the ray of the colour, and the map
`θ` thickens the inside of the face, the piece `c` being the side `t ≤ 0`. -/
structure IsRayFace (T : Trisection.Diagram) {X : Manifold.OrientedManifold.{0} (𝓡 4)}
    (Φ : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → X.carrier)
    (piece : Fin 3 → Set X.carrier) (c : Fin 3)
    (χ : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → (PieceSplitting.boundary (T.k c)).carrier)
    (A : Set (PieceSplitting.boundary (T.k c)).carrier)
    (J : (PieceSplitting.boundary (T.k c)).carrier → X.carrier)
    (θ : (PieceSplitting.boundary (T.k c)).carrier × ℝ → X.carrier) : Prop where
  /-- The thickened surface is open. -/
  isOpenEmbedding : IsOpenEmbedding χ
  /-- It is smooth. -/
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ χ
  /-- The side is a smooth handlebody. -/
  isSmoothHandlebody : Manifold3.IsSmoothHandlebody T.genus A
  /-- It is the positive side. -/
  mem_iff : ∀ x w, χ (x, w) ∈ A ↔ 0 ≤ w 0
  /-- It is bounded by the surface. -/
  frontier_eq : frontier A = range fun x => χ (x, 0)
  /-- The curves of the colour bound discs in it. -/
  exists_disc : ∀ i, ∃ F : closedBall (0 : ℂ) 1 → (PieceSplitting.boundary (T.k c)).carrier,
    IsEmbedding F ∧ range F ⊆ A ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = χ (T.curve c i u, 0)
  /-- The map is smooth. -/
  contMDiffAt : ∀ y ∈ interior A ∪ range χ, ContMDiffAt (𝓡 3) (𝓡 4) ∞ J y
  /-- It is an immersion. -/
  injective_mfderiv : ∀ y ∈ interior A ∪ range χ, Injective (mfderiv (𝓡 3) (𝓡 4) J y)
  /-- It is injective on the side. -/
  injOn : InjOn J A
  /-- The side goes onto the face. -/
  image_eq : J '' A = piece (c + 2) ∩ piece c
  /-- On the thickened surface it is the line of the ray. -/
  apply_surface : ∀ x w, J (χ (x, w)) = Φ (x, rayLine c (shrink 1 w))
  /-- The inside of the face is thickened. -/
  isLocalDiffeomorphAt : ∀ y ∈ interior A,
    IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ θ (y, 0)
  /-- The thickening begins at the face. -/
  apply_zero : ∀ y ∈ A, θ (y, 0) = J y
  /-- The piece is one side of the face. -/
  mem_piece_iff : ∀ y ∈ interior A, ∀ᶠ z in 𝓝 (y, (0 : ℝ)), θ z ∈ piece c ↔ z.2 ≤ 0

/-- **Every face of a diagram** is a piece of a smooth hypersurface with a thickening. -/
theorem IsDiagramTube.exists_rayFace (h : IsDiagramTube T X Φ piece) (c : Fin 3) :
    ∃ χ A J θ, IsRayFace T Φ piece c χ A J θ := by
  have := h.compactSpace
  have := h.compactSpace_surface
  have : T2Space T.surface.carrier :=
    (h.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft (0 :
      EuclideanSpace ℝ (Fin 2)))).t2Space
  obtain ⟨f, e, hd⟩ := h.exists_pieceData c
  obtain ⟨χ, hχo, hχl, hχe⟩ :=
    exists_levelSurface hd.isLocalDiffeomorphOn_chart hd.injOn_chart hd.mem_iff
  set j : (PieceSplitting.boundary (T.k c)).carrier → X.carrier :=
    fun y => f (PieceSplitting.incl y)
  have hinM : ∀ y : (PieceSplitting.boundary (T.k c)).carrier,
      PieceSplitting.incl y ∈ Trisection.model (T.k c) := fun y =>
    (Model.isClosed_model _).frontier_subset (PieceSplitting.range_incl ▸ mem_range_self y)
  have hjc : Continuous j :=
    hd.continuousOn.comp_continuous PieceSplitting.continuous_incl hinM
  have hji : Injective j := fun y z e' =>
    PieceSplitting.incl_injective (hd.injOn (hinM y) (hinM z) e')
  have hjP : ∀ y, j y ∈ piece c := fun y => hd.image_eq ▸ mem_image_of_mem f (hinM y)
  set A : Set (PieceSplitting.boundary (T.k c)).carrier := j ⁻¹' piece (c + 2)
  set B : Set (PieceSplitting.boundary (T.k c)).carrier := j ⁻¹' piece (c + 1)
  have hAc : IsClosed A := (h.isClosed_piece _).preimage hjc
  have hBc : IsClosed B := (h.isClosed_piece _).preimage hjc
  have hAB : A ∪ B = univ := eq_univ_of_forall fun y =>
    ((h.mem_frontier_model_iff c hd.continuousOn hd.injOn hd.image_eq (hinM y)).1
      (PieceSplitting.range_incl ▸ mem_range_self y)).symm
  have hcenter : ∀ x, j (χ (x, 0)) = Φ (x, 0) := fun x => by
    show f (PieceSplitting.incl _) = _
    rw [hχe, show horizontal (shrink 1 (0 : EuclideanSpace ℝ (Fin 1))) = 0 by simp [shrink],
      hd.apply_axis]
  have hinter : A ∩ B = range fun x => χ (x, 0) := by
    ext y
    constructor
    · rintro ⟨h2, h1⟩
      obtain ⟨⟨x, w⟩, ⟨-, rfl : w = 0⟩, hx⟩ := (h.inter_cyclic_eq c).subset ⟨hjP y, h2, h1⟩
      exact ⟨x, hji ((hcenter x).trans hx)⟩
    · rintro ⟨x, rfl⟩
      exact ((h.inter_cyclic_eq c).ge ⟨(x, 0), ⟨mem_univ _, rfl⟩, (hcenter x).symm⟩).2
  have hshr : ∀ w : EuclideanSpace ℝ (Fin 1), ∃ a : ℝ, 0 < a ∧ shrink 1 w = a • w := fun w =>
    ⟨_, by positivity, rfl⟩
  have hlt : ∀ w : EuclideanSpace ℝ (Fin 1), |shrink 1 w 0| < 1 := fun w => by
    simpa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs] using
      norm_shrink_lt (one_pos : (0 : ℝ) < 1) w
  have hsign : ∀ w : EuclideanSpace ℝ (Fin 1), 0 ≤ shrink 1 w 0 ↔ 0 ≤ w 0 := fun w => by
    obtain ⟨a, ha, hwa⟩ := hshr w
    rw [hwa, PiLp.smul_apply, smul_eq_mul, mul_nonneg_iff_of_pos_left ha]
  -- the side of the face is the positive one and runs along the first ray
  have hpos : ∀ x w, 0 ≤ w 0 → j (χ (x, w)) = Φ (x, rayLine c (shrink 1 w)) := fun x w hw => by
    show f (PieceSplitting.incl _) = _
    rw [hχe, horizontal_eq_polar, if_pos ((hsign w).2 hw),
      hd.apply_polar x _ _ (abs_nonneg _) (hlt w) le_rfl Real.pi_pos.le, rayLine_apply,
      abs_of_nonneg ((hsign w).2 hw), mul_zero, zero_div, add_zero]
  have hneg : ∀ x w, w 0 < 0 → χ (x, w) ∈ B := fun x w hw => by
    show f (PieceSplitting.incl _) ∈ piece (c + 1)
    rw [hχe, horizontal_eq_polar, if_neg (fun h0 => hw.not_ge ((hsign w).1 h0)),
      hd.apply_polar x _ _ (abs_nonneg _) (hlt w) Real.pi_pos.le le_rfl, ← mem_preimage,
      h.preimage_eq]
    exact ⟨mem_univ _, polar_mem_sector_add_one c (abs_nonneg _)⟩
  have hAmem : ∀ x w, χ (x, w) ∈ A ↔ 0 ≤ w 0 := fun x w => by
    refine ⟨fun hw => not_lt.1 fun hn => ?_, fun hw => ?_⟩
    · obtain ⟨x', hx'⟩ := hinter.subset ⟨hw, hneg x w hn⟩
      have := congrArg (fun q : T.surface.carrier × EuclideanSpace ℝ (Fin 1) => q.2 0)
        (hχo.injective hx')
      simp at this
      linarith
    · show j (χ (x, w)) ∈ piece (c + 2)
      rw [hpos x w hw, ← mem_preimage, h.preimage_eq, rayLine_apply]
      exact ⟨mem_univ _, polar_mem_sector_add_two c ((hsign w).2 hw)⟩
  have himg : j '' A = piece (c + 2) ∩ piece c := by
    refine Subset.antisymm (image_subset_iff.2 fun y hy => ⟨hy, hjP y⟩) fun z hz => ?_
    obtain ⟨q, hq, rfl⟩ := hd.image_eq.ge hz.2
    obtain ⟨y, rfl⟩ := PieceSplitting.range_incl.ge
      ((h.mem_frontier_model_iff c hd.continuousOn hd.injOn hd.image_eq hq).2 (Or.inr hz.1))
    exact ⟨y, hz.1, rfl⟩
  -- the side is a smooth handlebody
  obtain ⟨η, hη⟩ : ∃ η : A ≃ₜ ↥(piece (c + 2) ∩ piece c), ∀ y, (η y : X.carrier) = j y.1 := by
    have : CompactSpace A := isCompact_iff_compactSpace.1 hAc.isCompact
    refine ⟨Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun y => ⟨j y.1, himg ▸ mem_image_of_mem j y.2⟩)
        ⟨fun a b hab => Subtype.ext (hji (congrArg Subtype.val hab)), fun p => ?_⟩)
      ((hjc.comp continuous_subtype_val).subtype_mk _), fun y => rfl⟩
    obtain ⟨y, hy, hyp⟩ := himg.ge p.2
    exact ⟨⟨y, hy⟩, Subtype.ext hyp⟩
  obtain ⟨ν, hν⟩ := h.face c
  have hhb : Manifold3.IsSmoothHandlebody T.genus A :=
    isSmoothHandlebody_of_thickening hχo hχl hAc hBc hAB hinter (Or.inl rfl)
      (fun x w => by rw [one_mul]; exact hAmem x w) (η.trans ν) fun y => by
        refine Iff.trans ?_ (hν (η y))
        rw [hη]
        exact Iff.rfl
  -- the continuation past the surface
  classical
  set F : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → X.carrier :=
    fun q => Φ (q.1, rayLine c (shrink 1 q.2))
  set J : (PieceSplitting.boundary (T.k c)).carrier → X.carrier := Function.extend χ F j
  have hJc : ∀ q, J (χ q) = F q := fun q => hχo.injective.extend_apply F j q
  have hJA : ∀ y ∈ A, J y = j y := fun y hy => by
    by_cases hr : y ∈ range χ
    · obtain ⟨⟨x, w⟩, rfl⟩ := hr
      rw [hJc, hpos x w ((hAmem x w).1 hy)]
    · exact Function.extend_apply' F j y hr
  have hFs : ∀ q, ContMDiffAt ((𝓡 2).prod (𝓡 1)) (𝓡 4) ∞ F q ∧
      Injective (mfderiv ((𝓡 2).prod (𝓡 1)) (𝓡 4) F q) := fun q => by
    have hs := (isLocalDiffeomorph_shrink (E := EuclideanSpace ℝ (Fin 1)) one_pos q.2)
    have hm : ContMDiffAt (𝓡 1) (𝓡 2) ∞
        (fun w : EuclideanSpace ℝ (Fin 1) => rayLine c (shrink 1 w)) q.2 :=
      (rayLine c).contMDiff.contMDiffAt.comp _ hs.contMDiffAt
    rw [show F = Φ ∘ Prod.map id (fun w => rayLine c (shrink 1 w)) from rfl]
    refine ⟨(h.isLocalDiffeomorph _).contMDiffAt.comp q (contMDiffAt_id.prodMap hm), ?_⟩
    rw [mfderiv_comp q ((h.isLocalDiffeomorph _).mdifferentiableAt (by simp))
        (mdifferentiableAt_id.prodMap (hm.mdifferentiableAt (by simp)))]
    refine (((h.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).injective).comp ?_
    rw [mfderiv_prodMap mdifferentiableAt_id (hm.mdifferentiableAt (by simp)), mfderiv_id]
    refine Injective.prodMap injective_id ?_
    rw [show (fun w : EuclideanSpace ℝ (Fin 1) => rayLine c (shrink 1 w)) = rayLine c ∘ shrink 1
      from rfl, mfderiv_comp q.2 (rayLine c).mdifferentiableAt (hs.mdifferentiableAt (by simp))]
    refine Injective.comp ?_ (hs.mfderivToContinuousLinearEquiv (by simp)).injective
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    exact rayLine_injective c
  have hfrA : frontier A = range fun x => χ (x, 0) := by
    rw [hAc.frontier_eq, ← hinter]
    ext y
    refine ⟨fun hy => ⟨hy.1, ?_⟩, fun hy => ⟨hy.1, fun hi => ?_⟩⟩
    · exact by_contra fun hyB => hy.2 (interior_maximal
        (fun z hz => (hAB.ge (mem_univ z)).resolve_right hz) hBc.isOpen_compl hyB)
    · obtain ⟨x, rfl⟩ := hinter.subset hy
      have ht : Tendsto (fun t : ℝ => χ (x, t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
          (𝓝[<] 0) (𝓝 (χ (x, 0))) :=
        ((hχo.continuous.comp (continuous_const.prodMk
          (continuous_id.smul continuous_const))).tendsto' 0 _ (by simp)).mono_left
          nhdsWithin_le_nhds
      obtain ⟨t, htA, htneg⟩ :=
        ((ht.eventually (isOpen_interior.mem_nhds hi)).and eventually_mem_nhdsWithin).exists
      have := (hAmem _ _).1 (interior_subset htA)
      simp at this
      linarith [show t < (0 : ℝ) from htneg]
  have hJs : ∀ y ∈ interior A ∪ range χ, ContMDiffAt (𝓡 3) (𝓡 4) ∞ J y ∧
      Injective (mfderiv (𝓡 3) (𝓡 4) J y) := by
    rintro y (hy | ⟨q, rfl⟩)
    · have haxis : PieceSplitting.incl y ∉ e '' (univ ×ˢ {0}) := by
        rintro ⟨⟨x, w⟩, ⟨-, rfl : w = 0⟩, hx⟩
        have he : χ (x, 0) = y := PieceSplitting.incl_injective (by
          rw [hχe, ← hx]
          simp [shrink])
        exact (hfrA.ge ⟨x, rfl⟩ : χ (x, 0) ∈ frontier A).2 (he.symm ▸ hy)
      have hl := hd.isLocalDiffeomorphOn ⟨_, hinM y, haxis⟩
      have hev : J =ᶠ[𝓝 y] j := Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds hy)
        fun z hz => hJA z (interior_subset hz)
      refine ⟨(hl.contMDiffAt.comp y
        PieceSplitting.contMDiff_incl.contMDiffAt).congr_of_eventuallyEq hev, ?_⟩
      rw [hev.mfderiv_eq, show j = f ∘ PieceSplitting.incl from rfl,
        mfderiv_comp y (hl.contMDiffAt.mdifferentiableAt (by simp))
        (PieceSplitting.contMDiff_incl.mdifferentiableAt (by simp))]
      exact ((hl.mfderivToContinuousLinearEquiv (by simp)).injective).comp
        (PieceSplitting.injective_mfderiv_incl y)
    · exact contMDiffAt_and_injective_mfderiv_of_comp (hχl q) (funext hJc) (hFs q).1 (hFs q).2
  have hdisc : ∀ i, ∃ F : closedBall (0 : ℂ) 1 → (PieceSplitting.boundary (T.k c)).carrier,
      IsEmbedding F ∧ range F ⊆ A ∧
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = χ (T.curve c i u, 0) := by
    intro i
    obtain ⟨F, hFe, hFr, -, hFc⟩ := h.disc c i
    set G : closedBall (0 : ℂ) 1 → A := fun z => η.symm ⟨F z, hFr (mem_range_self z)⟩
    have hG : ∀ z, j (G z).1 = F z := fun z => by
      rw [← hη]
      simp [G]
    refine ⟨fun z => (G z).1, IsEmbedding.subtypeVal.comp (η.symm.isEmbedding.comp
      ((IsEmbedding.subtypeVal.of_comp_iff (f := fun z => (⟨F z, hFr (mem_range_self z)⟩ :
        ↥(piece (c + 2) ∩ piece c)))).1 hFe)), range_subset_iff.2 fun z => (G z).2,
      fun z u hzu => hji ?_⟩
    rw [hcenter, hG, hFc z u hzu]
  obtain ⟨col, hcol, -, hcol0, hcolm⟩ := PieceSplitting.exists_collar (T.k c)
  have hloc : ∀ y ∈ interior A, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ f (PieceSplitting.incl y) := by
    intro y hy
    refine hd.isLocalDiffeomorphOn ⟨_, hinM y, ?_⟩
    rintro ⟨⟨x, w⟩, ⟨-, rfl : w = 0⟩, hx⟩
    have he : χ (x, 0) = y := PieceSplitting.incl_injective (by
      rw [hχe, ← hx]
      simp [shrink])
    exact (hfrA.ge ⟨x, rfl⟩ : χ (x, 0) ∈ frontier A).2 (he.symm ▸ hy)
  refine ⟨χ, A, J, f ∘ col, hχo, hχl, hhb, hAmem, hfrA, hdisc, fun y hy => (hJs y hy).1,
    fun y hy => (hJs y hy).2, fun y hy z hz e' => hji (by rwa [hJA y hy, hJA z hz] at e'),
    (image_congr hJA).trans himg, fun x w => hJc (x, w), fun y hy => ?_, fun y hy => ?_,
    fun y hy => ?_⟩
  · exact IsLocalDiffeomorphAt.comp (𝓡 4) X.carrier (hcol (y, 0)) (by rw [hcol0]; exact hloc y hy)
  · rw [hJA y hy, comp_apply, hcol0]
  · have h1 := eventually_mem_image_iff (Model.isCompact_model _) hd.continuousOn hd.injOn (hinM y)
      (hloc y hy)
    rw [hd.image_eq] at h1
    filter_upwards [((hcol.contMDiff.continuous.tendsto (y, (0 : ℝ))).eventually
      (by rw [hcol0]; exact h1))] with z hz
    exact hz.trans (hcolm z.1 z.2)

end HandleCalculus

end

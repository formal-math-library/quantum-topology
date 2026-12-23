import Canon.Other.Proofs.Lemmas.Analysis.RadialSqueeze
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.TangentMapFamily
import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.BoundaryChart
import Canon.Other.Proofs.Lemmas.Skein.StatedClosed.Columns
import Canon.Other.Proofs.Lemmas.Skein.Stated.SkeinMap

/-!
# Compressing the chart of a relation

An ambient isotopy supported in the chart of a relation carries the part of the chart over the
box into any open set that the chart meets, or, for a half plane chart, any open set about its
origin.
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff Topology InnerProductSpace

namespace Canon.Skein

/-- A linear map of the plane with positive quadratic form carries a positive frame that comes from
the standard basis to one. -/
lemma isPositiveFrame_comp_of_inner_pos {o : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))}
    {L M : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hM : ∀ v, v ≠ 0 → 0 < ⟪M v, v⟫_ℝ)
    (h : IsPositiveFrame o fun i =>
      L (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ))) :
    IsPositiveFrame o fun i =>
      L (M (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ))) := by
  obtain ⟨f, hf, hfo, hfv⟩ := h
  refine ⟨f, hf, hfo, ?_⟩
  set b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm) with hb
  have hbi : ∀ i, b i =
      EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) := fun i => by
    simp [hb]
  have hdet : 0 < LinearMap.det M := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    set a := M (EuclideanSpace.single 0 1)
    set c := M (EuclideanSpace.single 1 1)
    have hq : ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) →
        0 < a 0 * x * x + (a 1 + c 0) * x * y + c 1 * y * y := fun x y hxy => by
      have hne : x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ≠ 0 := fun e => by
        have e₀ := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e
        have e₁ := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e
        simp at e₀ e₁
        rcases hxy with hx | hy
        exacts [hx e₀, hy e₁]
      have := hM _ hne
      simp only [map_add, map_smul] at this
      simp [PiLp.inner_apply, Fin.sum_univ_two, a, c] at this ⊢
      linarith
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr]
    have hd : 0 < c 1 := by simpa using hq 0 1 (.inr one_ne_zero)
    have := hq (2 * c 1) (-(a 1 + c 0)) (.inl (by positivity))
    have h4 : 0 < 4 * (a 0 * c 1) - (a 1 + c 0) * (a 1 + c 0) := by
      by_contra hn
      push Not at hn
      nlinarith [mul_le_mul_of_nonneg_left hn hd.le]
    nlinarith [sq_nonneg (a 1 - c 0)]
  have key := (f.compLinearMap L).eq_smul_basis_det b
  have hfb : 0 < (f.compLinearMap L) b := by
    simpa [AlternatingMap.compLinearMap_apply, Function.comp_def, hbi] using hfv
  have : 0 < (f.compLinearMap L) fun i => M (b i) := by
    rw [key, AlternatingMap.smul_apply,
      show b.det (fun i => M (b i)) = LinearMap.det M * b.det b from b.det_comp M b,
      Basis.det_self, mul_one, smul_eq_mul]
    exact mul_pos hfb hdet
  simpa [AlternatingMap.compLinearMap_apply, Function.comp_def, hbi] using this

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- An ambient isotopy moves a stated tangle by an isotopy. -/
theorem StatedTangle.isIsotopic_map_family {Φ : ℝ → F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F}
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun p : ℝ × F => Φ p.1 p.2)
    (h0 : ∀ x, Φ 0 x = x) (α : StatedTangle F) : α.IsIsotopic (α.map (Φ 1)) := by
  have hfam : ContMDiff (𝓘(ℝ).prod thickeningModel.tangent) thickeningModel.tangent ∞
      fun p : ℝ × FramedPoint F => framedMap (Φ p.1) p.2 :=
    contMDiff_tangentMap_family (g := fun s => thickMap (Φ s))
      ((hΦ.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
        (contMDiff_snd.comp contMDiff_snd))
  have hid : ∀ q, framedMap (Φ 0) q = q := fun q => by
    have e : thickMap (Φ 0) = id := funext fun z => Prod.ext (h0 z.1) rfl
    show tangentMap thickeningModel thickeningModel (thickMap (Φ 0)) q = q
    rw [e, tangentMap_id]
    rfl
  refine .rel _ _ ⟨Equiv.refl _, fun _ => false, ⟨Equiv.refl _, fun _ => false,
    fun i p => framedMap (Φ p.1) (α.loop i p.2), fun i p => framedMap (Φ p.1) (α.arc i p.2),
    fun i => hfam.comp (contDiff_fst.contMDiff.prodMk
      ((α.isTangleBand.loops.smooth i).comp contDiff_snd.contMDiff)),
    fun i => hfam.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((α.isTangleBand.smooth i).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2)),
    fun s => isTangleBand_map (Φ s) α.isTangleBand, fun i t => hid _, fun i t _ => hid _,
    fun i t => rfl, fun i t _ => rfl⟩, fun i b => ?_⟩
  cases b <;> rfl

variable [T2Space F] {o : ManifoldOrientation (𝓡∂ 2) F}

/-- The plane coordinates of the open box are at squared distance at most `(2 + ‖q‖)²` from `q`. -/
lemma norm_planePoint_sub_le {p : EuclideanSpace ℝ (Fin 3)} (h : ∀ i, |p i| < 1)
    (q : EuclideanSpace ℝ (Fin 2)) : ‖(!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)) - q‖ ^ 2 ≤
      (2 + ‖q‖) ^ 2 := by
  have hn : ‖(!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2))‖ ≤ 2 := by
    refine le_of_sq_le_sq ?_ zero_le_two
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    obtain ⟨a, b⟩ := abs_lt.1 (h 0)
    obtain ⟨a', b'⟩ := abs_lt.1 (h 1)
    nlinarith [mul_pos (sub_pos.2 a) (sub_pos.2 b), mul_pos (sub_pos.2 a') (sub_pos.2 b')]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2

/-- An ambient isotopy carries the box part of a plane chart to that of a chart inside an open set
that the chart meets. -/
theorem exists_compress_plane {ψ : EuclideanSpace ℝ (Fin 2) → F} (hψ : IsPositivePlaneChart o ψ)
    {W : Set F} (hW : IsOpen W) {q : EuclideanSpace ℝ (Fin 2)} (hq : ψ q ∈ W) :
    ∃ (Φ : F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F) (ψ' : EuclideanSpace ℝ (Fin 2) → F),
      IsPositivePlaneChart o ψ' ∧ (∀ v, ψ' v ∈ W) ∧
      (∀ p ∈ modelBox, Φ (ψ (Skein.planePoint p)) = ψ' (Skein.planePoint p)) ∧
      ∀ α : StatedTangle F, α.IsIsotopic (α.map Φ) := by
  obtain ⟨ρ, hρ, hρW⟩ := Metric.mem_nhds_iff.1
    ((hW.preimage hψ.1.continuous).mem_nhds (show q ∈ ψ ⁻¹' W from hq))
  set δ := min ρ 1
  have hδ : 0 < δ := lt_min hρ one_pos
  have hδ₁ : δ ≤ 1 := min_le_right _ _
  set C := (2 + ‖q‖) ^ 2 with hC
  set β : ℝ → ℝ → ℝ := fun s r =>
    Real.smoothTransition s * Real.smoothTransition (C + 1 - r)
  have hβ : ∀ s, IsSqueezeWeight (β s) := fun s =>
    isSqueezeWeight_step ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ C
  have hoff : ∀ s r, C + 1 ≤ r → β s r = 0 := fun s r hr => by
    simp [β, Real.smoothTransition.zero_of_nonpos (show C + 1 - r ≤ 0 by linarith)]
  set g : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun s => radialSqueeze δ (β s) q
  have hg : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 2) => g z.1 z.2 :=
    contDiff_radialSqueeze ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_snd))) δ q
  obtain ⟨Φ, hΦ, hΦψ, hΦid, -⟩ := exists_diffeomorph_extend hψ.1 hψ.2.1
    (StatedClosed.IsPositivePlaneChart.bijective_differential hψ)
    (g := g) (hg.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd))
    (fun s => ⟨injective_radialSqueeze hδ hδ₁ (hβ s) q,
      surjective_radialSqueeze (hβ s) (by positivity) (hoff s) q⟩)
    (fun s p => by rw [mfderiv_eq_fderiv]; exact bijective_fderiv_radialSqueeze hδ hδ₁ (hβ s) q p)
    (isCompact_closedBall q √(C + 1)) fun s p hp => by
      have hr : C + 1 ≤ ‖p - q‖ ^ 2 := by
        rw [Metric.mem_closedBall, not_le, dist_eq_norm] at hp
        exact (Real.lt_sq_of_sqrt_lt hp).le
      simp [g, radialSqueeze, squeezeFactor, hoff s _ hr]
  set h := radialSqueeze δ (fun _ => (1 : ℝ)) q
  have hhs : ContDiff ℝ ∞ h := contDiff_radialSqueeze_one δ q
  have hho : Topology.IsOpenEmbedding h := isOpenEmbedding_radialSqueeze hδ hδ₁ q
  refine ⟨Φ 1, ψ ∘ h, ⟨hψ.1.comp hho, hψ.2.1.comp hhs.contMDiff, fun p => ?_⟩, fun v => ?_,
    fun p hp => ?_, fun α => StatedTangle.isIsotopic_map_family hΦ (fun x => hΦid 0 ?_ x) α⟩
  · refine (congrArg (IsPositiveFrame _) (funext fun i => ?_)).mp
      (isPositiveFrame_comp_of_inner_pos (L := (differential (𝓡 2) (𝓡∂ 2) ψ (h p)).toLinearMap)
        (M := (fderiv ℝ h p).toLinearMap)
        (fun v hv => inner_fderiv_radialSqueeze_pos hδ hδ₁ isSqueezeWeight_one q p hv)
        (hψ.2.2 (h p)))
    have e := mfderiv_comp p (f := h) (hψ.2.1.mdifferentiableAt (by simp))
      (hhs.contMDiff.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at e
    exact (DFunLike.congr_fun e _).symm
  · exact hρW (Metric.mem_ball.2 ((dist_eq_norm (h v) q).trans_lt
      ((norm_radialSqueeze_sub_lt hδ q v).trans_le (min_le_left _ _))))
  · rw [hΦψ]
    have hle : ‖Skein.planePoint p - q‖ ^ 2 ≤ C := norm_planePoint_sub_le hp q
    have : β 1 (‖Skein.planePoint p - q‖ ^ 2) = 1 := by
      simp [β, Real.smoothTransition.one_of_one_le
          (show 1 ≤ C + 1 - ‖Skein.planePoint p - q‖ ^ 2 by linarith)]
    show ψ (radialSqueeze δ (β 1) q _) = ψ (radialSqueeze δ (fun _ => 1) q _)
    rw [radialSqueeze, radialSqueeze, squeezeFactor, squeezeFactor, this]
  · funext p
    simp [g, β, radialSqueeze, squeezeFactor]

/-- A squeeze towards the origin keeps the side of the axis. -/
lemma radialSqueeze_zero_nonneg_iff {δ : ℝ} (hδ : 0 < δ) {γ : ℝ → ℝ} (hγ : IsSqueezeWeight γ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ (radialSqueeze δ γ (0 : EuclideanSpace ℝ (Fin 2)) v) 0 ↔ 0 ≤ v 0 := by
  simp [radialSqueeze, mul_nonneg_iff_of_pos_left (squeezeFactor_pos hδ hγ (sq_nonneg ‖v‖))]

/-- A squeeze towards the origin keeps the half plane. -/
lemma mapsTo_radialSqueeze_halfPlane {δ : ℝ} (hδ : 0 < δ) {γ : ℝ → ℝ} (hγ : IsSqueezeWeight γ) :
    MapsTo (radialSqueeze δ γ (0 : EuclideanSpace ℝ (Fin 2))) (range (𝓡∂ 2)) (range (𝓡∂ 2)) :=
  fun v hv => by
    rw [range_modelWithCornersEuclideanHalfSpace] at hv ⊢
    exact (radialSqueeze_zero_nonneg_iff hδ hγ v).2 hv

/-- The squeeze of weight one towards the origin is an open embedding of the half plane. -/
lemma isOpenEmbedding_halfPlaneMap_radialSqueeze {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    Topology.IsOpenEmbedding
      (halfPlaneMap (radialSqueeze δ (fun _ => (1 : ℝ)) (0 : EuclideanSpace ℝ (Fin 2)))) := by
  set h := radialSqueeze δ (fun _ => (1 : ℝ)) (0 : EuclideanSpace ℝ (Fin 2))
  have hhm : ∀ x, (𝓡∂ 2) (halfPlaneMap h x) = h ((𝓡∂ 2) x) :=
    coe_halfPlaneMap (mapsTo_radialSqueeze_halfPlane hδ isSqueezeWeight_one)
  have hc : Continuous (halfPlaneMap h) := (𝓡∂ 2).continuous_symm.comp
    ((contDiff_radialSqueeze_one δ 0).continuous.comp (𝓡∂ 2).continuous)
  refine .of_continuous_injective_isOpenMap hc (fun x y e => (𝓡∂ 2).injective
    (injective_radialSqueeze hδ hδ₁ isSqueezeWeight_one 0
      ((hhm x).symm.trans ((congrArg _ e).trans (hhm y))))) fun O hO => ?_
  have e : halfPlaneMap h '' O = (𝓡∂ 2) ⁻¹' {y | ‖y - 0‖ < δ} ∩
      (fun y => (𝓡∂ 2).symm (radialUnsqueeze δ 0 ((𝓡∂ 2) y))) ⁻¹' O := by
    refine Subset.antisymm ?_ fun y hy => ⟨_, hy.2, (𝓡∂ 2).injective ((hhm _).trans ?_)⟩
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [mem_preimage, hhm]
        exact norm_radialSqueeze_sub_lt hδ 0 _
      · rw [mem_preimage, hhm, radialUnsqueeze_radialSqueeze hδ, (𝓡∂ 2).left_inv]
        exact hx
    · have hr : radialUnsqueeze δ 0 ((𝓡∂ 2) y) ∈ range (𝓡∂ 2) := by
        rw [range_modelWithCornersEuclideanHalfSpace]
        refine (radialSqueeze_zero_nonneg_iff hδ isSqueezeWeight_one _).1 ?_
        rw [radialSqueeze_radialUnsqueeze hδ hy.1]
        exact y.2
      rw [(𝓡∂ 2).right_inv hr]
      exact radialSqueeze_radialUnsqueeze hδ hy.1
  rw [e]
  exact ((𝓡∂ 2).continuous_symm.comp_continuousOn ((continuousOn_radialUnsqueeze 0).comp
    (𝓡∂ 2).continuous.continuousOn fun y hy => hy)).isOpen_inter_preimage
    ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).preimage
      (𝓡∂ 2).continuous) hO

/-- An ambient isotopy carries the box part of a half plane chart to that of a chart inside an
open set about its origin. -/
theorem exists_compress_halfPlane {ψ : EuclideanHalfSpace 2 → F}
    (hψ : IsPositiveHalfPlaneChart o ψ) {W : Set F} (hW : IsOpen W)
    (hq : ψ (halfPlanePoint 0) ∈ W) :
    ∃ (Φ : F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F) (ψ' : EuclideanHalfSpace 2 → F),
      IsPositiveHalfPlaneChart o ψ' ∧ (∀ v, ψ' v ∈ W) ∧
      (∀ p ∈ halfBox, Φ (ψ (halfPlanePoint p)) = ψ' (halfPlanePoint p)) ∧
      ∀ α : StatedTangle F, α.IsIsotopic (α.map Φ) := by
  have hz : (halfPlanePoint 0).1 = (0 : EuclideanSpace ℝ (Fin 2)) := by
    rw [val_halfPlanePoint (by simp)]
    ext i
    fin_cases i <;> simp
  have hn : ψ ⁻¹' W ∈ 𝓝 (halfPlanePoint 0) := (hW.preimage hψ.1.continuous).mem_nhds hq
  rw [(𝓡∂ 2).isClosedEmbedding.isInducing.nhds_eq_comap] at hn
  obtain ⟨U, hU, hUW⟩ := Filter.mem_comap.1 hn
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 hU
  set δ := min ρ 1
  have hδ : 0 < δ := lt_min hρ one_pos
  have hδ₁ : δ ≤ 1 := min_le_right _ _
  set β : ℝ → ℝ → ℝ := fun s r =>
    Real.smoothTransition s * Real.smoothTransition (4 + 1 - r)
  have hβ : ∀ s, IsSqueezeWeight (β s) := fun s =>
    isSqueezeWeight_step ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ 4
  have hoff : ∀ s r, 4 + 1 ≤ r → β s r = 0 := fun s r hr => by
    simp [β, Real.smoothTransition.zero_of_nonpos (show 4 + 1 - r ≤ 0 by linarith)]
  set g : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun s => radialSqueeze δ (β s) 0
  have hg : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 2) => g z.1 z.2 :=
    contDiff_radialSqueeze ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_snd))) δ 0
  have hsign : ∀ {γ : ℝ → ℝ}, IsSqueezeWeight γ → ∀ v : EuclideanSpace ℝ (Fin 2),
      0 ≤ (radialSqueeze δ γ (0 : EuclideanSpace ℝ (Fin 2)) v) 0 ↔ 0 ≤ v 0 :=
    fun hγ v => radialSqueeze_zero_nonneg_iff hδ hγ v
  have hmap : ∀ {γ : ℝ → ℝ}, IsSqueezeWeight γ →
      MapsTo (radialSqueeze δ γ (0 : EuclideanSpace ℝ (Fin 2))) (range (𝓡∂ 2)) (range (𝓡∂ 2)) :=
    fun hγ => mapsTo_radialSqueeze_halfPlane hδ hγ
  have hbijd : ∀ {γ : ℝ → ℝ}, IsSqueezeWeight γ → ContDiff ℝ ∞
      (radialSqueeze δ γ (0 : EuclideanSpace ℝ (Fin 2))) → ∀ x,
      Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2)
        (halfPlaneMap (radialSqueeze δ γ (0 : EuclideanSpace ℝ (Fin 2)))) x) :=
    fun {γ} hγ hs x => by
      rw [mfderiv_halfPlaneMap hs (hmap hγ)]
      exact bijective_fderiv_radialSqueeze (V := EuclideanSpace ℝ (Fin 2)) hδ hδ₁ hγ 0 _
  have hbij : ∀ s, Bijective (halfPlaneMap (g s)) := fun s => by
    refine ⟨fun x y e => ?_, fun y => ?_⟩
    · refine (𝓡∂ 2).injective (injective_radialSqueeze hδ hδ₁ (hβ s) 0 ?_)
      simpa [coe_halfPlaneMap (hmap (hβ s)), g] using congrArg (𝓡∂ 2) e
    · obtain ⟨v, hv⟩ := surjective_radialSqueeze (δ := δ) (hβ s) (by norm_num) (hoff s)
        (0 : EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 2) y)
      refine ⟨⟨v, (hsign (hβ s) v).1 ?_⟩, (𝓡∂ 2).injective ?_⟩
      · rw [hv]; exact y.2
      · rw [coe_halfPlaneMap (hmap (hβ s))]
        exact hv
  have hgs : ∀ s, ContDiff ℝ ∞ (g s) := fun s => by
    have h' := hg.comp
        ((contDiff_const (c := s)).prodMk (contDiff_id (E := EuclideanSpace ℝ (Fin 2))))
    simpa only [Function.comp_def, id_eq] using h'
  have : Nonempty (EuclideanHalfSpace 2) := ⟨halfPlanePoint 0⟩
  obtain ⟨Φ, hΦ, hΦψ, hΦid, -⟩ := exists_diffeomorph_extend hψ.1 hψ.2.1
    hψ.bijective_differential (g := fun s => halfPlaneMap (g s))
    (contMDiff_halfPlaneMap hg fun s => hmap (hβ s)) hbij
    (fun s x => hbijd (hβ s) (hgs s) x)
    ((𝓡∂ 2).isClosedEmbedding.isCompact_preimage
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) √(4 + 1))) fun s p hp => by
      have hr : 4 + 1 ≤ ‖(𝓡∂ 2) p‖ ^ 2 := by
        rw [mem_preimage, Metric.mem_closedBall, not_le, dist_zero_right] at hp
        exact (Real.lt_sq_of_sqrt_lt hp).le
      refine (𝓡∂ 2).injective ((coe_halfPlaneMap (hmap (hβ s)) p).trans ?_)
      show g s ((𝓡∂ 2) p) = (𝓡∂ 2) p
      simp only [g, radialSqueeze, squeezeFactor, sub_zero]
      rw [hoff s _ hr]
      simp
  set h := radialSqueeze δ (fun _ => (1 : ℝ)) (0 : EuclideanSpace ℝ (Fin 2))
  have hhs : ContDiff ℝ ∞ h := contDiff_radialSqueeze_one δ 0
  have hhm : ∀ x, (𝓡∂ 2) (halfPlaneMap h x) = h ((𝓡∂ 2) x) :=
    coe_halfPlaneMap (hmap isSqueezeWeight_one)
  have hhsm : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (halfPlaneMap h) :=
    contMDiff_halfPlaneMap_of_contDiff hhs (hmap isSqueezeWeight_one)
  have hho : Topology.IsOpenEmbedding (halfPlaneMap h) :=
    isOpenEmbedding_halfPlaneMap_radialSqueeze hδ hδ₁
  refine ⟨Φ 1, ψ ∘ halfPlaneMap h, ⟨hψ.1.comp hho, hψ.2.1.comp hhsm, fun x => ?_⟩, fun v => ?_,
    fun p hp => ?_, fun α => StatedTangle.isIsotopic_map_family hΦ (fun x => hΦid 0 ?_ x) α⟩
  · refine (congrArg (IsPositiveFrame _) (funext fun i => ?_)).mp
      (isPositiveFrame_comp_of_inner_pos
        (L := (differential (𝓡∂ 2) (𝓡∂ 2) ψ (halfPlaneMap h x)).toLinearMap)
        (M := (fderiv ℝ h ((𝓡∂ 2) x)).toLinearMap)
        (fun v hv => inner_fderiv_radialSqueeze_pos hδ hδ₁ isSqueezeWeight_one 0 _ hv)
        (hψ.2.2 (halfPlaneMap h x)))
    have e := mfderiv_comp x (f := halfPlaneMap h) (hψ.2.1.mdifferentiableAt (by simp))
      (hhsm.mdifferentiableAt (by simp))
    rw [mfderiv_halfPlaneMap hhs (hmap isSqueezeWeight_one)] at e
    exact (DFunLike.congr_fun e _).symm
  · refine hUW (hρU (Metric.mem_ball.2 ?_))
    show dist ((halfPlaneMap h v).1) ((halfPlanePoint 0).1) < ρ
    rw [hz, dist_zero_right, show (halfPlaneMap h v).1 = h v.1 from hhm v]
    have := norm_radialSqueeze_sub_lt hδ (0 : EuclideanSpace ℝ (Fin 2)) v.1
    rw [sub_zero] at this
    exact this.trans_le (min_le_left _ _)
  · rw [hΦψ]
    set v := (𝓡∂ 2) (halfPlanePoint p)
    have hle : ‖v - 0‖ ^ 2 ≤ (2 + ‖(0 : EuclideanSpace ℝ (Fin 2))‖) ^ 2 := by
      rw [show v = !₂[p 0, p 1] from val_halfPlanePoint hp.1]
      exact norm_planePoint_sub_le hp.2 0
    have hv : ‖v - 0‖ ^ 2 ≤ 4 := by norm_num at hle ⊢; exact hle
    have : β 1 (‖v - 0‖ ^ 2) = 1 := by
      show Real.smoothTransition 1 * Real.smoothTransition (4 + 1 - ‖v - 0‖ ^ 2) = 1
      rw [Real.smoothTransition.one, one_mul,
        Real.smoothTransition.one_of_one_le (by linarith)]
    refine congrArg ψ ((𝓡∂ 2).injective ?_)
    rw [coe_halfPlaneMap (hmap (hβ 1)), coe_halfPlaneMap (hmap isSqueezeWeight_one)]
    show radialSqueeze δ (β 1) 0 v = radialSqueeze δ (fun _ => (1 : ℝ)) 0 v
    rw [radialSqueeze, radialSqueeze, squeezeFactor, squeezeFactor, this]
  · funext p
    refine (𝓡∂ 2).injective ((coe_halfPlaneMap (hmap (hβ 0)) p).trans ?_)
    simp [β, radialSqueeze, squeezeFactor]

end Canon.Skein

end

import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeotopy
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy

/-!
# Changing the chart of a local model

Two positive embeddings of space with the same centre differ, after the second is scaled down, by
the end of a supported diffeotopy. So a link that agrees with a local model in the cube of the
first is isotopic to one that agrees with the same model in a small cube of the second.
-/

noncomputable section

open Set Filter Function Module Metric
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : ManifoldOrientation I M}
  {φ Φ : EuclideanSpace ℝ (Fin 3) → M}

/-- A positive dilation of space is a positive embedding. -/
lemma isPositiveEmbedding_smul {δ : ℝ} (hδ : 0 < δ) :
    IsPositiveEmbedding (standardOrientation 3) fun p : EuclideanSpace ℝ (Fin 3) => δ • p := by
  refine isPositiveEmbedding_of_isOrientationPreserving (contDiff_id.const_smul δ).contMDiff
    (smul_right_injective _ hδ.ne') fun x => ?_
  have hd : differential (𝓡 3) (𝓡 3) (fun p : EuclideanSpace ℝ (Fin 3) => δ • p) x =
      δ • ContinuousLinearMap.id ℝ _ := by
    rw [Closure.differential_eq_fderiv]
    exact ((hasFDerivAt_id x).const_smul δ).fderiv
  rw [hd]
  exact (preservesOrientation_self_iff_det_pos _ _).2 (by
    rw [show (δ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).toLinearMap =
      δ • LinearMap.id from rfl, LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact pow_pos hδ _)

/-- A positive embedding scaled down is a positive embedding. -/
lemma IsPositiveEmbedding.comp_smul (hΦ : IsPositiveEmbedding o Φ) {δ : ℝ} (hδ : 0 < δ) :
    IsPositiveEmbedding o fun p => Φ (δ • p) :=
  (isPositiveEmbedding_smul hδ).comp hΦ.2.1 hΦ.1.injective hΦ.isOrientationPreserving

/-- The cube of the local models lies in the ball of radius two. -/
lemma modelBox_subset_ball : modelBox ⊆ ball (0 : EuclideanSpace ℝ (Fin 3)) 2 := fun p hp => by
  have h : ∀ i, p i ^ 2 < 1 := fun i => (sq_lt_one_iff_abs_lt_one _).2 (hp i)
  rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_lt' two_pos, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  linarith [h 0, h 1, h 2]

variable [T2Space M]

/-- A change of chart at a common centre is, on a small cube of the second chart, carried out by an
isotopy resting outside the first chart: links agreeing with any model in the first chart go in
one step to links agreeing with it in the scaled second chart, the rest of the link being moved by
one map, which moves points only inside the first chart. -/
theorem exists_isPinnedStep_agreesWith_chart (hφ : IsPositiveEmbedding o φ)
    (hΦ : IsPositiveEmbedding o Φ) (h0 : φ 0 = Φ 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), IsPositiveEmbedding o (fun p => Φ (δ • p)) ∧
      ∃ f : TangentBundle I M → TangentBundle I M,
        (∀ a, (f a).proj ∈ insert a.proj (range φ)) ∧ ∀ K S (L : FramedLink I M),
        AgreesWith φ K S L →
          ∃ L' : FramedLink I M, L.IsPinnedStep id (range φ) L' ∧
            AgreesWith (fun p => Φ (δ • p)) (f '' K) S L' := by
  set U := Φ ⁻¹' range φ with hUdef
  have hU : IsOpen U := hφ.1.isOpen_range.preimage hΦ.2.1.continuous
  have h0U : (0 : EuclideanSpace ℝ (Fin 3)) ∈ U := ⟨0, h0⟩
  set e := invFun φ ∘ Φ with hedef
  have he : ∀ q ∈ U, φ (e q) = Φ q := fun q hq => invFun_eq hq
  have hes : ContDiffOn ℝ ∞ e U := fun q hq => by
    obtain ⟨p, hp⟩ := hq
    have h := contMDiffAt_invFun hφ.2.1 hφ.1 (hφ.bijective_mfderiv p)
    rw [hp] at h
    exact (contMDiffAt_iff_contDiffAt.1 (h.comp q (hΦ.2.1 q))).contDiffWithinAt
  have he0 : e 0 = 0 := by
    rw [hedef, comp_apply, ← h0, leftInverse_invFun hφ.1.injective]
  have hed : ContMDiffAt (𝓡 3) (𝓡 3) ∞ e 0 :=
    (hes.contDiffAt (hU.mem_nhds h0U)).contMDiffAt
  have hdet : 0 < LinearMap.det (fderiv ℝ e 0).toLinearMap := by
    have hcomp : PreservesOrientationAt (standardOrientation 3) o (φ ∘ e) 0 :=
      PreservesOrientationAt.congr (hΦ.isOrientationPreserving 0)
        (eventually_of_mem (hU.mem_nhds h0U) he)
    have h : PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) e 0 :=
      PreservesOrientationAt.of_comp_left (hφ.isOrientationPreserving (e 0)) hcomp
        (hφ.2.1.mdifferentiableAt (by simp)) (hed.mdifferentiableAt (by simp))
    have h' := (preservesOrientation_self_iff_det_pos _ _).1 h
    rwa [Closure.differential_eq_fderiv] at h'
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU 0 h0U
  filter_upwards [LocalDiffeotopy.exists_isSupportedDiffeotopic_germ hU h0U hes he0 hdet two_pos,
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hr))]
    with δ hG (hδ : 0 < δ) (hδr : δ < r / 2)
  refine ⟨hΦ.comp_smul hδ, ?_⟩
  obtain ⟨G, ⟨g, C, hC, hg, hgC, hg0, rfl, hinj, himm⟩, hGe⟩ := hG
  have hb := hφ.bijective_mfderiv
  have hsm := contMDiff_extendById hφ.2.1 hφ.1 hb hg hC hgC
  have hs : ∀ s, ContMDiff I I ∞ (extendById φ (g s)) := fun s =>
    hsm.comp (contMDiff_const.prodMk contMDiff_id)
  have hi := injective_extendById hφ.1 hgC hinj
  set Ψ := extendById φ (g 1) with hΨ
  have heq : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 2, Ψ (φ p) = Φ (δ • p) := fun p hp => by
    rw [hΨ, extendById_apply hφ.1.injective, hGe p (ball_subset_closedBall hp)]
    refine he _ (hrU ?_)
    rw [mem_ball_zero_iff] at hp ⊢
    rw [norm_smul, Real.norm_of_nonneg hδ.le]
    nlinarith [norm_nonneg p]
  refine ⟨tangentMap I I Ψ, fun a => ?_, fun K S L hL => ?_⟩
  · show Ψ a.proj ∈ insert a.proj (range φ)
    by_cases h : a.proj ∈ range φ
    · obtain ⟨q, hq⟩ := h
      rw [← hq, hΨ, extendById_apply hφ.1.injective]
      exact .inr (mem_range_self _)
    · exact .inl (extend_apply' _ _ _ h)
  obtain ⟨L', hstep, hsupp⟩ :=
    FramedLink.exists_isPinnedStep_map_extendById hφ.2.1 hφ.1 hb hg hC hgC hg0 hinj himm L
  refine ⟨L', hstep, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ ⟨p, hp, hpe⟩
    have hqp : Ψ (φ p) = Ψ q.proj := (heq p (modelBox_subset_ball hp)).trans hpe
    exact Set.disjoint_left.1 hL.1 ⟨q, hq, rfl⟩ ⟨p, hp, hi 1 hqp⟩
  · rw [hsupp, hL.2, image_union, localPiece, localPiece, image_image]
    refine congrArg _ (image_congr fun p hp => ?_)
    have hev : (fun q => Φ (δ • q)) =ᶠ[𝓝 p] Ψ ∘ φ :=
      eventually_of_mem (isOpen_ball.mem_nhds (modelBox_subset_ball hp.2))
        fun q hq => (heq q hq).symm
    rw [← tangentMap_comp_at _ ((hs 1).mdifferentiableAt (by simp))
      (hφ.2.1.mdifferentiableAt (by simp))]
    refine Bundle.TotalSpace.ext hev.self_of_nhds.symm (heq_of_eq ?_)
    show mfderiv (𝓡 3) I (Ψ ∘ φ) p vertical =
      mfderiv (𝓡 3) I (fun q => Φ (δ • q)) p vertical
    rw [hev.mfderiv_eq]
    rfl

end Canon.Skein

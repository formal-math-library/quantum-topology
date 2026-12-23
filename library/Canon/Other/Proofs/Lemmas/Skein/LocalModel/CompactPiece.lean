import Canon.Other.Proofs.Lemmas.Skein.Finiteness.SqueezeMaps
import Canon.Other.Proofs.Lemmas.Skein.PointRemoval.Move

/-!
# The compact part of a ball that carries a local model

The coordinates that carry a local model can be taken with image in the image of a closed ball.
An isotopy of the manifold squeezes that closed ball into any neighbourhood of its centre.
-/

noncomputable section

open Set Function Metric Bundle Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : ManifoldOrientation I M}
  {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- Coordinates that agree with the given ones on the model box and have their image in the image
of the closed ball of radius six. -/
lemma IsPositiveEmbedding.exists_range_subset_closedBall (hφ : IsPositiveEmbedding o φ) :
    ∃ ψ : EuclideanSpace ℝ (Fin 3) → M, IsPositiveEmbedding o ψ ∧
      ψ '' modelBox = φ '' modelBox ∧ (∀ S, localPiece (I := I) ψ S = localPiece φ S) ∧
      range ψ ⊆ φ '' closedBall 0 6 := by
  have hψ : IsPositiveEmbedding o (φ ∘ boxMap 1 1) := by
    refine IsPositiveEmbedding.comp (o := standardOrientation 3) ?_ hφ.2.1 hφ.1.injective
      hφ.isOrientationPreserving
    refine isPositiveEmbedding_of_isOrientationPreserving (contDiff_boxMap 1 1).contMDiff
      (injective_boxMap one_ne_zero one_ne_zero) fun p => ?_
    refine PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => ((contDiff_boxMap 1 1).contMDiff y).of_le (by simp))
      (fun y _ => ?_) (mem_univ 0) (preservesOrientationAt_boxMap one_ne_zero one_pos) (mem_univ p)
    rw [show differential (𝓡 3) (𝓡 3) (boxMap 1 1) y = fderiv ℝ (boxMap 1 1) y from
      Closure.differential_eq_fderiv _ _]
    exact bijective_fderiv_boxMap one_ne_zero one_ne_zero y
  have hid : ∀ p ∈ modelBox, boxMap 1 1 p = p := fun p hp => by
    rw [boxMap_of_mem hp]; ext i; fin_cases i <;> simp
  refine ⟨φ ∘ boxMap 1 1, hψ, ?_, fun S => ?_, ?_⟩
  · rw [image_comp, (show boxMap 1 1 '' modelBox = modelBox from
      (image_congr hid).trans (image_id' _))]
  · refine image_congr fun p hp => ?_
    rw [tangentMap_comp (hφ.2.1.mdifferentiable (by simp))
      ((contDiff_boxMap 1 1).contMDiff.mdifferentiable (by simp)), comp_apply]
    congr 1
    refine Bundle.TotalSpace.ext (hid p hp.2) (heq_of_eq ?_)
    show differential (𝓡 3) (𝓡 3) (boxMap 1 1) p vertical = vertical
    rw [Closure.differential_eq_fderiv, fderiv_boxMap_apply]
    ext i
    fin_cases i <;> simp [vertical, Torus.deriv_squash_eq_one (hp.2 2)]
  · rintro _ ⟨p, rfl⟩
    refine ⟨boxMap 1 1 p, ?_, rfl⟩
    have hb := abs_boxMap_lt one_ne_zero one_ne_zero p
    rw [abs_one, mul_one] at hb
    have hsq : ∀ i, ‖boxMap 1 1 p i‖ ^ 2 < 3 ^ 2 := fun i => by
      rw [Real.norm_eq_abs, sq_lt_sq, abs_abs, abs_of_pos (three_pos (α := ℝ))]
      fin_cases i
      exacts [hb.1, hb.2.1, hb.2.2]
    have h2 := EuclideanSpace.norm_sq_eq (boxMap 1 1 p)
    rw [Fin.sum_univ_three] at h2
    rw [mem_closedBall_zero_iff]
    nlinarith [hsq 0, hsq 1, hsq 2, norm_nonneg (boxMap 1 1 p)]

/-- A squeeze of space, supported in the ball of radius seven, carries the ball of radius six
into any ball about the origin. -/
lemma exists_squeeze_family {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => g p.1 p.2) ∧
      (∀ s q, q ∉ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 7 → g s q = q) ∧
      (∀ s, Injective (g s)) ∧ (∀ s q, Injective (fderiv ℝ (g s) q)) ∧ (∀ q, g 0 q = q) ∧
      ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 6, g 1 q ∈ ball 0 ε := by
  obtain ⟨t₁, ht0, ht1, hsmall⟩ : ∃ t₁ : ℝ, 0 ≤ t₁ ∧ t₁ < 1 ∧ (1 - t₁) * 6 < ε := by
    have h := min_le_left 1 (ε / 12)
    have h' := min_le_right 1 (ε / 12)
    have h'' := lt_min one_pos (div_pos hε (by norm_num : (0 : ℝ) < 12))
    exact ⟨1 - min 1 (ε / 12), by linarith, by linarith, by linarith⟩
  have htime : ∀ s, 0 ≤ Real.smoothTransition s * t₁ ∧ Real.smoothTransition s * t₁ < 1 := fun s =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg s) ht0,
      (mul_le_of_le_one_left ht0 (Real.smoothTransition.le_one s)).trans_lt ht1⟩
  refine ⟨fun s => radialSqueeze 6 7 (Real.smoothTransition s * t₁),
    (contDiff_radialSqueeze 6 7).comp
      (((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).prodMk contDiff_snd),
    fun s q hq => ?_,
    fun s => injective_radialSqueeze (by norm_num) (by norm_num) (htime s).1 (htime s).2,
    fun s q => injective_fderiv_radialSqueeze (by norm_num) (by norm_num) (htime s).1 (htime s).2 q,
    fun q => ?_, fun q hq => ?_⟩
  · rw [mem_closedBall_zero_iff, not_le] at hq
    exact radialSqueeze_eq_self (by norm_num) (by norm_num) hq.le _
  · simp [radialSqueeze, Real.smoothTransition.zero]
  · rw [mem_closedBall_zero_iff] at hq
    rw [mem_ball_zero_iff]
    simp only [Real.smoothTransition.one, one_mul]
    rw [norm_radialSqueeze ht0 ht1.le,
      squeezeFun_of_abs_le (by norm_num) (by norm_num) (by rwa [abs_norm])]
    nlinarith [norm_nonneg q]

variable [T2Space M]

/-- The closed ball of radius six is squeezed into any neighbourhood of its centre by an
orientation preserving self-map which moves every link to an isotopic one. -/
lemma IsPositiveEmbedding.exists_squeeze (hφ : IsPositiveEmbedding o φ) {W : Set M}
    (hW : W ∈ 𝓝 (φ 0)) :
    ∃ (k : M → M) (hs : ContMDiff I I ∞ k) (hi : Injective k)
      (ho : IsOrientationPreserving o o k),
      k '' (φ '' closedBall 0 6) ⊆ W ∧
      ∀ L : FramedLink I M, (L.map hs hi ho.injective_mfderiv).IsIsotopic L := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hφ.1.continuous.continuousAt hW :
    φ ⁻¹' W ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 3)))
  obtain ⟨g, hg, hgC, hginj, hgimm, hg0, hg1⟩ := exists_squeeze_family hε
  have hC : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 7) := isCompact_closedBall _ _
  have hb : ∀ q, Bijective (mfderiv (𝓡 3) I φ q) := fun q => hφ.bijective_mfderiv q
  have hsm := contMDiff_extendById hφ.2.1 hφ.1 hb hg hC hgC
  have hs : ∀ s, ContMDiff I I ∞ (extendById φ (g s)) := fun s =>
    hsm.comp (contMDiff_const.prodMk contMDiff_id)
  have hi := injective_extendById hφ.1 hgC hginj
  have hd := injective_mfderiv_extendById hφ.2.1 hφ.1 hb hg hC hgC hgimm
  have hid : extendById φ (g 0) = id := funext fun x => by
    by_cases h : x ∈ range φ
    · obtain ⟨q, rfl⟩ := h
      rw [extendById_apply hφ.1.injective, hg0]
      rfl
    · exact extend_apply' _ _ _ h
  have ho : IsOrientationPreserving o o (extendById φ (g 1)) := fun x => by
    have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    refine preservesOrientation_family (f := fun p : ℝ × M => extendById φ (g p.1) p.2)
      (fun t => (hsm.of_le (by simp)).contMDiffAt) (fun t => ⟨hd t x, ?_⟩) _ o ?_
    · exact (LinearMap.injective_iff_surjective
        (f := (differential I I (extendById φ (g t)) x).toLinearMap)).1 (hd t x)
    · rw [show (fun z => extendById φ (g 0) z) = id from hid, congrFun hid x]
      exact isOrientationPreserving_id o x
  refine ⟨extendById φ (g 1), hs 1, hi 1, ho, ?_,
    fun L => .symm _ _ (.trans _ (L.map (hs 0) (hi 0) (hd 0)) _
      (FramedLink.isIsotopic_of_support_eq (by
        rw [FramedLink.support_map, hid, tangentMap_id, image_id]))
      (.rel _ _ (L.isotopyStep_map_family hsm hi hd rfl rfl (hs 0) (hs 1) (hi 0) (hi 1) (hd 0)
        ho.injective_mfderiv)))⟩
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  rw [extendById_apply hφ.1.injective]
  exact hball (hg1 q hq)

end Canon.Skein

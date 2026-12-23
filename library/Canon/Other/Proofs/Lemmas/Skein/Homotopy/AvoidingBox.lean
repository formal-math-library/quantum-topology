import Canon.Other.Proofs.Lemmas.Skein.Homotopy.CollisionTimes
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Canon.Other.Proofs.Lemmas.Skein.Grading
import Canon.Other.Proofs.Lemmas.Skein.UnionIsotopy

/-!
# Moving a link away from other links and out of an embedded box

A framed link is isotopic to one that avoids finitely many given links. It can also be made to
avoid an embedded box: first it avoids the centre, then repeated small expansions about the centre,
supported in a larger ball, push it out.
-/

noncomputable section

open Set Filter Bundle Function Module
open scoped Manifold ContDiff Topology

namespace Canon

/-- A small radial expansion, supported in a ball and linear on the ball of radius two. -/
lemma exists_expansion (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] :
    ∃ ε : ℝ, 0 < ε ∧ ∃ g : ℝ → V → V, ContDiff ℝ ∞ (fun p : ℝ × V => g p.1 p.2) ∧
      (∃ C, IsCompact C ∧ ∀ s q, q ∉ C → g s q = q) ∧ (∀ s, Injective (g s)) ∧
      (∀ s q, Injective (fderiv ℝ (g s) q)) ∧ (∀ q, g 0 q = q) ∧
      ∀ q ∈ Metric.closedBall (0 : V) 2, g 1 q = (1 + ε) • q := by
  let χ : ContDiffBump (0 : V) := ⟨2, 3, two_pos, by norm_num⟩
  set f : V → V := fun q => χ q • q
  have hf : ContDiff ℝ ∞ f := χ.contDiff.smul contDiff_id
  obtain ⟨C₀, hC₀⟩ := (hf.continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((χ.hasCompactSupport.smul_right (f' := id)).fderiv ℝ)
  obtain ⟨C₁, hC₁, hD⟩ : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ q, ‖fderiv ℝ f q‖ ≤ C₁ :=
    ⟨max C₀ 1, lt_max_of_lt_right one_pos, fun q => (hC₀ q).trans (le_max_left _ _)⟩
  have hlip : ∀ p q, ‖f p - f q‖ ≤ C₁ * ‖p - q‖ := fun p q =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun r _ => hf.differentiable (by simp) r) (fun r _ => hD r) trivial trivial
  set ε := 1 / (2 * C₁)
  have hεpos : 0 < ε := by positivity
  have hεC : ε * C₁ = 1 / 2 := by simp only [ε]; field_simp
  have habs : ∀ s, |Real.smoothTransition s * ε| * C₁ ≤ 1 / 2 := fun s => by
    rw [abs_mul, abs_of_pos hεpos, abs_of_nonneg (Real.smoothTransition.nonneg s), mul_assoc, hεC]
    linarith [Real.smoothTransition.le_one s]
  refine ⟨ε, hεpos, fun s q => q + (Real.smoothTransition s * ε) • f q, ?_, ⟨_,
    χ.hasCompactSupport, fun s q hq => ?_⟩, fun s p q h => ?_, fun s q => ?_, fun q => ?_,
    fun q hq => ?_⟩
  · exact contDiff_snd.add (((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      contDiff_const).smul (hf.comp contDiff_snd))
  · simp [f, image_eq_zero_of_notMem_tsupport hq]
  · set c := Real.smoothTransition s * ε
    have h' : p + c • f p = q + c • f q := h
    have e : p - q = c • (f q - f p) := by
      rw [smul_sub, eq_sub_iff_add_eq, sub_add_eq_add_sub, sub_eq_iff_eq_add, h']
      abel
    have h1 : ‖p - q‖ ≤ 1 / 2 * ‖p - q‖ := by
      refine ((congrArg norm e).trans (norm_smul c (f q - f p))).trans_le ?_
      rw [Real.norm_eq_abs, norm_sub_rev p q]
      refine (mul_le_mul_of_nonneg_left (hlip q p) (abs_nonneg c)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (habs s) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 (by linarith [norm_nonneg (p - q)]))
  · set c := Real.smoothTransition s * ε
    have hd : HasFDerivAt (fun q => q + c • f q) (ContinuousLinearMap.id ℝ V + c • fderiv
        ℝ f q) q :=
      (hasFDerivAt_id q).add ((hf.differentiable (by simp) q).hasFDerivAt.const_smul c)
    rw [hd.fderiv, injective_iff_map_eq_zero]
    intro v hv
    have e : v = -(c • fderiv ℝ f q v) := eq_neg_of_add_eq_zero_left (by simpa using hv)
    have h1 : ‖v‖ ≤ 1 / 2 * ‖v‖ := by
      refine ((congrArg norm e).trans ((norm_neg _).trans (norm_smul c _))).trans_le ?_
      rw [Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left (((fderiv ℝ f q).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hD q) (norm_nonneg _))) (abs_nonneg c)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (habs s) (norm_nonneg _)
    exact norm_eq_zero.1 (by linarith [norm_nonneg v])
  · simp [Real.smoothTransition.zero]
  · simp [f, χ.one_of_mem_closedBall hq, Real.smoothTransition.one, add_smul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [T2Space M] in
/-- A link that avoids a small ball around the centre of an embedded vector space is isotopic to one
avoiding the ball of radius two. -/
lemma FramedLink.exists_isIsotopic_disjoint_ball {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [T2Space M] {φ : V → M}
    (hφ : ContMDiff 𝓘(ℝ, V) I ∞ φ) (hemb : Topology.IsOpenEmbedding φ)
    (hbij : ∀ q, Bijective (mfderiv 𝓘(ℝ, V) I φ q)) (L : FramedLink I M) {δ : ℝ} (hδ : 0 < δ)
    (hL : Disjoint L.image (φ '' Metric.ball 0 δ)) :
    ∃ L' : FramedLink I M, L.IsIsotopic L' ∧ Disjoint L'.image (φ '' Metric.ball 0 2) := by
  obtain ⟨ε, hε, g, hg, ⟨C, hC, hgC⟩, hinj, himm, hg0, hg1⟩ := exists_expansion V
  have hsm := contMDiff_extendById hφ hemb hbij hg hC hgC
  have hs : ∀ s, ContMDiff I I ∞ (extendById φ (g s)) := fun s =>
    hsm.comp (contMDiff_const.prodMk contMDiff_id)
  have hi := injective_extendById hemb hgC hinj
  have hd := injective_mfderiv_extendById hφ hemb hbij hg hC hgC himm
  have h0 : extendById φ (g 0) = id := funext fun x => by
    by_cases h : x ∈ range φ
    · obtain ⟨q, rfl⟩ := h
      rw [extendById_apply hemb.injective, hg0]; rfl
    · exact extend_apply' _ _ _ h
  have key : ∀ m : ℕ, ∃ L' : FramedLink I M, L.IsIsotopic L' ∧
      Disjoint L'.image (φ '' Metric.ball 0 (min 2 ((1 + ε) ^ m * δ))) := by
    intro m
    induction m with
    | zero => exact ⟨L, .refl _, hL.mono_right (image_mono (Metric.ball_subset_ball (by simp)))⟩
    | succ m ih =>
      obtain ⟨L₁, hiso, hd₁⟩ := ih
      refine ⟨L₁.map (hs 1) (hi 1) (hd 1), .trans _ _ _ hiso
        (.trans _ (L₁.map (hs 0) (hi 0) (hd 0)) _ (isIsotopic_of_support_eq ?_)
          (.rel _ _ (L₁.isotopyStep_map_family hsm hi hd rfl rfl
            (hs 0) (hs 1) (hi 0) (hi 1) (hd 0) (hd 1)))), ?_⟩
      · rw [FramedLink.support_map, h0, tangentMap_id, image_id]
      rw [FramedLink.image_map, Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨p, hp, he⟩
      rw [mem_ball_zero_iff, lt_min_iff] at hp
      set q := (1 + ε)⁻¹ • p
      have hnorm : ‖q‖ = (1 + ε)⁻¹ * ‖p‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hq2 : ‖q‖ < 2 := by
        rw [hnorm, inv_mul_lt_iff₀ (by positivity)]; nlinarith
      have hgq : g 1 q = p := by
        rw [hg1 q (mem_closedBall_zero_iff.2 hq2.le), smul_inv_smul₀ (by positivity)]
      refine hd₁.le_bot ⟨hx, q, mem_ball_zero_iff.2 (lt_min hq2 ?_), hi 1 ?_⟩
      · rw [hnorm, inv_mul_lt_iff₀ (by positivity), ← mul_assoc, ← pow_succ']
        exact hp.2
      · rw [extendById_apply hemb.injective, hgq, he]
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 / δ) (lt_add_of_pos_right 1 hε)
  obtain ⟨L', hiso, hd'⟩ := key m
  exact ⟨L', hiso, by rwa [min_eq_left ((div_lt_iff₀ hδ).1 hm).le] at hd'⟩

namespace Skein

variable [FiniteDimensional ℝ E] {ι : Type*} [Finite ι]

/-- A framed link is isotopic, inside any neighbourhood of it, to one that avoids finitely many
given links. -/
theorem exists_isIsotopic_avoiding (hE : finrank ℝ E = 3) (L : FramedLink I M)
    (K : ι → FramedLink I M) {V : Set M} (hV : IsOpen V) (hLV : L.image ⊆ V) :
    ∃ L' : FramedLink I M, L.IsIsotopic L' ∧ L'.image ⊆ V ∧ ∀ i, Disjoint L'.image (K i).image := by
  obtain ⟨L', hiso, hL', hd⟩ := exists_isotopic_disjoint hE L
    (k := fun j : Σ i, Fin (K i).numComponents => (K j.1).curve j.2)
    (fun j => (K j.1).contMDiff_curve j.2) (fun j => (K j.1).periodic_curve j.2) hV hLV
  refine ⟨L', hiso, hL', fun i => Set.disjoint_left.2 fun x hx hx' => ?_⟩
  obtain ⟨j, t, rfl⟩ := FramedLink.mem_image.1 hx'
  exact (hd ⟨i, j⟩).le_bot ⟨hx, t, rfl⟩

/-- A framed link is isotopic to one that avoids finitely many given links and an embedded box. -/
theorem exists_isIsotopic_avoiding_box {o : ManifoldOrientation I M} (hE : finrank ℝ E = 3)
    (L : FramedLink I M) (K : ι → FramedLink I M) {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsPositiveEmbedding o φ) :
    ∃ L' : FramedLink I M, L.IsIsotopic L' ∧ (∀ i, Disjoint L'.image (K i).image) ∧
      Disjoint L'.image (φ '' modelBox) := by
  -- first the centre, then a ball around it
  obtain ⟨L₁, h₁, -, hd₁⟩ := exists_isotopic_disjoint hE L (k := fun _ : Unit => fun _ : ℝ => φ 0)
    (fun _ => contMDiff_const) (fun _ _ => rfl) isOpen_univ (subset_univ _)
  have h0 : φ ⁻¹' L₁.imageᶜ ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 3)) :=
    ((FramedLink.isCompact_image L₁).isClosed.isOpen_compl.preimage hφ.1.continuous).mem_nhds
      fun h => (hd₁ ()).le_bot ⟨h, 0, rfl⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 h0
  obtain ⟨L₂, h₂, hd₂⟩ := L₁.exists_isIsotopic_disjoint_ball hφ.2.1 hφ.1
    (fun q => hφ.bijective_mfderiv q) hδ (Set.disjoint_left.2 fun x hx ⟨p, hp, e⟩ =>
      hball hp (e ▸ hx))
  -- then the links, staying outside a closed ball containing the box
  have hsub : modelBox ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (15 / 8) := fun p hp => by
    have h := EuclideanSpace.norm_sq_eq p
    rw [Fin.sum_univ_three] at h
    have hsq : ∀ i, ‖p i‖ ^ 2 < 1 := fun i => by
      rw [Real.norm_eq_abs, sq_lt_one_iff_abs_lt_one, abs_abs]; exact hp i
    rw [mem_closedBall_zero_iff]
    nlinarith [hsq 0, hsq 1, hsq 2, norm_nonneg p]
  have hcl : IsClosed (φ '' Metric.closedBall 0 (15 / 8)) :=
    ((isCompact_closedBall _ _).image hφ.1.continuous).isClosed
  obtain ⟨L₃, h₃, hV, hd₃⟩ := exists_isIsotopic_avoiding hE L₂ K hcl.isOpen_compl fun x hx h =>
    hd₂.le_bot ⟨hx, image_mono (Metric.closedBall_subset_ball (by norm_num)) h⟩
  exact ⟨L₃, .trans _ _ _ h₁ (.trans _ _ _ h₂ h₃), hd₃,
    Set.disjoint_left.2 fun x hx h => hV hx (image_mono hsub h)⟩

end Skein

end Canon

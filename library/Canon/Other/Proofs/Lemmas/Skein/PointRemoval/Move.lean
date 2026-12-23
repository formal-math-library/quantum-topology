import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Family
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.ChartBox
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.NullSets
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Moving a point by an isotopy in an embedded copy of space

Any point of an embedded copy of space is carried to any other by a self-map which is joined to
the identity by an isotopy supported in a compact part of the copy. The points that a smooth
family of curves meets form a null set in such a copy.
-/

noncomputable section

open Set Function MeasureTheory Bundle Module
open scoped Manifold ContDiff NNReal Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : ManifoldOrientation I M}
  {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- A translation of space on a ball is the end of an isotopy supported in a larger ball. -/
lemma exists_translationIsotopy (ρ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ∃ T U : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ (uncurry T) ∧ ContDiff ℝ ∞ (uncurry U) ∧ (∀ s q, U s (T s q) = q) ∧
      (∀ q, T 0 q = q) ∧ (∃ C, IsCompact C ∧ ∀ s q, q ∉ C → T s q = q) ∧
      ∀ q ∈ Metric.closedBall 0 ρ, T 1 q = q + v := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C₀, hC₀⟩ := ((χ.contDiff (n := ⊤)).continuous_fderiv
    (by simp)).bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ)
  have hC₀' : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0)
  set R : ℝ := max 1 (max ρ (2 * C₀ * ‖v‖)) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRρ : ρ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRC : 2 * C₀ * ‖v‖ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  set X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q => χ (R⁻¹ • q) • v
  have hX : ContDiff ℝ ∞ X := (χ.contDiff.comp (contDiff_id.const_smul R⁻¹)).smul contDiff_const
  have hsmall : ∀ q, ‖fderiv ℝ X q‖₊ ≤ 1 / 2 := fun q => by
    have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => R⁻¹ • q)
        (R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) q :=
      (hasFDerivAt_id q).const_smul R⁻¹
    have h2 := (((χ.contDiff (n := ⊤)).differentiable (by simp)
      (R⁻¹ • q)).hasFDerivAt.comp q h1).smul_const v
    rw [show fderiv ℝ X q = _ from h2.fderiv]
    refine NNReal.coe_le_coe.1 ?_
    rw [coe_nnnorm]
    push_cast
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun a => ?_
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, map_smul, norm_smul]
    rw [Real.norm_of_nonneg (inv_nonneg.2 (zero_le_one.trans hR1))]
    calc R⁻¹ * ‖fderiv ℝ χ (R⁻¹ • q) a‖ * ‖v‖
        ≤ R⁻¹ * (C₀ * ‖a‖) * ‖v‖ := by
          gcongr
          exact ((fderiv ℝ χ (R⁻¹ • q)).le_opNorm a).trans
            (mul_le_mul_of_nonneg_right (hC₀ _) (norm_nonneg a))
      _ = R⁻¹ * (C₀ * ‖v‖) * ‖a‖ := by ring
      _ ≤ 1 / 2 * ‖a‖ := by
          gcongr
          rw [inv_mul_le_iff₀ (zero_lt_one.trans_le hR1)]
          linarith
  obtain ⟨T, U, hT, hU, hUT, -, h0, h1, hfix⟩ := exists_isotopy_of_small hX hsmall
  refine ⟨T, U, hT, hU, hUT, h0, ⟨Metric.closedBall 0 (2 * R), isCompact_closedBall _ _,
    fun s q hq => hfix s q ?_⟩, fun q hq => ?_⟩
  · rw [mem_closedBall_zero_iff, not_le] at hq
    have : χ (R⁻¹ • q) = 0 := χ.zero_of_le_dist (by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (zero_le_one.trans hR1)),
        le_inv_mul_iff₀ (zero_lt_one.trans_le hR1)]
      show R * 2 ≤ ‖q‖
      linarith)
    simp [X, this]
  · rw [mem_closedBall_zero_iff] at hq
    have : χ (R⁻¹ • q) = 1 := χ.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg
        (inv_nonneg.2 (zero_le_one.trans hR1)), inv_mul_le_iff₀ (zero_lt_one.trans_le hR1)]
      show ‖q‖ ≤ R * 1
      linarith)
    rw [h1]; simp [X, this]

/-- Any point of an embedded copy of space is carried to any other at the time one of a smooth
family of immersive injective self-maps of the manifold which starts at the identity, fixes the
framed points outside the copy and is orientation preserving at the time one. -/
lemma IsPositiveEmbedding.exists_moveFamily (hφ : IsPositiveEmbedding o φ)
    (q₀ w : EuclideanSpace ℝ (Fin 3)) :
    ∃ h : ℝ → M → M, ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => h p.1 p.2) ∧
      (∀ s, Injective (h s)) ∧ (∀ s x, Injective (mfderiv I I (h s) x)) ∧ h 0 = id ∧
      IsOrientationPreserving o o (h 1) ∧ h 1 (φ w) = φ q₀ ∧
      ∀ s, ∀ p : TangentBundle I M, p.proj ∉ range φ → tangentMap I I (h s) p = p := by
  obtain ⟨T, U, hT, hU, hUT, h0, ⟨C, hC, hTC⟩, h1⟩ := exists_translationIsotopy ‖w‖ (q₀ - w)
  have hTs : ∀ s, ContDiff ℝ ∞ (T s) := fun s => hT.comp (contDiff_const.prodMk contDiff_id)
  have hUs : ∀ s, ContDiff ℝ ∞ (U s) := fun s => hU.comp (contDiff_const.prodMk contDiff_id)
  have hinj : ∀ s, Injective (T s) := fun s => LeftInverse.injective (hUT s)
  have himm : ∀ s q, Injective (fderiv ℝ (T s) q) := fun s q => by
    refine Injective.of_comp (f := fderiv ℝ (U s) (T s q)) ?_
    rw [← ContinuousLinearMap.coe_comp, ← fderiv_comp q ((hUs s).differentiable (by simp) _)
      ((hTs s).differentiable (by simp) q), show U s ∘ T s = id from funext (hUT s), fderiv_id]
    exact injective_id
  have hb : ∀ q, Bijective (mfderiv (𝓡 3) I φ q) := fun q => hφ.bijective_mfderiv q
  have hsm := contMDiff_extendById hφ.2.1 hφ.1 hb hT hC hTC
  have hs : ∀ s, ContMDiff I I ∞ (extendById φ (T s)) := fun s =>
    hsm.comp (contMDiff_const.prodMk contMDiff_id)
  have hi := injective_extendById hφ.1 hTC hinj
  have hd := injective_mfderiv_extendById hφ.2.1 hφ.1 hb hT hC hTC himm
  have hid : extendById φ (T 0) = id := funext fun x => by
    by_cases h : x ∈ range φ
    · obtain ⟨q, rfl⟩ := h
      rw [extendById_apply hφ.1.injective, h0]; rfl
    · exact extend_apply' _ _ _ h
  have ho : IsOrientationPreserving o o (extendById φ (T 1)) := fun x => by
    have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    refine preservesOrientation_family (f := fun p : ℝ × M => extendById φ (T p.1) p.2)
      (fun t => (hsm.of_le (by simp)).contMDiffAt) (fun t => ⟨hd t x, ?_⟩) _ o ?_
    · exact (LinearMap.injective_iff_surjective
        (f := (differential I I (extendById φ (T t)) x).toLinearMap)).1 (hd t x)
    · rw [show (fun z => extendById φ (T 0) z) = id from hid, congrFun hid x]
      exact isOrientationPreserving_id o x
  refine ⟨fun s => extendById φ (T s), hsm, hi, hd, hid, ho, ?_, fun s p hp =>
    tangentMap_extendById_of_notMem hφ.1 hC hTC fun h => hp (image_subset_range φ C h)⟩
  show extendById φ (T 1) (φ w) = φ q₀
  rw [extendById_apply hφ.1.injective, h1 w (by simp), add_sub_cancel]

/-- Any point of an embedded copy of space is carried to any other by an orientation preserving
injective self-map of the manifold which moves every link to an isotopic one, fixes the framed
points over a closed set containing the complement of the copy and keeps the copy. -/
lemma IsPositiveEmbedding.exists_move (hφ : IsPositiveEmbedding o φ)
    (q₀ w : EuclideanSpace ℝ (Fin 3)) :
    ∃ (h : M → M) (hs : ContMDiff I I ∞ h) (hi : Injective h)
      (ho : IsOrientationPreserving o o h),
      h (φ w) = φ q₀ ∧
      (∀ p : TangentBundle I M, p.proj ∉ range φ → tangentMap I I h p = p) ∧
      ∀ L : FramedLink I M, (L.map hs hi ho.injective_mfderiv).IsIsotopic L := by
  obtain ⟨h, hsm, hi, hd, hid, ho, hw, hfix⟩ := hφ.exists_moveFamily q₀ w
  have hs : ∀ s, ContMDiff I I ∞ (h s) := fun s =>
    hsm.comp (contMDiff_const.prodMk contMDiff_id)
  exact ⟨h 1, hs 1, hi 1, ho, hw, hfix 1,
    fun L => .symm _ _ (.trans _ (L.map (hs 0) (hi 0) (hd 0)) _
      (FramedLink.isIsotopic_of_support_eq (by
        rw [FramedLink.support_map, hid, tangentMap_id, image_id]))
      (.rel _ _ (L.isotopyStep_map_family hsm hi hd rfl rfl (hs 0) (hs 1) (hi 0) (hi 1) (hd 0)
        ho.injective_mfderiv)))⟩

omit [T2Space M] in
/-- Around an interior point there is a positively embedded copy of space centred at it, inside
any given neighbourhood. -/
lemma exists_isPositiveEmbedding_centred [I.Boundaryless] (hE : finrank ℝ E = 3)
    (o : ManifoldOrientation I M) {W : Set M} (hW : IsOpen W) {x : M} (hx : x ∈ W) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → M,
      IsPositiveEmbedding o φ ∧ φ 0 = x ∧ range φ ⊆ W := by
  let L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin, hE])
  set e := extChartAt I x
  have he : IsOpen e.target := isOpen_extChartAt_target x
  set f : EuclideanSpace ℝ (Fin 3) → E := fun p => e x + L p
  have hf : ContDiff ℝ ∞ f := contDiff_const.add L.contDiff
  have hpre : IsOpen ({p | f p ∈ e.target} ∩ (e.symm ∘ f) ⁻¹' W) := by
    refine ContinuousOn.isOpen_inter_preimage ?_ (he.preimage hf.continuous) hW
    exact (continuousOn_extChartAt_symm x).comp hf.continuous.continuousOn fun p hp => hp
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ {p | f p ∈ e.target} ∩ (e.symm ∘ f) ⁻¹' W := by
    refine ⟨by simp [f, e], ?_⟩
    simpa [f, e] using hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hpre 0 h0
  have hcube : {p : EuclideanSpace ℝ (Fin 3) | ∀ i, |p i| < r / 2} ⊆
      Metric.ball 0 r := fun p hp => by
    have hsq : ∀ i, ‖p i‖ ^ 2 < (r / 2) ^ 2 := fun i => by
      rw [Real.norm_eq_abs, sq_lt_sq, abs_abs, abs_of_pos (half_pos hr)]
      exact hp i
    have h := EuclideanSpace.norm_sq_eq p
    rw [Fin.sum_univ_three] at h
    rw [mem_ball_zero_iff]
    nlinarith [hsq 0, hsq 1, hsq 2, norm_nonneg p]
  have hint : ∀ p ∈ {p : EuclideanSpace ℝ (Fin 3) | ∀ i, |p i| < r / 2},
      f p ∈ interior e.target := fun p hp => by
    rw [he.interior_eq]; exact (hball (hcube hp)).1
  obtain ⟨ν, hν, hbox⟩ := exists_sign_isPositiveEmbedding o (F := e.symm ∘ f) (half_pos hr)
    (fun p hp => (contMDiffAt_symm_comp hf.contDiffAt (hint p hp)).contMDiffWithinAt)
    (fun p hp q hq h => by
      refine L.injective (add_left_cancel (a := e x) ?_)
      exact (e.symm.injOn (hball (hcube hp)).1 (hball (hcube hq)).1 h : f p = f q))
    (fun p hp => bijective_mfderiv_symm_comp hf.contDiffAt (hint p hp) (by
      rw [(L.hasFDerivAt.const_add (e x)).fderiv]; exact L.bijective))
  have h6 : 0 < r / 6 := by positivity
  refine ⟨_, hbox (r / 6) (r / 6) h6 h6 (by linarith) (by linarith), ?_, ?_⟩
  · have hm : (0 : EuclideanSpace ℝ (Fin 3)) ∈ modelBox := by simp [modelBox]
    rw [comp_apply, boxMap_of_mem hm, show (!₂[r / 6 * (0 : EuclideanSpace ℝ (Fin 3)) 0,
      r / 6 * (0 : EuclideanSpace ℝ (Fin 3)) 1, ν * (r / 6) * (0 : EuclideanSpace ℝ (Fin 3)) 2] :
        EuclideanSpace ℝ (Fin 3)) = 0 by ext i; fin_cases i <;> simp]
    simp [f, e]
  · rintro _ ⟨p, rfl⟩
    have hν0 : |ν * (r / 6)| = r / 6 := by
      rcases hν with rfl | rfl <;> simp [abs_of_pos h6]
    have hb := abs_boxMap_lt h6.ne' (show ν * (r / 6) ≠ 0 by
      rcases hν with rfl | rfl <;> simp [hr.ne']) p
    rw [abs_of_pos h6, hν0] at hb
    exact (hball (hcube fun i => by fin_cases i <;> simp <;> linarith [hb.1, hb.2.1, hb.2.2])).2

omit [T2Space M] in
/-- In an embedded copy of space the points on the traces of finitely many smooth maps of the
plane form a null set. -/
lemma IsPositiveEmbedding.measure_preimage_range_eq_zero (hφ : IsPositiveEmbedding o φ)
    {ι : Type*} [Countable ι] {f : ι → ℝ × ℝ → M}
    (hf : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (f i)) :
    volume (φ ⁻¹' ⋃ i, range (f i)) = 0 := by
  rw [preimage_iUnion]
  refine measure_iUnion_null fun i => ?_
  refine measure_mono_null (t := (invFun φ ∘ f i) '' (f i ⁻¹' range φ)) ?_ ?_
  · rintro q ⟨p, hp⟩
    exact ⟨p, ⟨q, hp.symm⟩, by rw [comp_apply, hp, leftInverse_invFun hφ.1.injective]⟩
  · refine null_image_of_finrank_lt volume (by simp) _ fun p hp => ?_
    obtain ⟨q, hq⟩ := hp
    refine ((contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := invFun φ) p ?_ (hf i p)))
      ).differentiableAt (by simp)
    rw [← hq]
    exact contMDiffAt_invFun hφ.2.1 hφ.1 (hφ.bijective_mfderiv q)

omit [T2Space M] in
/-- The same for the points of finitely many framed links. -/
lemma IsPositiveEmbedding.measure_preimage_image_eq_zero (hφ : IsPositiveEmbedding o φ)
    (L : FramedLink I M) : volume (φ ⁻¹' L.image) = 0 := by
  refine measure_mono_null (preimage_mono ?_) (hφ.measure_preimage_range_eq_zero
    (f := fun i (p : ℝ × ℝ) => L.curve i p.1)
    fun i => (L.contMDiff_curve i).comp contDiff_fst.contMDiff)
  intro x hx
  obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
  exact mem_iUnion.2 ⟨i, (t, 0), rfl⟩

end Canon.Skein

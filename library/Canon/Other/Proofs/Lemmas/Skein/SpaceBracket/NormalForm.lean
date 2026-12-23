import Canon.Other.Proofs.Lemmas.Knot.GenericProjection
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Labels
import Canon.Other.Proofs.Lemmas.Skein.Grading
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Ambient
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Compression
import Canon.Other.Proofs.Lemmas.Skein.SpaceWindow
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.Shift

/-!
# Local models in general position

Links that differ by local models in a chart are isotopic to links that differ by the same models
in a chart that scales space, whose shadows are in general position and meet a square around the
models nowhere else.
-/

noncomputable section

open Set Filter Function Bundle MeasureTheory
open scoped Manifold ContDiff Topology

namespace Canon.Skein.SpaceBracket

open FrameParity GeneralPosition WritheForm

/-- The scaled cube is given by bounds on the coordinates. -/
lemma mem_smul_modelBox {ε : ℝ} (hε : 0 < ε) {x : E3} :
    x ∈ (ε • ·) '' modelBox ↔ ∀ i, |x i| < ε := by
  constructor
  · rintro ⟨q, hq, rfl⟩ i
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hε]
    nlinarith [hq i]
  · refine fun h => ⟨ε⁻¹ • x, fun i => ?_, smul_inv_smul₀ hε.ne' x⟩
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hε), inv_mul_lt_iff₀ hε]
    simpa using h i

/-- Charts that agree on the cube have the same local pieces. -/
lemma agreesWith_congr {φ φ' : E3 → E3} (h : EqOn φ φ' modelBox)
    {K : Set (TangentBundle (𝓡 3) E3)} {S : Set E3} {L : FramedLink (𝓡 3) E3}
    (hL : AgreesWith φ K S L) : AgreesWith φ' K S L := by
  refine ⟨by rw [← h.image_eq]; exact hL.1, hL.2.trans (congrArg (K ∪ ·) ?_)⟩
  refine image_congr fun q hq => ?_
  have he : φ =ᶠ[𝓝 q] φ' := h.eventuallyEq_of_mem (isOpen_modelBox.mem_nhds hq.2)
  refine TotalSpace.ext he.self_of_nhds (heq_of_eq ?_)
  show mfderiv (𝓡 3) (𝓡 3) φ q vertical = mfderiv (𝓡 3) (𝓡 3) φ' q vertical
  rw [he.mfderiv_eq]
  rfl

/-- The image of a link that agrees with a model. -/
lemma image_eq_of_agreesWith {φ : E3 → E3} {K : Set (TangentBundle (𝓡 3) E3)} {S : Set E3}
    {L : FramedLink (𝓡 3) E3} (hL : AgreesWith φ K S L) :
    L.image = TotalSpace.proj '' K ∪ φ '' (S ∩ modelBox) := by
  rw [FramedLink.image, hL.2, image_union, localPiece, image_image]
  rfl

/-- A positive embedding of space has positive Jacobian determinant. -/
lemma det_pos_of_isPositiveEmbedding {φ : E3 → E3}
    (hφ : IsPositiveEmbedding (standardOrientation 3) φ) (q : E3) :
    0 < (fderiv ℝ φ q).det := by
  obtain ⟨-, -, h, hp⟩ := hφ
  have := (Closure.isPositiveFrame_std (φ q)
    (fun i => differential (𝓡 3) (𝓡 3) φ q (EuclideanSpace.single i (1 : ℝ))) h).1 (hp q)
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  refine this.trans_eq (congrArg Matrix.det ?_)
  ext i j
  simp [LinearMap.toMatrix_apply, Closure.differential_eq_fderiv]

variable {ι : Type*} [Finite ι] {φ : E3 → E3} {K : Set (TangentBundle (𝓡 3) E3)} {T : Set E3}
  {S : ι → Set E3} {L : ι → FramedLink (𝓡 3) E3}

omit [Finite ι] in
/-- Ambient isotopies that agree on the common part outside the chart carry links that differ by
models in a chart to links that differ by them in a chart that scales space. -/
theorem exists_linearChart (hφ : IsPositiveEmbedding (standardOrientation 3) φ)
    (hS : ∀ i, HasTail (S i) T) (hL : ∀ i, AgreesWith φ K (S i) (L i)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ (Θ : AmbientIsotopy) (K' : Set (TangentBundle (𝓡 3) E3))
      (Ψ : ι → AmbientIsotopy), push Θ '' K ⊆ K' ∧
      ∀ i, (∀ p ∈ K, push (Ψ i) p = push Θ p) ∧
        AgreesWith (ε • · : E3 → E3) K' (S i) (moved (Ψ i) (L i)) := by
  have hs : ContDiff ℝ ∞ φ := hφ.2.1.contDiff
  have hbij : ∀ q, Bijective (fderiv ℝ φ q) := fun q => by
    rw [← mfderiv_eq_fderiv]; exact hφ.bijective_mfderiv q
  obtain ⟨ψ, δ, hδ, hψ⟩ := exists_ambientIsotopy_straighten hs hφ.1 hbij
    (det_pos_of_isPositiveEmbedding hφ 0)
  set ε : ℝ := min (1 / 2) (δ / 3)
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hεδ : 3 * ε ≤ δ := by linarith [min_le_right (1 / 2) (δ / 3)]
  choose H _ hHK hA using fun i =>
    exists_shrunk hs hφ.1 hbij hε0 (min_le_left _ _) K T (hS i) (hL i)
  refine ⟨ε, hε0, ψ,
    push ψ '' (K ∪ tangentMap (𝓡 3) (𝓡 3) φ '' shrunkRays ε T), fun i => (H i).trans ψ,
    image_mono subset_union_left, fun i => ⟨fun p hp => ?_, ?_⟩⟩
  · rw [push_trans, comp_apply, hHK i p hp]
  rw [moved_trans]
  refine agreesWith_congr (fun q hq => ?_)
    (agreesWith_moved ψ (hs.comp (contDiff_const_smul ε)) (hA i))
  refine hψ _ ?_
  have h3 : ‖q‖ ≤ 3 := by
    have hc : ∀ j, q j ^ 2 ≤ 1 := fun j => by nlinarith [abs_lt.1 (hq j)]
    have := FrameParity.sq_norm_eq q
    nlinarith [hc 0, hc 1, hc 2, norm_nonneg q]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
  nlinarith

/-- Shrinking is onto the tail inside the cube. -/
lemma exists_shrink_eq {e : ℝ} (he : 0 < e) (he1 : e ≤ 1 / 2) {y : E3}
    (hT : ∀ c : ℝ, c • y ∈ T) (hy2 : y 2 = 0) (hy : y ∈ modelBox) :
    ∃ q ∈ T ∩ modelBox, shrink e 1 q = y := by
  let f : ℝ → ℝ := fun c => flatFactor e 1 (c ^ 2 * ‖y‖ ^ 2) * c
  have hf : Continuous f := ((contDiff_shrinkFactor (ε := e) _ _).continuous.comp
    (by fun_prop : Continuous fun c : ℝ => ((1 : ℝ), c ^ 2 * ‖y‖ ^ 2))).mul continuous_id
  obtain ⟨c, ⟨hc0, -⟩, hc⟩ := intermediate_value_Icc (inv_nonneg.2 he.le) hf.continuousOn
    (show (1 : ℝ) ∈ Icc (f 0) (f e⁻¹) from ⟨le_of_eq_of_le (mul_zero _) zero_le_one,
      (mul_inv_cancel₀ he.ne').ge.trans (mul_le_mul_of_nonneg_right
        (le_shrinkFactor (by linarith) _ _ _ _) (inv_nonneg.2 he.le))⟩)
  have hu : ‖c • y‖ ^ 2 = c ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  refine ⟨c • y, ⟨hT c, fun i => ?_⟩, ?_⟩
  · rcases le_or_gt (7 / 10) (c ^ 2 * ‖y‖ ^ 2) with h | h
    · have : c = 1 := by
        simpa [f, flatFactor, shrinkFactor_of_ge (ε := e) (by norm_num : (2 / 5 : ℝ) < 7 / 10) h]
          using hc
      simpa [this] using hy i
    · refine (PiLp.norm_apply_le (c • y) i).trans_lt ?_
      nlinarith [norm_nonneg (c • y)]
  · have h : shrink e 1 (c • y) = (flatFactor e 1 (‖c • y‖ ^ 2) * c) • y := by
      ext i
      fin_cases i <;> simp [shrink, hy2, mul_assoc]
    rw [h, hu, show flatFactor e 1 (c ^ 2 * ‖y‖ ^ 2) * c = 1 from hc, one_smul]

/-- A shear that differs little from the identity is undone near the origin by an ambient
isotopy that is the identity away from it. -/
theorem exists_untilt : ∃ c : ℝ, 0 < c ∧ ∀ v : ℝ × ℝ, ‖v‖ < c → ∀ r : ℝ, 0 < r →
    ∃ W : AmbientIsotopy,
      (∀ q : E3, ‖q‖ ≤ 2 * r → W.toFun 1 q = q) ∧
      (∀ q : E3, 6 * r ≤ ‖q‖ → W.toFun 1 q = shearBy v q) ∧
      ∀ q : E3, q 2 = 0 → W.toFun 1 q = q := by
  let χ : ContDiffBump (0 : E3) := ⟨1, 5 / 3, by norm_num, by norm_num⟩
  obtain ⟨C, hC⟩ := (χ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((χ.contDiff (n := (1 : ℕ∞))).continuous_fderiv (by simp))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨1 / (10 * (2 * C + 2)), by positivity, fun v hv r hr => ?_⟩
  have hv0 := norm_nonneg v
  have hv10 : ‖v‖ ≤ 1 / 20 := hv.le.trans
    (one_div_le_one_div_of_le (by norm_num) (by linarith))
  set a : E3 := modelPoint v.1 v.2 0
  have ha : ‖a‖ ≤ 2 * ‖v‖ := by
    have h1 := norm_fst_le v
    have h2 := norm_snd_le v
    rw [Real.norm_eq_abs] at h1 h2
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [FrameParity.sq_norm_eq]
    simp [a]
    nlinarith [abs_le.1 h1, abs_le.1 h2]
  have hshear : ∀ q : E3, shearBy v q = q + q 2 • a := fun q => by
    ext i
    fin_cases i <;> simp [shearBy, a] <;> ring
  set s : ℝ := 3 * r with hs_def
  have hs : 0 < s := by positivity
  set X : E3 → E3 := fun p => χ (s⁻¹ • p) • (-(p 2) • a) with hX
  have hzero : ∀ p : E3, 5 / 3 * s ≤ ‖p‖ → χ (s⁻¹ • p) = 0 := fun p hp => χ.zero_of_le_dist (by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs),
      le_inv_mul_iff₀ hs]
    show s * (5 / 3) ≤ _
    linarith)
  have hp2 : ∀ p : E3, |p 2| ≤ ‖p‖ := fun p => PiLp.norm_apply_le p 2
  have hXs : ContDiff ℝ ∞ X := by
    have h2 : ContDiff ℝ ∞ fun p : E3 => -(p 2) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).neg
    exact (χ.contDiff.comp (contDiff_const_smul _)).smul (h2.smul contDiff_const)
  have hsmall : ∀ p, ‖fderiv ℝ X p‖₊ ≤ 1 / 2 := fun p => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    rcases le_or_gt ‖p‖ (2 * s) with hp | hp
    · have h₁ := ((χ.contDiff (n := 1)).differentiable one_ne_zero (s⁻¹ • p)).hasFDerivAt.comp p
        ((hasFDerivAt_id p).const_smul s⁻¹)
      have h₂ :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := p)).fun_neg.smul_const a
      rw [show fderiv ℝ X p = _ from (h₁.fun_smul h₂).fderiv]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, Function.comp_apply]
      have hchi : |χ (s⁻¹ • p)| ≤ 1 := abs_le.2 ⟨by linarith [χ.nonneg' (s⁻¹ • p)], χ.le_one⟩
      have hd : ‖(fderiv ℝ (χ : E3 → ℝ) (s⁻¹ • p)).comp
          (s⁻¹ • ContinuousLinearMap.id ℝ E3)‖ ≤ C * s⁻¹ := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hC _) ?_ (norm_nonneg _) hC0)
        refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hs.le) fun w => ?_
        simp [norm_smul, abs_of_pos hs]
      calc _ ≤ 1 * (2 * ‖v‖) + C * s⁻¹ * (2 * s * (2 * ‖v‖)) := by
            refine add_le_add (mul_le_mul hchi ?_ (norm_nonneg _) zero_le_one)
              ((ContinuousLinearMap.norm_smulRight_apply _ _).trans_le
                (mul_le_mul hd ?_ (norm_nonneg _) (by positivity)))
            · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
              simp only [ContinuousLinearMap.smulRight_apply, neg_apply,
                norm_smul, norm_neg]
              rw [mul_comm]
              exact mul_le_mul ha (PiLp.norm_apply_le w 2) (norm_nonneg _) (by positivity)
            · rw [norm_smul, norm_neg, Real.norm_eq_abs]
              exact mul_le_mul ((hp2 p).trans hp) ha (norm_nonneg _) (by positivity)
        _ ≤ 1 / 2 := by
          rw [lt_div_iff₀ (by positivity)] at hv
          field_simp
          nlinarith
    · rw [show fderiv ℝ X p = 0 from ?_, norm_zero]
      · norm_num
      rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => (0 : E3))]
      · simp
      filter_upwards [(isOpen_lt (continuous_const (y := 2 * s)) continuous_norm).mem_nhds hp]
        with y hy
      have hy' : 2 * s < ‖y‖ := hy
      simp [X, hzero y (by linarith)]
  obtain ⟨U, hU⟩ := exists_ambientIsotopy_of_small hXs hsmall
  have hW : ∀ q, ((shearIsotopy v).trans U).toFun 1 q = shearBy v q + X (shearBy v q) := fun q => by
    show U.toFun 1 (shearBy ((1 : ℝ) • v) q) = _
    rw [one_smul, hU]
  have hnorm : ∀ q : E3, ‖q 2 • a‖ ≤ ‖q‖ / 10 := fun q => by
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [hp2 q, abs_nonneg (q 2), norm_nonneg a, norm_nonneg q]
  refine ⟨(shearIsotopy v).trans U, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩ <;>
    rw [hW, hshear]
  · have : χ (s⁻¹ • (q + q 2 • a)) = 1 := χ.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs),
        inv_mul_le_iff₀ hs]
      show _ ≤ s * 1
      linarith [norm_add_le q (q 2 • a), hnorm q])
    have h2 : (q + q 2 • a) 2 = q 2 := by simp [a]
    simp only [X, this, one_smul, h2, neg_smul]
    abel
  · have hge : 5 / 3 * s ≤ ‖q + q 2 • a‖ := by
      have := norm_sub_norm_le q (-(q 2 • a))
      rw [norm_neg, sub_neg_eq_add] at this
      linarith [hnorm q]
    show _ + χ (s⁻¹ • (q + q 2 • a)) • _ = _
    rw [hzero _ hge, zero_smul, add_zero]
  · simp [X, hq]

/-- The slopes of the directions of the points of a curve off the horizontal plane form a null
set. -/
lemma volume_pointSlopes {p : ℝ → E3} (hp : ContDiff ℝ ∞ p) :
    volume ((fun t => slope (p t)) '' {t | p t 2 ≠ 0}) = 0 := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  refine measure_mono_null (t := (fun x : ℝ × ℝ => slope (p x.1)) '' {x | x.2 = 0 ∧ p x.1 2 ≠ 0})
    ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨(t, 0), ⟨rfl, ht⟩, rfl⟩
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (fun x hx => ?_)
    (measure_mono_null (t := univ ×ˢ ({0} : Set ℝ)) (fun x hx => ⟨trivial, hx.1⟩) volume_axis)
  obtain ⟨g, hg, -⟩ := hasFDerivAt_slope hx.2
  exact (hg.differentiableAt.comp x ((hp.differentiable (by simp) x.1).comp x
    differentiableAt_fst)).differentiableWithinAt

/-- Links in normal position: they differ by models in a scaled chart, their shadows are in
general position, and over a square around the chart they are the models. -/
structure IsNormalPosition (ε : ℝ) (K : Set (TangentBundle (𝓡 3) E3)) (S : Set E3)
    (L : FramedLink (𝓡 3) E3) : Prop where
  agreesWith : AgreesWith (ε • · : E3 → E3) K S L
  isGeneric : (toSpatial L).toLink.IsGeneric
  mem_image_iff : ∀ x : E3, |x 0| < 3 * ε → |x 1| < 3 * ε → (x ∈ L.image ↔ ε⁻¹ • x ∈ S)

/-- A curve in the crossing runs near each of its points in one of the two strands, and its shadow
is immersed along that strand. -/
lemma crossingModel_deriv {c : ℝ → E3} {t : ℝ} (hc : DifferentiableAt ℝ c t)
    (hd : deriv c t ≠ 0) (h : ∀ᶠ s in 𝓝 t, c s ∈ crossingModel) :
    (c t 1 = 0 ∧ c t 2 = bend (c t 0 ^ 2) ∧ deriv c t 0 ≠ 0 ∧ deriv c t 1 = 0) ∨
      (c t 0 = 0 ∧ c t 2 = 0 ∧ deriv c t 0 = 0 ∧ deriv c t 1 ≠ 0) := by
  set U : Set E3 := {p | p 1 = 0 ∧ p 2 = bend (p 0 ^ 2)}
  set D : Set E3 := {p | p 0 = 0 ∧ p 2 = 0}
  have hdisj : ∀ p ∈ U, p ∉ D := fun p hU hD => by
    have := hU.2
    rw [hD.1, hD.2] at this
    exact absurd this (ne_of_lt (bend_pos (by norm_num)))
  have hco : ∀ (i : Fin 3) {k : ℝ}, HasDerivAt (fun s => c s i) k t → deriv c t i = k :=
    fun i k hk => ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
      hc.hasDerivAt).unique hk
  have hzero : ∀ (i : Fin 3), (∀ᶠ s in 𝓝 t, c s i = 0) → deriv c t i = 0 := fun i hi =>
    hco i ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hi)
  have hne : ∀ {i j : Fin 3}, (∀ k, k = i ∨ k = j ∨ deriv c t k = 0) → deriv c t i = 0 →
      deriv c t j ≠ 0 := fun {i j} hk hi hj => hd (PiLp.ext fun k => by
    rcases hk k with rfl | rfl | h' <;> simp [*])
  rcases h.self_of_nhds with hU | hD
  · have hev : ∀ᶠ s in 𝓝 t, c s ∈ U := by
      have hcl : IsClosed D := (isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const)
      filter_upwards [h, hc.continuousAt.eventually_mem (hcl.isOpen_compl.mem_nhds (hdisj _ hU))]
        with s hs hs' using hs.resolve_right hs'
    have h1 := hzero 1 (hev.mono fun s hs => hs.1)
    refine .inl ⟨hU.1, hU.2, fun h0 => ?_, h1⟩
    have h2 : deriv c t 2 = 0 := by
      have hb : HasDerivAt (fun s => bend (c s 0 ^ 2)) 0 t := by
        have hx : HasDerivAt (fun s => c s 0) 0 t :=
          h0 ▸ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
            hc.hasDerivAt
        simpa [Function.comp_def] using
          ((contDiff_bend.differentiable (by simp) _).hasDerivAt.comp t (hx.fun_pow 2))
      exact hco 2 (hb.congr_of_eventuallyEq (hev.mono fun s hs => hs.2))
    exact hd (PiLp.ext fun k => by fin_cases k <;> simp [h0, h1, h2])
  · have hev : ∀ᶠ s in 𝓝 t, c s ∈ D := by
      have hcl : IsClosed U := (isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) (continuous_bend.comp (by fun_prop)))
      filter_upwards [h, hc.continuousAt.eventually_mem
        (hcl.isOpen_compl.mem_nhds fun hU => hdisj _ hU hD)] with s hs hs'
        using hs.resolve_left hs'
    have h0 := hzero 0 (hev.mono fun s hs => hs.1)
    have h2 := hzero 2 (hev.mono fun s hs => hs.2)
    exact .inr ⟨hD.1, hD.2, h0, fun h1 =>
      hd (PiLp.ext fun k => by fin_cases k <;> simp [h0, h1, h2])⟩

/-- A link moved by an untilting isotopy is in general position, if the sheared link is and the
model is flat or the crossing. -/
lemma isGeneric_moved {L : FramedLink (𝓡 3) E3} {v : ℝ × ℝ}
    (hv : (shearLink (toSpatial L).toLink v).IsGeneric) {ε : ℝ} (hε : 0 < ε)
    (W : AmbientIsotopy) {S : Set E3} (hS : S = crossingModel ∨ ∀ q ∈ S, q 2 = 0)
    (hnear : ∀ q ∈ L.image, ‖q‖ < 6 * ε → W.toFun 1 q = q ∧ ε⁻¹ • q ∈ S)
    (hfar : ∀ q ∈ L.image, 5 * ε < ‖q‖ → W.toFun 1 q = shearBy v q ∧
      (2 * ε ≤ |(tilt v q).1| ∨ 2 * ε ≤ |(tilt v q).2|)) :
    (toSpatial (moved W L)).toLink.IsGeneric := by
  have hmem : ∀ i t, L.curve i t ∈ L.image := fun i t =>
    ⟨L.band i t, mem_iUnion.2 ⟨i, t, rfl⟩, rfl⟩
  have hcd : ∀ i, Continuous (L.curve i) := fun i => (contDiff_curve L i).continuous
  -- over the square the moved link is the crossing
  let sh : Fin L.numComponents → ℝ → ℝ × ℝ := fun i t =>
    (W.toFun 1 (L.curve i t) 0, W.toFun 1 (L.curve i t) 1)
  let P : Fin L.numComponents → ℝ → Prop := fun i t =>
    S = crossingModel ∧ |(sh i t).1| < 2 * ε ∧ |(sh i t).2| < 2 * ε
  have htilt : ∀ q : E3, (shearBy v q 0, shearBy v q 1) = tilt v q := fun q => rfl
  have hT : ∀ i t, ¬P i t → sh i =ᶠ[𝓝 t] fun s => tilt v (L.curve i s) := by
    intro i t hP
    rcases lt_or_ge ‖L.curve i t‖ (6 * ε) with hn | hn
    · have hev := (hcd i).norm.continuousAt.eventually_lt_const hn
      have hflat : ∀ᶠ s in 𝓝 t, L.curve i s 2 = 0 := by
        rcases hS with hS | hS
        · obtain ⟨hWq, hq⟩ := hnear _ (hmem i t) hn
          simp only [P, sh, hS, true_and, hWq, not_and_or, not_lt] at hP
          have hopen : ∀ᶠ s in 𝓝 t, ε < |L.curve i s 0| ∨ ε < |L.curve i s 1| := by
            rcases hP with h | h
            · exact ((by fun_prop : Continuous fun s => |L.curve i s 0|).continuousAt
                |>.eventually_const_lt (show ε < _ by linarith)).mono fun s hs => .inl hs
            · exact ((by fun_prop : Continuous fun s => |L.curve i s 1|).continuousAt
                |>.eventually_const_lt (show ε < _ by linarith)).mono fun s hs => .inr hs
          filter_upwards [hev, hopen] with s hs hs'
          have hq := (hnear _ (hmem i s) hs).2
          rw [hS] at hq
          rcases hq with ⟨h1, h2⟩ | ⟨-, h2⟩
          · simp only [PiLp.smul_apply, smul_eq_mul, mul_eq_zero, inv_eq_zero, hε.ne',
              false_or] at h1 h2
            rcases hs' with hs' | hs'
            · rw [bend_eq_zero, mul_eq_zero] at h2
              · exact h2.resolve_left (inv_ne_zero hε.ne')
              · rw [← sq_abs, abs_mul, abs_of_pos (inv_pos.2 hε)]
                have : 1 < ε⁻¹ * |L.curve i s 0| := by
                  rw [lt_inv_mul_iff₀ hε]; linarith
                nlinarith
            · rw [h1, abs_zero] at hs'; linarith
          · simpa [hε.ne'] using h2
        · filter_upwards [hev] with s hs
          simpa [hε.ne'] using hS _ (hnear _ (hmem i s) hs).2
      filter_upwards [hev, hflat] with s hs hs2
      show (W.toFun 1 (L.curve i s) 0, W.toFun 1 (L.curve i s) 1) = _
      rw [(hnear _ (hmem i s) hs).1]
      simp [tilt, hs2]
    · filter_upwards [(hcd i).norm.continuousAt.eventually_const_lt
        (show 5 * ε < ‖L.curve i t‖ by linarith)] with s hs
      show (W.toFun 1 (L.curve i s) 0, W.toFun 1 (L.curve i s) 1) = _
      rw [(hfar _ (hmem i s) hs).1, htilt]
  have hP : ∀ i t, P i t → ∀ᶠ s in 𝓝 t,
      W.toFun 1 (L.curve i s) = L.curve i s ∧ ε⁻¹ • L.curve i s ∈ crossingModel := by
    rintro i t ⟨hS', h0, h1⟩
    have hn : ‖L.curve i t‖ < 6 * ε := by
      by_contra hge
      obtain ⟨e, ho⟩ := hfar _ (hmem i t) (by linarith)
      simp only [sh, e] at h0 h1
      simp only [← htilt] at ho
      rcases ho with ho | ho <;> linarith
    filter_upwards [(hcd i).norm.continuousAt.eventually_lt_const hn] with s hs
    exact hS' ▸ hnear _ (hmem i s) hs
  have hstrand : ∀ i t, P i t →
      ((ε⁻¹ • L.curve i t) 1 = 0 ∧ (ε⁻¹ • L.curve i t) 2 = bend ((ε⁻¹ • L.curve i t) 0 ^ 2) ∧
        (deriv (sh i) t).1 ≠ 0 ∧ (deriv (sh i) t).2 = 0) ∨
      ((ε⁻¹ • L.curve i t) 0 = 0 ∧ (ε⁻¹ • L.curve i t) 2 = 0 ∧
        (deriv (sh i) t).1 = 0 ∧ (deriv (sh i) t).2 ≠ 0) := by
    intro i t h
    have hd : HasDerivAt (L.curve i) (deriv (L.curve i) t) t :=
      ((contDiff_curve L i).differentiable (by simp) t).hasDerivAt
    have hsd : deriv (sh i) t = (deriv (L.curve i) t 0, deriv (L.curve i) t 1) := by
      refine HasDerivAt.deriv (HasDerivAt.congr_of_eventuallyEq
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd).prodMk
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd))
        ((hP i t h).mono fun s hs => by simp only [sh, hs.1]; rfl))
    have hsc := hd.fun_const_smul ε⁻¹
    have key := crossingModel_deriv (c := fun s => ε⁻¹ • L.curve i s) hsc.differentiableAt
      (by rw [hsc.deriv]
          exact smul_ne_zero (inv_ne_zero hε.ne') ((toSpatial L).deriv_ne_zero i t))
      ((hP i t h).mono fun s hs => hs.2)
    rw [hsc.deriv] at key
    rw [hsd]
    rcases key with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · exact .inl ⟨a, b, by simpa [hε.ne'] using c, by simpa [hε.ne'] using d⟩
    · exact .inr ⟨a, b, by simpa [hε.ne'] using c, by simpa [hε.ne'] using d⟩
  -- points of the crossing over one point and on one strand are one point
  have hsame : ∀ p q : Fin L.numComponents × ℝ, p.2 ∈ Ico (0 : ℝ) 1 → q.2 ∈ Ico (0 : ℝ) 1 →
      sh p.1 p.2 = sh q.1 q.2 → P p.1 p.2 → P q.1 q.2 →
      (ε⁻¹ • L.curve p.1 p.2) 2 = (ε⁻¹ • L.curve q.1 q.2) 2 → p = q := by
    intro p q hp hq h hPp hPq h2
    simp only [sh, (hP _ _ hPp).self_of_nhds.1, (hP _ _ hPq).self_of_nhds.1, Prod.ext_iff] at h
    have e : L.curve p.1 p.2 = L.curve q.1 q.2 := by
      ext j
      fin_cases j
      exacts [h.1, h.2, by simpa [hε.ne'] using h2]
    exact (toSpatial L).toLink.eq_of_sameParam_of_mem hp hq ((toSpatial L).eq_imp _ _ _ _ e)
  have hPiff : ∀ p q : Fin L.numComponents × ℝ, sh p.1 p.2 = sh q.1 q.2 →
      P p.1 p.2 → P q.1 q.2 := fun p q h hp => ⟨hp.1, h ▸ hp.2.1, h ▸ hp.2.2⟩
  refine ⟨fun (i : Fin L.numComponents) t => show deriv (sh i) t ≠ 0 from ?_,
    fun (p q r : Fin L.numComponents × ℝ) hp hq hr h₁ h₂ => ?_,
    fun (p q : Fin L.numComponents × ℝ) hp hq hne h =>
      show Link.planeCross (deriv (sh p.1) p.2) (deriv (sh q.1) q.2) ≠ 0 from ?_⟩
  · by_cases h : P i t
    · intro h0
      rcases hstrand i t h with ⟨-, -, a, -⟩ | ⟨-, -, -, a⟩ <;> exact a (by rw [h0]; rfl)
    · rw [(hT i t h).deriv_eq]
      exact fun h0 => hv.immersed i t
        ((congrArg (deriv · t) (funext (shadow_shearLink (toSpatial L).toLink v i))).trans h0)
  · replace h₁ : sh p.1 p.2 = sh q.1 q.2 := h₁
    replace h₂ : sh p.1 p.2 = sh r.1 r.2 := h₂
    by_cases h : P p.1 p.2
    · have hPq := hPiff p q h₁ h
      have hPr := hPiff p r h₂ h
      have hxy : ∀ p q : Fin L.numComponents × ℝ, sh p.1 p.2 = sh q.1 q.2 →
          P p.1 p.2 → P q.1 q.2 → (ε⁻¹ • L.curve p.1 p.2) 0 = (ε⁻¹ • L.curve q.1 q.2) 0 := by
        intro p q h hp hq
        simp only [sh, (hP _ _ hp).self_of_nhds.1, (hP _ _ hq).self_of_nhds.1, Prod.ext_iff] at h
        simp [h.1]
      have h₃ := h₁.symm.trans h₂
      rcases hstrand _ _ h with ⟨-, a, -⟩ | ⟨-, a, -⟩ <;>
        rcases hstrand _ _ hPq with ⟨-, b, -⟩ | ⟨-, b, -⟩
      · exact .inl (hsame p q hp hq h₁ h hPq (by rw [a, b, hxy p q h₁ h hPq]))
      · rcases hstrand _ _ hPr with ⟨-, c, -⟩ | ⟨-, c, -⟩
        · exact .inr (.inl (hsame p r hp hr h₂ h hPr (by rw [a, c, hxy p r h₂ h hPr])))
        · exact .inr (.inr (hsame q r hq hr h₃ hPq hPr (b.trans c.symm)))
      · rcases hstrand _ _ hPr with ⟨-, c, -⟩ | ⟨-, c, -⟩
        · exact .inr (.inr (hsame q r hq hr h₃ hPq hPr (by rw [b, c, hxy q r h₃ hPq hPr])))
        · exact .inr (.inl (hsame p r hp hr h₂ h hPr (a.trans c.symm)))
      · exact .inl (hsame p q hp hq h₁ h hPq (a.trans b.symm))
    · have eq := (hT _ _ (fun h' => h (hPiff q p h₁.symm h'))).self_of_nhds
      have er := (hT _ _ (fun h' => h (hPiff r p h₂.symm h'))).self_of_nhds
      exact hv.double p q r hp hq hr
        ((shadow_shearLink (toSpatial L).toLink v _ _).trans ((hT _ _ h).self_of_nhds.symm.trans
          (h₁.trans eq)) |>.trans (shadow_shearLink (toSpatial L).toLink v _ _).symm)
        ((shadow_shearLink (toSpatial L).toLink v _ _).trans ((hT _ _ h).self_of_nhds.symm.trans
          (h₂.trans er)) |>.trans (shadow_shearLink (toSpatial L).toLink v _ _).symm)
  · replace h : sh p.1 p.2 = sh q.1 q.2 := h
    by_cases hPp : P p.1 p.2
    · have hPq := hPiff p q h hPp
      rcases hstrand _ _ hPp with ⟨a, a', a₁, a₂⟩ | ⟨a, a', a₁, a₂⟩ <;>
        rcases hstrand _ _ hPq with ⟨b, b', b₁, b₂⟩ | ⟨b, b', b₁, b₂⟩
      · refine absurd (hsame p q hp hq h hPp hPq ?_) hne
        have hx := congrArg Prod.fst h
        simp only [sh, (hP _ _ hPp).self_of_nhds.1, (hP _ _ hPq).self_of_nhds.1] at hx
        rw [a', b']
        simp [hx]
      · simp [Link.planeCross, a₂, b₁, a₁, b₂]
      · simp [Link.planeCross, a₁, b₂, a₂, b₁]
      · exact absurd (hsame p q hp hq h hPp hPq (by rw [a', b'])) hne
    · have hPq := fun h' => hPp (hPiff q p h.symm h')
      rw [(hT _ _ hPp).deriv_eq, (hT _ _ hPq).deriv_eq]
      refine ne_of_eq_of_ne (congrArg₂ Link.planeCross
        (congrArg (deriv · p.2) (funext (shadow_shearLink (toSpatial L).toLink v p.1)).symm)
        (congrArg (deriv · q.2) (funext (shadow_shearLink (toSpatial L).toLink v q.1)).symm)) ?_
      exact hv.transverse p q hp hq hne ((shadow_shearLink (toSpatial L).toLink v _ _).trans
        ((hT _ _ hPp).self_of_nhds.symm.trans (h.trans (hT _ _ hPq).self_of_nhds)) |>.trans
          (shadow_shearLink (toSpatial L).toLink v _ _).symm)

/-- Links that differ by models in a chart, each flat or the crossing, are carried to links in
normal position at one scale by ambient isotopies that agree on the common part outside the chart
and keep it off the column over the square about the models. -/
theorem exists_normalPosition (hφ : IsPositiveEmbedding (standardOrientation 3) φ)
    (hS : ∀ i, HasTail (S i) T) (hflat : ∀ i, S i = crossingModel ∨ ∀ q ∈ S i, q 2 = 0)
    (hL : ∀ i, AgreesWith φ K (S i) (L i)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ (Θ : AmbientIsotopy) (K' : Set (TangentBundle (𝓡 3) E3))
      (Ψ : ι → AmbientIsotopy), push Θ '' K ⊆ K' ∧
      ∀ i, (∀ p ∈ K, push (Ψ i) p = push Θ p) ∧
        (∀ p ∈ K, ¬(|(push Θ p).proj 0| < 3 * ε ∧ |(push Θ p).proj 1| < 3 * ε)) ∧
        IsNormalPosition ε K' (S i) (moved (Ψ i) (L i)) := by
  obtain ⟨ε₁, hε₁, ψ₁, K₁, Ψ₁, hψ₁, hΨ₁⟩ := exists_linearChart hφ hS hL
  set L₁ := fun i => moved (Ψ₁ i) (L i)
  have hL₁ : ∀ i, (∀ p ∈ K, push (Ψ₁ i) p = push ψ₁ p) ∧
      AgreesWith (ε₁ • · : E3 → E3) K₁ (S i) (L₁ i) := hΨ₁
  have hc : ContDiff ℝ ∞ (ε₁ • · : E3 → E3) := contDiff_const_smul ε₁
  have hopen : Topology.IsOpenEmbedding (ε₁ • · : E3 → E3) :=
    (Homeomorph.smulOfNeZero ε₁ hε₁.ne').isOpenEmbedding
  have hbij : ∀ q : E3, Bijective (fderiv ℝ (ε₁ • · : E3 → E3) q) := fun q => by
    have h : HasFDerivAt (fun x : E3 => ε₁ • x) (ε₁ • ContinuousLinearMap.id ℝ E3) q :=
      (hasFDerivAt_id (𝕜 := ℝ) q).fun_const_smul ε₁
    rw [h.fderiv]
    exact (Homeomorph.smulOfNeZero ε₁ hε₁.ne' (α := E3)).bijective
  set e : ℕ → ℝ := fun n => 1 / (n + 2)
  have he : ∀ n, 0 < e n ∧ e n ≤ 1 / 2 := fun n =>
    ⟨by positivity, one_div_le_one_div_of_le two_pos (by simp)⟩
  choose H₂ _ hH₂K hA₂ using fun (n : ℕ) i =>
    exists_shrunk hc hopen hbij (he n).1 (he n).2 K₁ T (hS i) (hL₁ i).2
  set L₂ := fun n i => moved (H₂ n i) (L₁ i)
  -- the shears that are good for all these links
  obtain ⟨c₀, hc₀, huntilt⟩ := exists_untilt
  let bad : Set (ℝ × ℝ) :=
    (⋃ n, ⋃ i, {v | ¬(shearLink (toSpatial (L₂ n i)).toLink v).IsGeneric}) ∪
      ⋃ i, ⋃ j, (fun t => slope ((L₁ i).curve j t)) '' {t | (L₁ i).curve j t 2 ≠ 0}
  have hbad : volume bad = 0 := by
    refine measure_union_null (measure_iUnion_null fun n => ?_) ?_
    · exact (measure_iUnion_null fun i => volume_not_isGeneric_shearLink _)
    · exact measure_iUnion_null fun i => measure_iUnion_null fun j =>
        volume_pointSlopes (contDiff_curve _ _)
  obtain ⟨v, hvc, hv⟩ : ∃ v : ℝ × ℝ, ‖v‖ < c₀ ∧ v ∉ bad := by
    by_contra h
    push Not at h
    refine (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hc₀⟩).ne'
      (measure_mono_null (fun v hv => h v (by simpa using hv)) hbad)
  simp only [bad, mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_not] at hv
  -- the part outside the chart keeps a distance from the vertical of the shear
  obtain ⟨d, hd, hfar⟩ : ∃ d > 0, ∀ i, ∀ q ∈ TotalSpace.proj '' K₁,
      q ∈ (L₁ i).image → d ≤ ‖tilt v q‖ := by
    cases nonempty_fintype ι
    have key : ∀ i, ∃ d > 0, ∀ q ∈ (L₁ i).image \ (ε₁ • ·) '' modelBox, d ≤ ‖tilt v q‖ := by
      intro i
      set C : Set E3 := (L₁ i).image \ (ε₁ • ·) '' modelBox
      have hC : IsCompact C := by
        refine IsCompact.diff ?_ (hopen.isOpenMap _ isOpen_modelBox)
        rw [FramedLink.image_eq_iUnion]
        exact isCompact_iUnion fun j => Function.Periodic.compact_of_continuous
          (c := 1) ((L₁ i).periodic_curve j) one_ne_zero (contDiff_curve _ j).continuous
      rcases C.eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, by simp [h]⟩
      obtain ⟨q₀, hq₀, hmin⟩ := hC.exists_isMinOn h
        (by unfold tilt; fun_prop : Continuous fun q => ‖tilt v q‖).continuousOn
      refine ⟨_, norm_pos_iff.2 fun h0 => ?_, fun q hq => hmin hq⟩
      obtain ⟨j, t, ht⟩ : ∃ j t, (L₁ i).curve j t = q₀ := FramedLink.mem_image.1 hq₀.1
      by_cases hne : q₀ = 0
      · exact hq₀.2 ⟨0, fun k => by simp, by simp [hne]⟩
      have h2 := ne_zero_of_tilt_eq_zero hne h0
      exact hv.2 i j ⟨t, by show (L₁ i).curve j t 2 ≠ 0; rwa [ht],
        by simp [ht, ← eq_slope_of_tilt_eq_zero h2 h0]⟩
    choose d hd hdi using key
    by_cases hι : Nonempty ι
    · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
      exact ⟨d i₀, hd i₀, fun i q hq hqL => (hi₀ i (Finset.mem_univ i)).trans (hdi i q
        ⟨hqL, fun h => Set.disjoint_left.1 (hL₁ i).2.1 hq h⟩)⟩
    · exact ⟨1, one_pos, fun i => absurd ⟨i⟩ hι⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max (6 : ℝ) (4 * ε₁ / d))
  set ε : ℝ := ε₁ * e n with hεdef
  have hε : 0 < ε := mul_pos hε₁ (he n).1
  have hε6 : 6 * ε < ε₁ := by
    have : 6 * e n < 1 := by
      simp only [e]; rw [mul_one_div, div_lt_one (by positivity)]
      linarith [le_max_left (6 : ℝ) (4 * ε₁ / d)]
    nlinarith
  have hεd : 4 * ε < d := by
    have h := (le_max_right (6 : ℝ) (4 * ε₁ / d)).trans_lt hn
    rw [div_lt_iff₀ hd] at h
    simp only [hεdef, e]
    rw [← mul_assoc, mul_one_div, div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨W, hWin, hWout, hWflat⟩ := huntilt v hvc ε hε
  refine ⟨ε, hε, ψ₁.trans W,
    push W '' (K₁ ∪ tangentMap (𝓡 3) (𝓡 3) (ε₁ • · : E3 → E3) '' shrunkRays (e n) T),
    fun i => ((Ψ₁ i).trans (H₂ n i)).trans W, ?_, fun i => ⟨fun p hp => ?_, fun p hp => ?_, ?_⟩⟩
  · rw [push_trans, image_comp]
    exact image_mono (hψ₁.trans subset_union_left)
  · have h₁ : push ψ₁ p ∈ K₁ := hψ₁ (mem_image_of_mem _ hp)
    simp only [push_trans, comp_apply, (hL₁ i).1 p hp, hH₂K n i _ h₁]
  · have h₁ : push ψ₁ p ∈ K₁ := hψ₁ (mem_image_of_mem _ hp)
    set q := (push ψ₁ p).proj
    have hq : q ∈ TotalSpace.proj '' K₁ := mem_image_of_mem _ h₁
    have hqL : q ∈ (L₁ i).image := image_eq_of_agreesWith (hL₁ i).2 ▸ .inl hq
    have hnorm : ε₁ ≤ ‖q‖ := by
      have h := Set.disjoint_left.1 (hL₁ i).2.1 hq
      rw [mem_smul_modelBox hε₁] at h
      push Not at h
      obtain ⟨k, hk⟩ := h
      exact hk.trans (PiLp.norm_apply_le q k)
    have hd' := hεd.le.trans (hfar i q hq hqL)
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, le_max_iff] at hd'
    rw [push_trans]
    show ¬(|W.toFun 1 q 0| < 3 * ε ∧ |W.toFun 1 q 1| < 3 * ε)
    rw [hWout q (hε6.le.trans hnorm)]
    rintro ⟨h0, h1⟩
    change |(tilt v q).1| < _ at h0
    change |(tilt v q).2| < _ at h1
    rcases hd' with h | h <;> linarith
  rw [moved_trans, moved_trans]
  have hcomp : (fun x : E3 => ε₁ • x) ∘ (e n • ·) = (ε • ·) :=
    funext fun x => smul_smul ε₁ (e n) x
  have hA : AgreesWith (ε • · : E3 → E3)
      (K₁ ∪ tangentMap (𝓡 3) (𝓡 3) (ε₁ • · : E3 → E3) '' shrunkRays (e n) T) (S i) (L₂ n i) :=
    hcomp ▸ hA₂ n i
  set Λ := L₂ n i with hΛ
  -- where the points of the link are
  have hsplit : ∀ q ∈ Λ.image, (ε⁻¹ • q ∈ S i ∧ ε⁻¹ • q ∈ modelBox) ∨
      (q ∈ TotalSpace.proj '' K₁ ∧ q ∈ (L₁ i).image ∧ ε₁ ≤ ‖q‖) ∨
      (ε⁻¹ • q ∈ S i ∧ ε⁻¹ • q ∈ T ∧ q 2 = 0 ∧ ∃ k, ε ≤ |q k|) := by
    intro q hq
    rw [image_eq_of_agreesWith hA, image_union] at hq
    rcases hq with (hq | hq) | ⟨y, ⟨hy, hyb⟩, rfl⟩
    · refine .inr (.inl ⟨hq, image_eq_of_agreesWith (hL₁ i).2 ▸ .inl hq, ?_⟩)
      have := Set.disjoint_left.1 (hL₁ i).2.1 hq
      rw [mem_smul_modelBox hε₁] at this
      push Not at this
      obtain ⟨k, hk⟩ := this
      exact hk.trans (PiLp.norm_apply_le q k)
    · obtain ⟨_, ⟨_, ⟨y, ⟨⟨hT, -⟩, hout⟩, rfl⟩, rfl⟩, rfl⟩ := hq
      have hy2 := (hS i).horizontal y hT
      have hp : (ε₁ • shrink (e n) 1 y : E3) = (ε₁ * flatFactor (e n) 1 (‖y‖ ^ 2)) • y := by
        ext k
        fin_cases k <;> simp [shrink, hy2, mul_assoc]
      have hk : ∃ k, ε ≤ |(ε₁ • shrink (e n) 1 y : E3) k| := by
        rw [mem_smul_modelBox (he n).1] at hout
        push Not at hout
        obtain ⟨k, hk⟩ := hout
        refine ⟨k, ?_⟩
        rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hε₁]
        exact mul_le_mul_of_nonneg_left hk hε₁.le
      refine .inr (.inr ?_)
      show ε⁻¹ • (ε₁ • shrink (e n) 1 y : E3) ∈ S i ∧ _ ∧ (ε₁ • shrink (e n) 1 y : E3) 2 = 0 ∧ _
      have hTy : ε⁻¹ • (ε₁ • shrink (e n) 1 y : E3) ∈ T := by
        rw [hp, smul_smul]; exact (hS i).smul_mem y hT _
      refine ⟨((hS i).iff _ ?_).2 hTy, hTy, by rw [hp]; simp [hy2], hk⟩
      obtain ⟨k, hk⟩ := hk
      refine le_trans (by norm_num : (2 / 5 : ℝ) ≤ 1) ?_
      refine one_le_pow₀ (le_trans ?_ (PiLp.norm_apply_le _ k))
      rw [PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hε),
        le_inv_mul_iff₀ hε, mul_one]
      exact hk
    · exact .inl (by simp [inv_smul_smul₀ hε.ne', hy, hyb])
  have hnorm : ∀ q : E3, ε⁻¹ • q ∈ modelBox → ‖q‖ ≤ 2 * ε := fun q hq => by
    have hb : ∀ j, q j ^ 2 ≤ ε ^ 2 := fun j => by
      have := hq j
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hε),
        inv_mul_lt_iff₀ hε, mul_one] at this
      exact (sq_abs (q j)) ▸ pow_le_pow_left₀ (abs_nonneg _) this.le 2
    have := FrameParity.sq_norm_eq q
    nlinarith [hb 0, hb 1, hb 2, norm_nonneg q]
  have hcases : ∀ q ∈ Λ.image,
      (W.toFun 1 q = q ∧ ε⁻¹ • q ∈ S i ∧ (q 2 = 0 ∨ ‖q‖ ≤ 2 * ε)) ∨
        (6 * ε ≤ ‖q‖ ∧ W.toFun 1 q = shearBy v q ∧
          (3 * ε ≤ |(tilt v q).1| ∨ 3 * ε ≤ |(tilt v q).2|)) := by
    intro q hq
    rcases hsplit q hq with ⟨h, hb⟩ | ⟨hK, hi, hn'⟩ | ⟨h, -, h2, -⟩
    · exact .inl ⟨hWin q (hnorm q hb), h, .inr (hnorm q hb)⟩
    · have h6 : 6 * ε ≤ ‖q‖ := hε6.le.trans hn'
      have := hεd.le.trans (hfar i q hK hi)
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, le_max_iff] at this
      exact .inr ⟨h6, hWout q h6, this.imp (le_trans (by linarith)) (le_trans (by linarith))⟩
    · exact .inl ⟨hWflat q h2, h, .inl h2⟩
  refine ⟨?_, ?_, fun x hx0 hx1 => ?_⟩
  · refine agreesWith_congr (fun q hq => ?_) (agreesWith_moved W (contDiff_const_smul ε) hA)
    exact hWin _ (hnorm _ (by rwa [inv_smul_smul₀ hε.ne']))
  · refine isGeneric_moved (hv.1 n i) hε W (hflat i) (fun q hq hlt => ?_) fun q hq hgt => ?_
    · rcases hcases q hq with h | ⟨h, -⟩
      exacts [⟨h.1, h.2.1⟩, absurd hlt h.not_gt]
    · rcases hcases q hq with ⟨hW, hs, h2 | hle⟩ | ⟨-, hW, h⟩
      · refine ⟨by rw [hW]; ext k; fin_cases k <;> simp [shearBy, h2], ?_⟩
        have hsq := FrameParity.sq_norm_eq q
        rw [h2] at hsq
        have : tilt v q = (q 0, q 1) := by simp [tilt, h2]
        rw [this]
        by_contra hc
        push Not at hc
        nlinarith [sq_abs (q 0), sq_abs (q 1), abs_nonneg (q 0), abs_nonneg (q 1)]
      · linarith
      · exact ⟨hW, h.imp (le_trans (by linarith)) (le_trans (by linarith))⟩
  · rw [image_moved]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rcases hcases q hq with h | ⟨-, hW, h⟩
      · rw [h.1]; exact h.2.1
      · rw [hW] at hx0 hx1
        change |(tilt v q).1| < _ at hx0
        change |(tilt v q).2| < _ at hx1
        rcases h with h | h <;> linarith
    · intro hx
      by_cases hb : ε⁻¹ • x ∈ modelBox
      · refine ⟨x, image_eq_of_agreesWith hA ▸ .inr ⟨_, ⟨hx, hb⟩, smul_inv_smul₀ hε.ne' x⟩, ?_⟩
        exact hWin x (hnorm x hb)
      have hu : 2 / 5 ≤ ‖ε⁻¹ • x‖ ^ 2 := by
        simp only [modelBox, mem_ofPred_eq, not_forall, not_lt] at hb
        obtain ⟨k, hk⟩ := hb
        exact le_trans (by norm_num : (2 / 5 : ℝ) ≤ 1)
          (one_le_pow₀ ((hk.trans_eq (Real.norm_eq_abs _).symm).trans (PiLp.norm_apply_le _ k)))
      have hT := ((hS i).iff _ hu).1 hx
      have hx2 : x 2 = 0 := by simpa [hε.ne'] using (hS i).horizontal _ hT
      have hTc : ∀ c : ℝ, c • (ε₁⁻¹ • x) ∈ T := fun c => by
        have := (hS i).smul_mem _ hT (c * ε₁⁻¹ * ε)
        rwa [smul_smul, mul_assoc _ ε ε⁻¹, mul_inv_cancel₀ hε.ne', mul_one, ← smul_smul] at this
      obtain ⟨y, hy, hyx⟩ := exists_shrink_eq (he n).1 (he n).2 hTc (by simp [hx2]) fun k => by
        rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hε₁),
          inv_mul_lt_iff₀ hε₁, mul_one]
        fin_cases k <;> simp [hx2] <;> linarith
      refine ⟨x, image_eq_of_agreesWith hA ▸ .inl ⟨_, .inr ⟨_, ⟨y, ⟨hy, fun hmem => hb ?_⟩, rfl⟩,
        rfl⟩, ?_⟩, hWflat x hx2⟩
      · obtain ⟨z, hz, hzx⟩ := hmem
        rw [hyx] at hzx
        have : ε⁻¹ • x = z := by
          rw [← smul_inv_smul₀ hε₁.ne' x, show ε₁⁻¹ • x = e n • z from hzx.symm, smul_smul ε₁,
            inv_smul_smul₀ hε.ne']
        exact this ▸ hz
      · show ε₁ • shrink (e n) 1 y = x
        rw [hyx, smul_inv_smul₀ hε₁.ne']

end Canon.Skein.SpaceBracket

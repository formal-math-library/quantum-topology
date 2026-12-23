import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Framing
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.NormalForm

/-!
# Vertical links at a smaller scale

A vertical link in normal position whose model is horizontal is carried by coloured steps to the
vertical link with the model at any smaller scale, continued by the tail up to the square around it,
when the points over that square have the colour of the unoriented components.
-/

noncomputable section

open Set Function Filter Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Skein.SpaceBracket

open FrameParity WritheForm

/-- A framed link whose vectors point upwards is carried to the vertical link with its curves by a
coloured step. -/
theorem isColouredStep_verticalVersion {L : FramedLink (𝓡 3) E3}
    (h : ∀ i t, deriv ((toSpatial L).toLink.shadow i) t ≠ 0) {c : ℝ} (hc : 0 < c)
    (hv : ∀ i t, ∃ a : ℝ, 0 < a ∧ (L.band i t).snd = a • vertical) {κ : Type*} (k₀ : κ)
    (g : Fin L.numComponents → κ) :
    L.IsColouredStep k₀ g (verticalVersion h hc.ne') g := by
  choose a ha hva using hv
  let M := (toSpatial L).toLink
  have hw : ∀ i, a i = fun t => (show E3 from (L.band i t).snd) 2 := fun i => funext fun t => by
    show a i t = (show E3 from (L.band i t).snd) 2
    have e : (show E3 from (L.band i t).snd) = a i t • vertical := hva i t
    rw [e]
    simp [vertical]
  have has : ∀ i, ContDiff ℝ ∞ (a i) := fun i => by
    rw [hw i]
    exact contDiff_euclidean.1
      ((contMDiff_snd_tangentBundle_modelSpace (𝕜 := ℝ) E3 (𝓡 3) (n := ∞)).comp
        (L.isFramedLinkBand.smooth i)).contDiff 2
  have hap : ∀ i, Periodic (a i) 1 := fun i => by
    rw [hw i]
    exact fun t => congrArg (fun x : TangentBundle (𝓡 3) E3 => (show E3 from x.snd) 2)
      (L.isFramedLinkBand.periodic i t)
  let σ := Real.smoothTransition
  let m : ℝ → Fin L.numComponents → ℝ → ℝ := fun u i t => (1 - σ u) * a i t + σ u * c
  have hm : ∀ u i t, 0 < m u i t := fun u i t => by
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    rcases h0.eq_or_lt with e | e
    · simp only [m, σ, ← e, sub_zero, one_mul, zero_mul, add_zero]
      exact ha i t
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h1) (ha i t).le) (mul_pos e hc)
  refine FramedLink.isColouredStep_of_family (Equiv.refl _)
    (Φ := fun i p => ⟨M.curve i p.2, m p.1 i p.2 • vertical⟩) ⟨fun i => ?_, fun u => ?_⟩
    (fun i t => ?_) (fun i t => ?_) fun _ => rfl
  · refine (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 3) (n := ∞)).comp
      (ContDiff.prodMk ((M.smooth i).comp contDiff_snd) ?_).contMDiff
    have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact (((contDiff_const.sub hu).mul ((has i).comp contDiff_snd)).add
      (hu.mul contDiff_const)).smul (contDiff_const (c := vertical))
  · refine ⟨fun i => ?_, fun i t => ?_, fun i j s t e => M.eq_imp i j s t e, fun i t => ?_⟩
    · exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 3) (n := ∞)).comp
        ((M.smooth i).prodMk (((contDiff_const.mul (has i)).add contDiff_const).smul
          (contDiff_const (c := vertical)) : ContDiff ℝ ∞ fun t => m u i t • vertical)).contMDiff
    · refine TotalSpace.ext (M.periodic i t) (heq_of_eq ?_)
      show m u i (t + 1) • vertical = m u i t • vertical
      simp only [m, hap i t]
    · have hvc := isFramedLinkBand_vertical (L := M) h (hm u i t).ne'
      exact hvc.independent i t
  · refine TotalSpace.ext rfl (heq_of_eq ?_)
    show m 0 i t • vertical = (L.band i t).snd
    simp [m, σ, hva]
  · refine TotalSpace.ext rfl (heq_of_eq ?_)
    show m 1 i t • vertical = c • vertical
    simp [m, σ]

variable {K : Set (TangentBundle (𝓡 3) E3)} {S : Set E3} {L : FramedLink (𝓡 3) E3} {κ : Type*}
  {χ : E3 → κ} {k₀ : κ}

/-- A horizontal model may be shrunk: a vertical link in normal position is moved by an ambient
isotopy and then carried by a coloured step to the vertical link with the model at a smaller
scale, and only points over the square are moved. -/
theorem exists_rescaled {ε : ℝ} (hε : 0 < ε) (hL : IsNormalPosition ε K S L)
    (hS : HasTail S axes) (hflat : ∀ q ∈ S, q 2 = 0) {ρ : ℝ} (hρ : 0 < ρ) (hρε : ρ ≤ ε / 2)
    (hχ : ∀ x : E3, |x 0| < 3 * ε → |x 1| < 3 * ε → χ x = k₀) :
    ∃ (H : AmbientIsotopy) (N : Link) (hN : ∀ i t, deriv (N.shadow i) t ≠ 0)
      (e : Fin L.numComponents ≃ Fin N.numComponents),
      (moved H (verticalVersion hL.isGeneric.immersed hε.ne')).IsColouredStep k₀
        (fun i => χ (L.curve i 0)) (verticalLink N hN hε.ne') (fun i => χ (N.curve i 0)) ∧
      (∀ i t, χ (N.curve (e i) t) = χ (L.curve i t) ∧
        (χ (L.curve i t) ≠ k₀ → N.curve (e i) t = L.curve i t)) ∧
      ∀ x : E3, (∃ i t, N.curve i t = x) ↔
        if |x 0| < 3 * ε ∧ |x 1| < 3 * ε then ρ⁻¹ • x ∈ S else x ∈ L.image := by
  set e := ρ / ε
  have he : 0 < e := div_pos hρ hε
  have he2 : e ≤ 1 / 2 := by rw [div_le_iff₀ hε]; linarith
  have he1 : e ≤ 1 := by linarith
  have hρe : ε * e = ρ := mul_div_cancel₀ ρ hε.ne'
  have hV := agreesWith_verticalVersion hL.isGeneric.immersed hε.ne' hL.agreesWith
  have hbij : ∀ q : E3, Bijective (fderiv ℝ (ε • · : E3 → E3) q) := fun q => by
    have h : HasFDerivAt (fun x : E3 => ε • x) (ε • ContinuousLinearMap.id ℝ E3) q :=
      (hasFDerivAt_id (𝕜 := ℝ) q).fun_const_smul ε
    rw [h.fderiv]
    exact (Homeomorph.smulOfNeZero ε hε.ne' (α := E3)).bijective
  set K₀ := (fun x => (⟨x, ε • vertical⟩ : TangentBundle (𝓡 3) E3)) '' (TotalSpace.proj '' K)
  obtain ⟨H, hoff, -, hN₀⟩ := exists_shrunk (contDiff_const_smul ε)
    (Homeomorph.smulOfNeZero ε hε.ne').isOpenEmbedding hbij he he2 K₀ axes hS hV
  set N₀ := moved H (verticalVersion hL.isGeneric.immersed hε.ne')
  have htan : ∀ (c : ℝ) (q : E3) (v : E3),
      tangentMap (𝓡 3) (𝓡 3) (c • · : E3 → E3) (⟨q, v⟩ : TangentBundle (𝓡 3) E3) =
        ⟨c • q, c • v⟩ := fun c q v => by
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv (𝓡 3) (𝓡 3) (c • · : E3 → E3) q v = _
    rw [mfderiv_eq_fderiv]
    exact congrArg (· v) ((hasFDerivAt_id (𝕜 := ℝ) q).fun_const_smul c).fderiv
  have hscale : ((ε • ·) ∘ (e • ·) : E3 → E3) = (ρ • ·) := funext fun x => by
    rw [comp_apply, smul_smul, hρe]
  rw [hscale] at hN₀
  have hv : ∀ i t, ∃ a : ℝ, 0 < a ∧ (N₀.band i t).snd = a • vertical := by
    intro i t
    have hmem : N₀.band i t ∈ N₀.support := mem_iUnion.2 ⟨i, t, rfl⟩
    rw [hN₀.2] at hmem
    rcases hmem with (⟨x, -, hx⟩ | ⟨w, ⟨q, -, rfl⟩, hw⟩) | ⟨q, -, hq⟩
    · exact ⟨ε, hε, by rw [← hx]⟩
    · refine ⟨ε * riseFactor e 1 (‖q‖ ^ 2),
        mul_pos hε (he.trans_le (le_shrinkFactor he1 ..)), ?_⟩
      rw [← hw, shrunkPoint, htan, smul_smul]
    · exact ⟨ρ, hρ, by rw [← hq]; show (tangentMap (𝓡 3) (𝓡 3) (ρ • · : E3 → E3)
        (⟨q, vertical⟩ : TangentBundle (𝓡 3) E3)).snd = ρ • vertical; rw [htan]⟩
  -- the points of the small model and the rays
  have hproj : TotalSpace.proj '' K₀ = TotalSpace.proj '' K := by
    rw [image_image]
    exact image_id' _
  have hsp := congrArg (fun X => TotalSpace.proj '' X) (shrink_localPiece he he2 hS)
  simp only [image_union, image_image] at hsp
  have himage : N₀.image =
      TotalSpace.proj '' K ∪ (fun q => ε • shrink e 1 q) '' (S ∩ modelBox) := by
    rw [image_eq_of_agreesWith hN₀, image_union, hproj, union_assoc]
    refine congrArg (TotalSpace.proj '' K ∪ ·) ?_
    rw [← image_image (fun x : E3 => ε • x) (shrink e 1),
      show shrink e 1 '' (S ∩ modelBox) =
        (e • ·) '' (S ∩ modelBox) ∪ TotalSpace.proj '' shrunkRays e axes from hsp,
      image_union, image_image, image_image, image_image, union_comm]
    simp only [smul_smul, hρe]
    rfl
  have hbox : ∀ q ∈ modelBox, shrink e 1 q ∈ modelBox := fun q hq => by
    by_contra hout
    have hC : ∀ y : E3, ‖y‖ ^ 2 ≤ 9 / 10 → y ∈ modelBox := fun y hy i => by
      refine (PiLp.norm_apply_le y i).trans_lt ?_
      nlinarith [norm_nonneg y]
    refine hout ?_
    rw [show shrink e 1 q = q from injective_shrink he he1 1
      (shrink_of_notMem 1 fun h => hout (hC _ h))]
    exact hq
  have hflatS : ∀ q ∈ S, shrink e 1 q = flatFactor e 1 (‖q‖ ^ 2) • q := fun q hq => by
    ext i
    fin_cases i <;> simp [shrink, hflat q hq]
  have hmodel : ∀ y ∈ modelBox,
      (y ∈ shrink e 1 '' (S ∩ modelBox) ↔ e⁻¹ • y ∈ S) := fun y hy => by
    constructor
    · rintro ⟨q, ⟨hq, -⟩, rfl⟩
      rw [hflatS q hq, smul_smul]
      rcases le_or_gt (‖q‖ ^ 2) (2 / 5) with hu | hu
      · rw [show flatFactor e 1 (‖q‖ ^ 2) = e from shrinkFactor_of_le (by norm_num) hu,
          inv_mul_cancel₀ he.ne', one_smul]
        exact hq
      · refine (hS.iff _ ?_).2 (hS.smul_mem q ((hS.iff q hu.le).1 hq) _)
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_mul_eq_div]
        exact hu.le.trans (le_mul_of_one_le_left (sq_nonneg _)
          (one_le_pow₀ ((one_le_div he).2 (le_shrinkFactor he1 ..))))
    · intro hy'
      have hy2 : y 2 = 0 := by simpa [he.ne'] using hflat _ hy'
      rcases le_or_gt (‖e⁻¹ • y‖ ^ 2) (2 / 5) with hu | hu
      · refine ⟨e⁻¹ • y, ⟨hy', fun i => (PiLp.norm_apply_le (e⁻¹ • y) i).trans_lt
          (by nlinarith [norm_nonneg (e⁻¹ • y)])⟩, ?_⟩
        rw [hflatS _ hy', show flatFactor e 1 (‖e⁻¹ • y‖ ^ 2) = e from
          shrinkFactor_of_le (by norm_num) hu, smul_inv_smul₀ he.ne']
      · have hyT : y ∈ axes := by
          simpa [smul_inv_smul₀ he.ne'] using hS.smul_mem _ ((hS.iff _ hu.le).1 hy') e
        obtain ⟨q, ⟨hqT, hq⟩, hqy⟩ :=
          exists_shrink_eq he he2 (T := axes) (fun c => hS.smul_mem y hyT c) hy2 hy
        refine ⟨q, ⟨(hS.iff q ?_).2 hqT, hq⟩, hqy⟩
        by_contra hq'
        have e₁ : shrink e 1 q = e • q := by
          have := shrinkFactor_of_le (ε := e) (show (2 / 5 : ℝ) < 7 / 10 by norm_num)
            (not_le.1 hq').le
          ext i
          fin_cases i <;> simp [shrink, flatFactor, this, hS.horizontal q hqT]
        rw [← hqy, e₁, inv_smul_smul₀ he.ne'] at hu
        exact hq' hu.le
  -- the cube lies over the square
  have hcube : ∀ x ∈ (ε • ·) '' modelBox, |x 0| < 3 * ε ∧ |x 1| < 3 * ε := fun x hx => by
    have h := (mem_smul_modelBox hε).1 hx
    exact ⟨(h 0).trans (by linarith), (h 1).trans (by linarith)⟩
  have hsub : ∀ x, x ∈ (fun q => ε • shrink e 1 q) '' (S ∩ modelBox) → x ∈ (ε • ·) '' modelBox := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨_, hbox q hq.2, rfl⟩
  have hout : ∀ x, x ∉ (ε • ·) '' modelBox → (x ∈ L.image ↔ x ∈ TotalSpace.proj '' K) :=
    fun x hx => by
      rw [image_eq_of_agreesWith hL.agreesWith]
      exact or_iff_left fun h => hx (image_mono inter_subset_right h)
  have key : ∀ x : E3, x ∈ N₀.image ↔
      if |x 0| < 3 * ε ∧ |x 1| < 3 * ε then ρ⁻¹ • x ∈ S else x ∈ L.image := by
    intro x
    rw [himage, mem_union]
    split_ifs with hsq
    · by_cases hx : x ∈ (ε • ·) '' modelBox
      · rw [or_iff_right fun h => Set.disjoint_left.1 hL.agreesWith.1 h hx]
        obtain ⟨y, hy, rfl⟩ := hx
        rw [← image_image (fun x : E3 => ε • x) (shrink e 1),
          (smul_right_injective E3 hε.ne').mem_set_image, hmodel y hy, smul_smul,
          show ρ⁻¹ * ε = e⁻¹ by rw [inv_div, div_eq_inv_mul]]
      · rw [or_iff_left fun h => hx (hsub x h), ← hout x hx, hL.mem_image_iff x hsq.1 hsq.2]
        have hbig : ∀ {c : ℝ}, 0 < c → c ≤ ε → 2 / 5 ≤ ‖c⁻¹ • x‖ ^ 2 := fun {c} hc hcε => by
          rw [mem_smul_modelBox hε, not_forall] at hx
          obtain ⟨i, hi⟩ := hx
          rw [not_lt] at hi
          have h1 : 1 ≤ ‖c⁻¹ • x‖ := by
            refine le_trans ?_ (PiLp.norm_apply_le (c⁻¹ • x) i)
            rw [PiLp.smul_apply, Real.norm_eq_abs, smul_eq_mul, abs_mul,
              abs_of_pos (inv_pos.2 hc), le_inv_mul_iff₀ hc, mul_one]
            exact hcε.trans hi
          nlinarith
        rw [hS.iff _ (hbig hε le_rfl), hS.iff _ (hbig hρ (by linarith))]
        constructor
        · intro h
          have := hS.smul_mem _ h (ρ⁻¹ * ε)
          rwa [smul_smul, mul_assoc, mul_inv_cancel₀ hε.ne', mul_one] at this
        · intro h
          have := hS.smul_mem _ h (ε⁻¹ * ρ)
          rwa [smul_smul, mul_assoc, mul_inv_cancel₀ hρ.ne', mul_one] at this
    · have hx : x ∉ (ε • ·) '' modelBox := fun h => hsq (hcube x h)
      rw [or_iff_left fun h => hx (hsub x h), hout x hx]
  -- the new link is immersed in the shadow
  have himm : ∀ i t, deriv ((toSpatial N₀).toLink.shadow i) t ≠ 0 := fun i t h0 => by
    obtain ⟨a, ha, hva⟩ := hv i t
    have hind := LinearIndependent.pair_iff.1 (N₀.isFramedLinkBand.independent i t)
    rw [Link.deriv_shadow] at h0
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h0
    simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
    have hv' : curveVelocity (𝓡 3) (fun u => (N₀.band i u).proj) t =
        deriv ((toSpatial N₀).toLink.curve i) t :=
      curveVelocity_eq_deriv ((toSpatial N₀).toLink.curve i) t
    obtain ⟨ha1, -⟩ := hind a (-(deriv ((toSpatial N₀).toLink.curve i) t 2)) (by
      rw [hv', hva]
      show a • deriv ((toSpatial N₀).toLink.curve i) t +
        -(deriv ((toSpatial N₀).toLink.curve i) t 2) • (a • vertical) = (0 : E3)
      ext j
      fin_cases j <;> simp [vertical, h1, h2]
      ring)
    exact ha.ne' ha1
  -- only points over the square are moved
  have hkeep : ∀ x : E3, χ (H.toFun 1 x) = χ x ∧ (χ x ≠ k₀ → H.toFun 1 x = x) := fun x => by
    by_cases hx : x ∈ (ε • ·) '' modelBox
    · have hx' : H.toFun 1 x ∈ (ε • ·) '' modelBox := by
        by_contra h
        exact h ((H.injective_toFun 1 (hoff _ h)).symm ▸ hx)
      have h₀ := fun y hy => hχ y (hcube y hy).1 (hcube y hy).2
      exact ⟨(h₀ _ hx').trans (h₀ _ hx).symm, fun h => absurd (h₀ _ hx) h⟩
    · exact ⟨congrArg χ (hoff x hx), fun _ => hoff x hx⟩
  refine ⟨H, (toSpatial N₀).toLink, himm, Equiv.refl _, ?_,
    fun i t => hkeep (L.curve i t), fun x => ?_⟩
  · exact Eq.subst (motive := fun g => N₀.IsColouredStep k₀ (fun i => χ (L.curve i 0))
        (verticalVersion himm hε.ne') g)
      (funext fun i => ((hkeep (L.curve i 0)).1).symm)
      (isColouredStep_verticalVersion himm hε hv k₀ _)
  · rw [← key x, FramedLink.mem_image]
    rfl

end Canon.Skein.SpaceBracket

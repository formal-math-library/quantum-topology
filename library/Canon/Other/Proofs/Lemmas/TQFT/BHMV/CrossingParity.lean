import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CurveIsotopy
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.DiscSlab
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.HoleLift
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TransversalDiagram
import Canon.Other.Proofs.Lemmas.TQFT.Collar.Push

/-!
# The parity of the crossings with the boundary of a meridian disc

A slab round a meridian disc gives a map of the standard handlebody to the circle which, at a high
level of the collar, turns once across a band about the curve of the disc. A flat link of the
collar that winds evenly round every hole winds evenly under this map, so its shadow crosses the
curve in an even number of points.

## Main results

* `Canon.DiscPlane.even_ncard_shadow_inter`
* `Canon.IsMeridianDisc.even_ncard_shadow_inter`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology Real

namespace Canon

open Skein.LineKink (Space)
open BHMVPlanar (Hole)

/-- An odd smooth step from `-1` to `1`, constant outside `[-ε, ε]`. -/
private def stepProfile (ε y : ℝ) : ℝ := y / √(y ^ 2 + Real.smoothTransition (1 - y ^ 2 / ε ^ 2))

/-- One turn of the circle across `[-ε, ε]`. -/
private def bandPhase (ε y : ℝ) : Circle := Circle.exp (π * stepProfile ε y)

private lemma stepDenominator_pos (ε y : ℝ) :
    0 < y ^ 2 + Real.smoothTransition (1 - y ^ 2 / ε ^ 2) := by
  by_cases hy : y = 0
  · simp [hy]
  · exact add_pos_of_pos_of_nonneg (by positivity) (Real.smoothTransition.nonneg _)

private lemma contDiff_stepProfile (ε : ℝ) : ContDiff ℝ ∞ (stepProfile ε) := by
  refine contDiff_id.div ?_ fun y => (Real.sqrt_pos.2 (stepDenominator_pos ε y)).ne'
  exact ((contDiff_id.pow 2).add (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_id.pow 2).div_const _)))).sqrt
      fun y => (stepDenominator_pos ε y).ne'

private lemma hasDerivAt_stepProfile (ε : ℝ) : HasDerivAt (stepProfile ε) 1 0 := by
  have hd : DifferentiableAt ℝ
      (fun y : ℝ => √(y ^ 2 + Real.smoothTransition (1 - y ^ 2 / ε ^ 2))) 0 :=
    (((contDiff_id.pow 2).add (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_id.pow 2).div_const _)))).sqrt
        fun y => (stepDenominator_pos ε y).ne').differentiable (n := ∞) (by simp) 0
  exact ((hasDerivAt_id (0 : ℝ)).div hd.hasDerivAt
    (Real.sqrt_pos.2 (stepDenominator_pos ε 0)).ne').congr_deriv (by simp)

private lemma continuous_bandPhase (ε : ℝ) : Continuous (bandPhase ε) :=
  Circle.exp.continuous.comp (continuous_const.mul (contDiff_stepProfile ε).continuous)

private lemma bandPhase_of_le {ε y : ℝ} (hε : 0 < ε) (hy : ε ≤ |y|) :
    bandPhase ε y = Circle.exp π := by
  have h0 : Real.smoothTransition (1 - y ^ 2 / ε ^ 2) = 0 := by
    refine Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ((one_le_div (pow_pos hε 2)).2 ?_))
    rw [← sq_abs y]
    exact pow_le_pow_left₀ hε.le hy 2
  have hy0 : y ≠ 0 := fun h => by simp [h] at hy; linarith
  rw [bandPhase, stepProfile, h0, add_zero, Real.sqrt_sq_eq_abs]
  rcases abs_choice y with e | e <;> rw [e]
  · rw [div_self hy0, mul_one]
  · rw [div_neg, div_self hy0, mul_neg_one]
    exact Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩

private lemma bandPhase_eq_one_iff (ε y : ℝ) : bandPhase ε y = 1 ↔ y = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [bandPhase, stepProfile, h]⟩
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
  have hd := stepDenominator_pos ε y
  have hle : |stepProfile ε y| ≤ 1 := by
    rw [stepProfile, abs_div, abs_of_pos (Real.sqrt_pos.2 hd), div_le_one (Real.sqrt_pos.2 hd)]
    exact Real.abs_le_sqrt (le_add_of_nonneg_right (Real.smoothTransition.nonneg _))
  have hs : stepProfile ε y = 2 * m := mul_left_cancel₀ Real.pi_ne_zero (hm.trans (by ring))
  rw [hs, abs_mul, abs_two] at hle
  have hm0 : |(m : ℝ)| < 1 := by linarith
  rw [show m = 0 from Int.abs_lt_one_iff.1 (by exact_mod_cast hm0), Int.cast_zero, mul_zero,
    stepProfile, div_eq_zero_iff] at hs
  exact hs.resolve_right (Real.sqrt_pos.2 hd).ne'

private lemma hasDerivAt_bandPhase {ε : ℝ} {y : ℝ → ℝ} {d t : ℝ} (hy : HasDerivAt y d t)
    (h0 : y t = 0) : HasDerivAt (fun u => (bandPhase ε (y u) : ℂ)) (π * d * Complex.I) t := by
  have hs : HasDerivAt (fun u => π * stepProfile ε (y u)) (π * d) t := by
    simpa using ((hasDerivAt_stepProfile ε).comp_of_eq t hy h0.symm).const_mul π
  have he := (hs.ofReal_comp.mul_const Complex.I).cexp
  simp only [bandPhase, Circle.coe_exp]
  refine he.congr_deriv ?_
  simp [stepProfile, h0]

private lemma differentiableAt_bandPhase {ε : ℝ} {y : ℝ → ℝ} {t : ℝ}
    (hy : DifferentiableAt ℝ y t) : DifferentiableAt ℝ (fun u => (bandPhase ε (y u) : ℂ)) t := by
  simp only [bandPhase, Circle.coe_exp]
  exact ((Complex.ofRealCLM.differentiableAt.comp t
    ((((contDiff_stepProfile ε).differentiable (by simp) (y t)).comp t hy).const_mul π)).mul_const
      Complex.I).cexp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] {g : ℕ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- On a band, the differential of the band and a motion along the band only give a multiple of
the velocity of its core. -/
private lemma exists_band_coords [I.Boundaryless] {e : ℝ × ℝ → F} (he : IsAnnularBand I e)
    {γ : SimpleClosedCurve I F} (hcore : ∀ s, e (s, 0) = γ s) {x : ℝ → F}
    (hx : ContMDiff 𝓘(ℝ) I ∞ x) {t : ℝ} {p : ℝ × ℝ} (hp : e p = x t) :
    ∃ w : ℝ → ℝ × ℝ, w t = p ∧ DifferentiableAt ℝ w t ∧ (∀ᶠ u in 𝓝 t, e (w u) = x u) ∧
      (p.2 = 0 → (deriv w t).2 = 0 →
        curveVelocity I x t = (deriv w t).1 • γ.velocity p.1) := by
  obtain ⟨Φ, hpΦ, hΦ⟩ := he.isLocalDiffeomorph p
  have hxt : x t ∈ Φ.target := by
    rw [← hp, hΦ hpΦ]
    exact Φ.map_source hpΦ
  have hev : ∀ᶠ u in 𝓝 t, x u ∈ Φ.target :=
    hx.continuous.continuousAt.eventually (Φ.open_target.mem_nhds hxt)
  have hw : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u => Φ.symm (x u)) t :=
    ((Φ.symm.contMDiffOn_toFun.contMDiffAt (Φ.open_target.mem_nhds hxt)).comp t
      (hx t)).mdifferentiableAt (by simp)
  have hwt : Φ.symm (x t) = p := by
    rw [← hp, hΦ hpΦ]
    exact Φ.left_inv hpΦ
  have hd : DifferentiableAt ℝ (fun u => Φ.symm (x u)) t :=
    mdifferentiableAt_iff_differentiableAt.1 hw
  have heq : ∀ᶠ u in 𝓝 t, e (Φ.symm (x u)) = x u :=
    hev.mono fun u hu => (hΦ (Φ.map_target hu)).trans (Φ.right_inv hu)
  refine ⟨_, hwt, hd, heq, fun hp2 h0 => ?_⟩
  set w := fun u => Φ.symm (x u)
  have hγ : γ.velocity p.1 = mfderiv 𝓘(ℝ, ℝ × ℝ) I e (p.1, 0) ((1 : ℝ), (0 : ℝ)) := by
    have hin : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u : ℝ => (u, (0 : ℝ))) p.1
        ((ContinuousLinearMap.id ℝ ℝ).prod 0) :=
      ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const 0 p.1)).hasMFDerivAt
    have h := ((he.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt (x := (p.1, (0 : ℝ)))).comp
      p.1 hin
    rw [show e ∘ (fun u : ℝ => (u, (0 : ℝ))) = γ.toFun from funext hcore] at h
    show mfderiv 𝓘(ℝ, ℝ) I γ.toFun p.1 (1 : ℝ) = _
    rw [h.mfderiv]
    rfl
  have hcomp : curveVelocity I x t = mfderiv 𝓘(ℝ, ℝ × ℝ) I e (w t) (deriv w t) := by
    show mfderiv 𝓘(ℝ) I x t (1 : ℝ) = _
    rw [(EventuallyEq.mfderiv_eq (heq.mono fun _ h => h.symm) :
        mfderiv 𝓘(ℝ) I x t = mfderiv 𝓘(ℝ) I (e ∘ w) t),
      mfderiv_comp t (he.contMDiff.mdifferentiableAt (by simp)) hw, mfderiv_eq_fderiv]
    rfl
  have hwt' : w t = (p.1, 0) := hwt.trans (Prod.ext rfl hp2)
  have hv : deriv w t = (deriv w t).1 • ((1 : ℝ), (0 : ℝ)) :=
    Prod.ext (by simp) (by simpa using h0)
  rw [hcomp, hγ, hwt']
  exact (congrArg _ hv).trans (map_smul _ _ _)

variable [T2Space F] [CompactSpace F] [I.Boundaryless]
  {oP : ManifoldOrientation (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
  {c : F × openUnitInterval → standardHandlebodyUnion [g]}
  {hc : IsBoundaryCollar oP (standardHandlebodyOrientation [g]) c}
  {γ : SimpleClosedCurve I F} {d : openUnitDisc → standardHandlebodyUnion [g]}

/-- **Parity.** A flat link that winds evenly round every hole crosses the curve of a meridian disc
in an even number of points. -/
theorem DiscPlane.even_ncard_shadow_inter (D : DiscPlane hc γ d) {e : ℝ × ℝ → F}
    (he : IsAnnularBand I e) (hcore : ∀ t, e (t, 0) = γ t)
    {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)} (hL : L.IsFlat)
    (ht : L.IsShadowTransverse γ) (hsign : ∀ q, collarSigns c L q = 1) :
    Even (L.shadow ∩ γ.range).ncard := by
  classical
  obtain ⟨G, ε₀, O, hε₀, hO, hAO, hG, hinj, hbij, hGU, hG0, hGc⟩ :=
    D.exists_slab he hcore (σ₁ := 1) (σ₂ := 3) one_pos
  set R₁ := Real.exp (2 * π * 1) with hR₁
  set R₂ := Real.exp (2 * π * 3) with hR₂
  set h := D.height 2 with hh
  set a := D.height 3 with ha
  have hmono : StrictMono fun σ => (D.height σ : ℝ) := strictMono_of_deriv_pos D.deriv_height_pos
  have hha : h < a := hmono (show (2 : ℝ) < 3 by norm_num)
  -- the disc below the first circle misses the level
  set lev : Set Space := Subtype.val '' (c '' (univ ×ˢ {h})) with hlev
  have hlevc : IsClosed lev := (((isCompact_univ.prod isCompact_singleton).image
    hc.contMDiff.continuous).image continuous_subtype_val).isClosed
  have hmiss : Metric.closedBall (0 : ℂ) R₁ ×ˢ ({0} : Set ℝ) ⊆ G ⁻¹' levᶜ := by
    rintro ⟨z, y⟩ ⟨hz, rfl⟩ ⟨_, ⟨⟨x, k⟩, ⟨-, rfl⟩, rfl⟩, hq⟩
    rw [hG0] at hq
    have hq' : c (x, h) = D.toFun z := Subtype.ext hq
    obtain ⟨s, hs⟩ := D.mem_range_of_lt (x, h) (hmono (show (0 : ℝ) < 2 by norm_num))
      (D.range_eq ▸ ⟨z, hq'.symm⟩)
    have hz2 : z = polarExp 2 s := D.injective (by
      rw [D.apply_polarExp 2 s (by norm_num), ← hq', show γ s = x from hs])
    rw [Metric.mem_closedBall, dist_zero_right, hz2, norm_polarExp, hR₁, Real.exp_le_exp] at hz
    nlinarith [Real.pi_pos]
  obtain ⟨u, v, -, hvo, hu, hv0, huv⟩ := generalized_tube_lemma (isCompact_closedBall _ _)
    (isCompact_singleton (x := (0 : ℝ))) (hlevc.isOpen_compl.preimage hG.continuous) hmiss
  obtain ⟨ε₁, hε₁, hεv⟩ := Metric.isOpen_iff.1 hvo 0 (hv0 rfl)
  set ε := min ε₀ (ε₁ / 2) with hεdef
  have hε : 0 < ε := lt_min hε₀ (half_pos hε₁)
  set A : Set (ℂ × ℝ) := Metric.closedBall 0 R₂ ×ˢ Icc (-ε) ε with hA
  have hsub : A ⊆ O := (Set.prod_mono Subset.rfl
    (Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _))).trans hAO
  have hAc : IsCompact A := (isCompact_closedBall _ _).prod isCompact_Icc
  set B : Set (ℂ × ℝ) := Metric.ball 0 R₂ ×ˢ Ioo (-ε) ε with hB
  have hBA : B ⊆ A := Set.prod_mono Metric.ball_subset_closedBall Ioo_subset_Icc_self
  have hGB : IsOpen (G '' B) := isOpen_iff_mem_nhds.2 fun p ⟨q, hq, hqp⟩ => by
    let e' := (LinearEquiv.ofBijective (fderiv ℝ G q).toLinearMap
      (hbij q (hsub (hBA hq)))).toContinuousLinearEquiv
    have hs : HasStrictFDerivAt G (e' : _ →L[ℝ] Space) q := by
      refine (hG.contDiffAt.hasStrictFDerivAt (by simp)).congr_fderiv ?_
      ext v <;> rfl
    rw [← hqp, ← hs.map_nhds_eq_of_equiv]
    exact image_mem_map ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds hq)
  -- the map to the circle below the height `a`
  set N : Set (standardHandlebodyUnion [g]) := Subtype.val ⁻¹' (G '' A) with hN
  set θ : standardHandlebodyUnion [g] → Circle := fun p =>
    if p ∈ N then bandPhase ε (invFunOn G A (p : Space)).2 else Circle.exp π with hθ
  have hθG : ∀ q ∈ A, ∀ p : standardHandlebodyUnion [g], (p : Space) = G q →
      θ p = bandPhase ε q.2 := fun q hq p hp => by
    have hpN : p ∈ N := ⟨q, hq, hp.symm⟩
    simp only [hθ, if_pos hpN, hp]
    rw [(hinj.mono hsub).leftInvOn_invFunOn hq]
  set M : Set (standardHandlebodyUnion [g]) := (c '' (univ ×ˢ Ici a))ᶜ with hM
  have hedge : ∀ p ∈ M, (p : Space) ∉ G '' B → θ p = Circle.exp π := fun p hp hpB => by
    by_cases hpN : p ∈ N
    · obtain ⟨⟨z, y⟩, hq, hqp⟩ := hpN
      rw [hθG _ hq p hqp.symm]
      refine bandPhase_of_le hε (not_lt.1 fun hy => hpB ⟨(z, y), ⟨?_, abs_lt.1 hy⟩, hqp⟩)
      rw [Metric.mem_ball]
      refine lt_of_le_of_ne (Metric.mem_closedBall.1 hq.1) fun hz => hp ?_
      rw [dist_zero_right] at hz
      obtain ⟨σ, s, hσ, hzs⟩ := exists_polarExp_eq (z := z)
        (by rw [hz, hR₂]; exact Real.one_le_exp (by positivity))
      have hσ3 : σ = 3 := by
        rw [← hzs, norm_polarExp, hR₂, Real.exp_eq_exp] at hz
        exact mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) hz
      refine ⟨(e (s, y), a), ⟨mem_univ _, show a ≤ a from le_rfl⟩, Subtype.ext ?_⟩
      rw [← hqp, ← hzs, hGc σ s y (by linarith), hσ3, ← ha]
    · exact if_neg hpN
  have hθN : ContinuousOn θ N := by
    have hinv : ContinuousOn (invFunOn G A) (G '' A) := continuousOn_iff_isClosed.2 fun C hC => by
      refine ⟨G '' (A ∩ C), ((hAc.inter_right hC).image hG.continuous).isClosed, ?_⟩
      ext p
      constructor
      · rintro ⟨hp, q, hq, rfl⟩
        refine ⟨⟨q, ⟨hq, ?_⟩, rfl⟩, q, hq, rfl⟩
        rwa [mem_preimage, (hinj.mono hsub).leftInvOn_invFunOn hq] at hp
      · rintro ⟨⟨q, ⟨hq, hqC⟩, rfl⟩, hp⟩
        exact ⟨by rwa [mem_preimage, (hinj.mono hsub).leftInvOn_invFunOn hq], hp⟩
    refine ((continuous_bandPhase ε).comp_continuousOn (continuous_snd.comp_continuousOn
      (hinv.comp continuous_subtype_val.continuousOn fun _ hp => hp))).congr fun p hp => if_pos hp
  have hθM : ContinuousOn θ M := by
    have hNc : IsClosed N := (hAc.image hG.continuous).isClosed.preimage continuous_subtype_val
    have h2 : ContinuousOn θ (M \ Subtype.val ⁻¹' (G '' B)) :=
      continuousOn_const.congr fun p hp => hedge p hp.1 hp.2
    intro p hp
    have h1 : ContinuousWithinAt θ (M ∩ N) p := by
      by_cases hpN : p ∈ N
      · exact (hθN p hpN).mono inter_subset_right
      · exact continuousWithinAt_of_notMem_closure fun hcl =>
          hpN (hNc.closure_subset (closure_mono inter_subset_right hcl))
    have h2' : ContinuousWithinAt θ (M \ Subtype.val ⁻¹' (G '' B)) p := by
      by_cases hpB : (p : Space) ∈ G '' B
      · refine continuousWithinAt_of_notMem_closure fun hcl => ?_
        obtain ⟨x, hx, hxB⟩ := mem_closure_iff.1 hcl _ (hGB.preimage continuous_subtype_val) hpB
        exact hxB.2 hx
      · exact h2 p ⟨hp, hpB⟩
    refine (h1.union h2').mono fun x hx => ?_
    by_cases hxB : (x : Space) ∈ G '' B
    · exact Or.inl ⟨hx, image_mono hBA hxB⟩
    · exact Or.inr ⟨hx, hxB⟩
  -- at the level `h`
  set φ : F → Circle := fun x => θ (c (x, h)) with hφ
  have hφout : ∀ x, (∀ s y, |y| ≤ ε → e (s, y) ≠ x) → φ x = Circle.exp π := fun x hx => by
    refine if_neg ?_
    rintro ⟨⟨z, y⟩, ⟨hz, hy⟩, hq⟩
    by_cases hz1 : ‖z‖ ≤ R₁
    · refine huv (show (z, y) ∈ u ×ˢ v from ⟨hu (mem_closedBall_zero_iff.2 hz1), hεv ?_⟩)
        ⟨c (x, h), ⟨(x, h), ⟨mem_univ _, rfl⟩, rfl⟩, hq.symm⟩
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact ((abs_le.2 hy).trans (min_le_right _ _)).trans_lt (half_lt_self hε₁)
    · obtain ⟨σ, s, hσ, hzs⟩ := exists_polarExp_eq (z := z)
        ((Real.one_le_exp (by positivity)).trans (hR₁ ▸ (not_le.1 hz1).le))
      have hσ1 : 1 ≤ σ := by
        rw [← hzs, norm_polarExp, hR₁, not_le, Real.exp_lt_exp] at hz1
        exact (lt_of_mul_lt_mul_left hz1 (by positivity)).le
      rw [← hzs, hGc σ s y hσ1] at hq
      exact hx s y (abs_le.2 hy) (congrArg Prod.fst (hc.injective (Subtype.ext hq)))
  have hφband : ∀ p : ℝ × ℝ, φ (e p) = bandPhase ε p.2 := by
    rintro ⟨s, y⟩
    rcases le_or_gt |y| ε with hy | hy
    · refine hθG (polarExp 2 s, y) ⟨?_, abs_le.1 hy⟩ _ ?_
      · rw [mem_closedBall_zero_iff, norm_polarExp, hR₂]
        exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
      · rw [hGc 2 s y one_le_two]
    · rw [bandPhase_of_le hε hy.le]
      refine hφout _ fun s' y' hy' heq => ?_
      obtain ⟨hyy, -⟩ := he.injective_mod _ _ heq
      simp only at hyy
      rw [hyy] at hy'
      linarith
  have hφone : ∀ x, φ x = 1 ↔ x ∈ γ.range := fun x => by
    constructor
    · intro h1
      by_contra hxγ
      have hne : Circle.exp π ≠ 1 := fun hpi => by
        obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 hpi
        have : (1 : ℝ) = 2 * m := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
        have h2 : (1 : ℤ) = 2 * m := by exact_mod_cast this
        omega
      by_cases hxe : x ∈ range e
      · obtain ⟨⟨s, y⟩, rfl⟩ := hxe
        rw [hφband, bandPhase_eq_one_iff] at h1
        exact hxγ ⟨s, by rw [← hcore, show y = 0 from h1]⟩
      · exact hne ((hφout x fun s y _ hsy => hxe ⟨(s, y), hsy⟩).symm.trans h1)
    · rintro ⟨s, rfl⟩
      rw [← hcore, hφband, bandPhase_eq_one_iff]
  -- the curves of the link
  set x : Fin L.numComponents → ℝ → F := fun i t => (L.curve i t).1 with hx
  have hxd : ∀ i, ContMDiff 𝓘(ℝ) I ∞ (x i) := fun i => L.contMDiff_curve_fst i
  have hφd : ∀ i, Differentiable ℝ fun t => (φ (x i t) : ℂ) := fun i t => by
    by_cases hxe : x i t ∈ range e
    · obtain ⟨p, hp⟩ := hxe
      obtain ⟨w, -, hwd, hwe, -⟩ := exists_band_coords he hcore (hxd i) hp
      refine (differentiableAt_bandPhase (ε := ε) hwd.snd).congr_of_eventuallyEq ?_
      filter_upwards [hwe] with u hu
      rw [← hu, hφband]
    · set K := e '' (Icc (0 : ℝ) 1 ×ˢ Icc (-ε) ε) with hK
      have hKc : IsClosed K :=
        ((isCompact_Icc.prod isCompact_Icc).image he.contMDiff.continuous).isClosed
      have hmem : x i t ∉ K := fun hm => hxe (image_subset_range _ _ hm)
      refine (differentiableAt_const ((Circle.exp π : Circle) : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [(hxd i).continuous.continuousAt.preimage_mem_nhds
        (hKc.isOpen_compl.mem_nhds hmem)] with u hu
      rw [hφout _ fun s y hy hsy => hu ⟨(Int.fract s, y), ⟨⟨Int.fract_nonneg s,
        (Int.fract_lt_one s).le⟩, abs_le.1 hy⟩, by
          rw [← hsy, show Int.fract s = s + ((-⌊s⌋ : ℤ) : ℝ) by
            push_cast; rw [← sub_eq_add_neg]; rfl, he.apply_add_int]⟩]
  have hreg : ∀ i t, φ (x i t) = 1 → deriv (fun s => (φ (x i s) : ℂ)) t ≠ 0 := fun i t h1 => by
    obtain ⟨s, hs⟩ := (hφone _).1 h1
    obtain ⟨w, hwt, hwd, hwe, hpar⟩ :=
      exists_band_coords he hcore (hxd i) ((hcore s).trans hs)
    have hd := hasDerivAt_bandPhase (ε := ε) (hwd.hasDerivAt.snd) (by rw [hwt])
    rw [(hd.congr_of_eventuallyEq (hwe.mono fun u hu => by rw [← hu, hφband])).deriv]
    refine mul_ne_zero (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) ?_) Complex.I_ne_zero
    intro hd0
    have hli := LinearIndependent.pair_iff.1 (ht i t s hs.symm) 1 (-(deriv w t).1) (by
      rw [one_smul, show L.shadowVelocity I Prod.fst i t = curveVelocity I (x i) t from rfl,
        hpar rfl (by exact_mod_cast hd0), neg_smul, add_neg_cancel])
    exact one_ne_zero hli.1
  have hnum : (L.image ∩ (fun p => φ p.1) ⁻¹' {1}).ncard = (L.shadow ∩ γ.range).ncard := by
    rw [← (hL.injOn_fst.mono inter_subset_left).ncard_image]
    congr 1
    ext y
    simp only [FramedLink.shadow, mem_image, mem_inter_iff, mem_preimage, mem_singleton_iff, hφone]
    exact ⟨fun ⟨p, ⟨hp, hy⟩, e⟩ => ⟨⟨p, hp, e⟩, e ▸ hy⟩,
      fun ⟨⟨p, hp, e⟩, hy⟩ => ⟨p, ⟨hp, e ▸ hy⟩, e⟩⟩
  have hcount : FramedLink.windingSign (fun p => φ p.1) L =
      (-1) ^ (L.image ∩ (fun p => φ p.1) ⁻¹' {1}).ncard :=
    L.windingSign_eq_neg_one_pow_ncard hφd hreg
  rw [hnum] at hcount
  -- deformation to a map of the whole handlebody
  obtain ⟨push, hpush, -, -, hpush0, -, hrange, -, hdown⟩ := hc.exists_push a
  have hmem : ∀ p, push 1 p ∈ M := fun p hp =>
    Set.disjoint_left.1 hrange (mem_range_self p) hp
  let Θ : C(standardHandlebodyUnion [g], Circle) :=
    ⟨fun p => θ (push 1 p), hθM.comp_continuous
      (hpush.continuous.comp (f := fun p => ((1 : ℝ), p)) (by fun_prop)) hmem⟩
  have hΘ : (L.map hc.contMDiff hc.injective hc.injective_mfderiv).windingSign Θ = 1 :=
    BHMVPlanar.windingSign_eq_one_of_holeAngle
      (L.map hc.contMDiff hc.injective hc.injective_mfderiv) (fun q => hsign q) Θ
  have hhom : L.windingSign (fun p => φ p.1) = L.windingSign fun p => Θ (c p) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    have hzc : Continuous fun t => ((L.curve i t).2 : ℝ) := (L.contDiff_curve_snd i).continuous
    -- lower to the level, inside the handlebody
    let z : ℝ × ℝ → openUnitInterval := fun p =>
      ⟨(1 - Real.smoothTransition p.1) * (L.curve i p.2).2 + Real.smoothTransition p.1 * h,
        (convex_Ioo (0 : ℝ) 1) (L.curve i p.2).2.2 h.2
          (sub_nonneg.2 (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _)
          (sub_add_cancel _ _)⟩
    have hz : Continuous z := by
      have hst := Real.smoothTransition.continuous.comp (continuous_fst (X := ℝ) (Y := ℝ))
      exact (((continuous_const.sub hst).mul (hzc.comp continuous_snd)).add
        (hst.mul continuous_const)).subtype_mk _
    have h1 := loopSign_eq_of_homotopy
      (G := fun p : ℝ × ℝ => Θ (c (x i p.2, z p)))
      (Θ.continuous.comp (hc.contMDiff.continuous.comp
        (((hxd i).continuous.comp continuous_snd).prodMk hz)))
      (fun s t => by
        have hper : L.curve i (t + 1) = L.curve i t := L.periodic_band_proj i t
        simp only [x, z, hper]) 0 1
    -- undo the push at the level
    have hbelow : ∀ s x', push s (c (x', h)) ∈ M := fun s x' ⟨⟨y, k⟩, ⟨_, hk⟩, hy⟩ => by
      obtain ⟨t', ht', hp⟩ := hdown s x' h
      rw [hp] at hy
      rw [(Prod.mk.inj (hc.injective hy)).2] at hk
      exact not_le.2 hha (le_trans hk ht')
    have h2 := loopSign_eq_of_homotopy
      (G := fun p : ℝ × ℝ => θ (push p.1 (c (x i p.2, h))))
      (hθM.comp_continuous (hpush.continuous.comp (f := fun p : ℝ × ℝ => (p.1, c (x i p.2, h)))
        (continuous_fst.prodMk (hc.contMDiff.continuous.comp
          (((hxd i).continuous.comp continuous_snd).prodMk continuous_const))))
        fun p => hbelow p.1 _)
      (fun s t => congrArg (fun y : F × openUnitInterval => θ (push s (c (y.1, h))))
        (L.periodic_band_proj i t)) 0 1
    have e0 : (fun t => Θ (c (x i t, z (0, t)))) = fun t => Θ (c (L.curve i t)) :=
      funext fun t => by
      congr 2
      exact Prod.ext rfl (Subtype.ext (by simp [z]))
    have e1 : (fun t => Θ (c (x i t, z (1, t)))) = fun t => θ (push 1 (c (x i t, h))) :=
      funext fun t => by
        show θ _ = θ _
        congr 3
        exact Prod.ext rfl (Subtype.ext (by simp [z]))
    simp only [hpush0, id_eq] at h2
    rw [e0, e1, ← h2] at h1
    exact h1.symm
  rw [hhom] at hcount
  have hone : ((-1 : ℤˣ)) ^ (L.shadow ∩ γ.range).ncard = 1 := hcount.symm.trans hΘ
  exact (neg_one_pow_eq_one_iff_even (by decide)).1 hone

omit [FiniteDimensional ℝ E] in
/-- The boundary of a meridian disc is crossed an even number of times by a flat link that winds
evenly round every hole. -/
theorem IsMeridianDisc.even_ncard_shadow_inter {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [T2Space F] [CompactSpace F]
    (o : ManifoldOrientation (𝓡 2) F)
    {oP : ManifoldOrientation ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval)}
    {c : F × openUnitInterval → standardHandlebodyUnion [g]}
    {hc : IsBoundaryCollar oP (standardHandlebodyOrientation [g]) c}
    {γ : SimpleClosedCurve (𝓡 2) F} {d : openUnitDisc → standardHandlebodyUnion [g]}
    (hd : IsMeridianDisc hc γ d)
    {L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval)} (hL : L.IsFlat)
    (ht : L.IsShadowTransverse γ) (hsign : ∀ q, collarSigns c L q = 1) :
    Even (L.shadow ∩ γ.range).ncard := by
  obtain ⟨D⟩ := hd.nonempty_discPlane
  obtain ⟨e, he, hcore⟩ := exists_annularBand o γ
  exact D.even_ncard_shadow_inter he hcore hL ht hsign

end Canon

end

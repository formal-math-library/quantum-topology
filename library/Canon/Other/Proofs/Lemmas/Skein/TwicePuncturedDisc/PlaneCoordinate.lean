import Canon.Other.Proofs.Lemmas.Analysis.RadialSqueeze
import Canon.Other.Proofs.Lemmas.Manifold.OpensVal
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.LoopImage
import Canon.Other.Proofs.Lemmas.Skein.CurveIsotopy
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Curves of the twice-punctured disc as loops in the plane

The disc of radius `4` is the image of the plane under a radial squeeze, so curves of the
twice-punctured disc are loops of the plane missing two points. A family of loops in the disc off
the two punctures moves a curve by isotopy.
-/

noncomputable section

open Set Function Canon.PlaneCurves
open scoped Manifold ContDiff Topology

namespace Canon.Skein.TwicePuncturedDisc

/-- The disc off the two punctures, as a set of complex numbers. -/
def planeRegion : Set ℂ := {z | Complex.equivRealProdCLM z ∈ twicePuncturedDisc}

lemma mem_planeRegion {z : ℂ} : z ∈ planeRegion ↔ ‖z‖ < 4 ∧ z ≠ 2 ∧ z ≠ -2 := by
  have hn : ‖z‖ < 4 ↔ z.re ^ 2 + z.im ^ 2 < 16 := by
    rw [← sq_lt_sq₀ (norm_nonneg z) (by norm_num), Complex.sq_norm, Complex.normSq_apply]
    norm_num [sq]
  simp only [planeRegion, mem_ofPred_eq, mem_twicePuncturedDisc, hn,
    Complex.equivRealProdCLM_apply]
  simp [Complex.ext_iff, Prod.ext_iff]

/-- The points of a curve as complex numbers. -/
def planeSet (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc) : Set ℂ :=
  range fun t => Complex.equivRealProdCLM.symm (γ t : twicePuncturedDisc).1

/-- The complex parameter of a curve. -/
lemma isLoop_curve (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc) :
    IsLoop fun t => Complex.equivRealProdCLM.symm (γ t : twicePuncturedDisc).1 := by
  have hv : ContDiff ℝ ∞ fun t => ((γ t : twicePuncturedDisc) : ℝ × ℝ) :=
    (contMDiff_subtype_val.comp γ.contMDiff_toFun).contDiff
  refine ⟨Complex.equivRealProdCLM.symm.contDiff.comp hv,
    fun t => congrArg (fun x : twicePuncturedDisc => Complex.equivRealProdCLM.symm x.1)
      (γ.periodic t),
    fun s t h => γ.injective_mod s t (Subtype.ext (Complex.equivRealProdCLM.symm.injective h)),
    fun t => ?_⟩
  have hd := (hv.differentiable (by simp) t).hasDerivAt
  have hd' : HasDerivAt (fun t => Complex.equivRealProdCLM.symm (γ t : twicePuncturedDisc).1)
      (Complex.equivRealProdCLM.symm (deriv (fun t => ((γ t : twicePuncturedDisc) : ℝ × ℝ)) t)) t :=
    Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt t hd
  rw [hd'.deriv]
  intro h0
  have h0' := Complex.equivRealProdCLM.symm.injective (h0.trans (map_zero _).symm)
  refine γ.immersion t ?_
  have hc := mfderiv_comp t ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (γ.contMDiff_toFun.mdifferentiableAt (x := t) (by simp))
    (g := (Subtype.val : twicePuncturedDisc → ℝ × ℝ))
  rw [mfderiv_eq_fderiv, mfderiv_opens_val] at hc
  have h1 := DFunLike.congr_fun hc (1 : ℝ)
  exact h1.symm.trans ((fderiv_apply_one_eq_deriv (f := Subtype.val ∘ γ.toFun) (x := t)).trans h0')

lemma planeSet_subset (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc) :
    planeSet γ ⊆ planeRegion := by
  rintro _ ⟨t, rfl⟩
  simp [planeRegion]

/-- A loop in the disc off the punctures as a simple closed curve. -/
def loopCurve (c : ℝ → ℂ) (hc : IsLoop c) (hm : ∀ t, c t ∈ planeRegion) :
    SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc :=
  curveOfPlane (fun t => Complex.equivRealProdCLM (c t))
    (Complex.equivRealProdCLM.contDiff.comp hc.contDiff) hm
    (fun t => congrArg Complex.equivRealProdCLM (hc.periodic t))
    (fun s t h => hc.inj s t (Complex.equivRealProdCLM.injective h))
    fun t h => by
      have hd := (hc.contDiff.differentiable (by simp) t).hasDerivAt
      have he := Complex.equivRealProdCLM.hasFDerivAt.comp_hasDerivAt t hd
      exact hc.deriv_ne t
        (Complex.equivRealProdCLM.injective ((he.deriv.symm.trans h).trans (map_zero _).symm))

lemma coe_loopCurve {c : ℝ → ℂ} (hc : IsLoop c) (hm : ∀ t, c t ∈ planeRegion) (t : ℝ) :
    ((loopCurve c hc hm t : twicePuncturedDisc) : ℝ × ℝ) = Complex.equivRealProdCLM (c t) := rfl

lemma planeSet_loopCurve {c : ℝ → ℂ} (hc : IsLoop c) (hm : ∀ t, c t ∈ planeRegion) :
    planeSet (loopCurve c hc hm) = range c := by
  refine congrArg range (funext fun t => ?_)
  rw [coe_loopCurve, ContinuousLinearEquiv.symm_apply_apply]

lemma range_eq_of_planeSet_eq {γ δ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc}
    (h : planeSet γ = planeSet δ) : γ.range = δ.range := by
  have key : ∀ c : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc,
      (fun x : twicePuncturedDisc => Complex.equivRealProdCLM.symm x.1) '' c.range = planeSet c :=
    fun c => (range_comp _ _).symm
  refine image_injective.2 (Complex.equivRealProdCLM.symm.injective.comp Subtype.val_injective) ?_
  exact (key γ).trans (h.trans (key δ).symm)

/-- The curve is isotopic to a curve with the points `S`. -/
def IsIsotopicToSet (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc) (S : Set ℂ) : Prop :=
  ∃ δ, planeSet δ = S ∧ γ.IsIsotopic δ

lemma isIsotopicToSet_self (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc) :
    IsIsotopicToSet γ (planeSet γ) :=
  ⟨γ, rfl, SimpleClosedCurve.IsIsotopic.refl γ⟩

lemma isIsotopic_of_planeSet_eq {γ δ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc}
    (h : planeSet γ = planeSet δ) : γ.IsIsotopic δ :=
  ⟨fun _ => γ, γ.contMDiff_toFun.comp contMDiff_snd, rfl, range_eq_of_planeSet_eq h⟩

lemma IsIsotopicToSet.isIsotopic {γ δ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc}
    (h : IsIsotopicToSet γ (planeSet δ)) : γ.IsIsotopic δ := by
  obtain ⟨ε, hε, hi⟩ := h
  exact hi.trans (isIsotopic_of_planeSet_eq hε)

/-- A family of loops in the disc off the punctures carries a curve along. -/
lemma IsIsotopicToSet.step {γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc}
    {F : ℝ → ℝ → ℂ} (hF : ContDiff ℝ ∞ (uncurry F)) (hl : ∀ s ∈ Icc (0 : ℝ) 1, IsLoop (F s))
    (hm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, F s t ∈ planeRegion) {S : Set ℂ}
    (h : IsIsotopicToSet γ S) (h0 : range (F 0) = S) : IsIsotopicToSet γ (range (F 1)) := by
  obtain ⟨δ, hδ, hi⟩ := h
  have ha : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  let Φ : ℝ → SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc := fun s =>
    loopCurve (F (Real.smoothTransition s)) (hl _ (ha s)) (hm _ (ha s))
  have hΦ : ∀ s, planeSet (Φ s) = range (F (Real.smoothTransition s)) := fun s =>
    planeSet_loopCurve _ _
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Complex.equivRealProdCLM
      (F (Real.smoothTransition p.1) p.2) :=
    Complex.equivRealProdCLM.contDiff.comp
      (hF.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd))
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ fun p : ℝ × ℝ => Φ p.1 p.2 :=
    fun p => by
      refine (ContMDiffWithinAt.subtypeVal_comp_iff _ (fun q : ℝ × ℝ => Φ q.1 q.2) univ p).1 ?_
      have := hs.contMDiff p
      rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have hstep : (Φ 0).IsIsotopic (Φ 1) := ⟨Φ, hsm, rfl, rfl⟩
  refine ⟨Φ 1, by rw [hΦ, Real.smoothTransition.one], hi.trans ((isIsotopic_of_planeSet_eq ?_).trans
    hstep)⟩
  rw [hΦ, Real.smoothTransition.zero, h0, hδ]

/-- A family of loops in the disc off the punctures carries a curve back. -/
lemma IsIsotopicToSet.step_back {γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc}
    {F : ℝ → ℝ → ℂ} (hF : ContDiff ℝ ∞ (uncurry F)) (hl : ∀ s ∈ Icc (0 : ℝ) 1, IsLoop (F s))
    (hm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, F s t ∈ planeRegion) {S : Set ℂ}
    (h : IsIsotopicToSet γ S) (h1 : range (F 1) = S) : IsIsotopicToSet γ (range (F 0)) := by
  have hsub : ∀ s ∈ Icc (0 : ℝ) 1, (1 : ℝ) - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have := h.step (F := fun s => F (1 - s))
    (hF.comp (((contDiff_const (c := (1 : ℝ))).sub contDiff_fst).prodMk contDiff_snd))
    (fun s hs => hl _ (hsub s hs)) (fun s hs => hm _ (hsub s hs)) (by simpa using h1)
  simpa using this

/-- The squeeze of the plane with weight `s`, scaled to the disc of radius `4`: at `s = 0` a
scaling, at `s = 1` a diffeomorphism onto the disc. -/
def discSqueeze (s : ℝ) (z : ℂ) : ℂ := (4 : ℝ) • radialSqueeze 1 (fun _ => s) (0 : ℂ) z

lemma contDiff_discSqueeze : ContDiff ℝ ∞ fun p : ℝ × ℂ => discSqueeze p.1 p.2 :=
  (contDiff_radialSqueeze (γ := fun (s : ℝ) _ => s) contDiff_fst 1 0).const_smul (4 : ℝ)

lemma discSqueeze_weight_zero (z : ℂ) : discSqueeze 0 z = (4 : ℝ) • z := by
  simp [discSqueeze, radialSqueeze, squeezeFactor]

lemma discSqueeze_neg (s : ℝ) (z : ℂ) : discSqueeze s (-z) = -discSqueeze s z := by
  simp [discSqueeze, radialSqueeze]

lemma injective_discSqueeze {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : Injective (discSqueeze s) :=
  fun _ _ e => injective_radialSqueeze one_pos le_rfl
    ⟨contDiff_const, antitone_const, fun _ => hs.1, fun _ => hs.2⟩ (0 : ℂ)
    (smul_right_injective ℂ (four_ne_zero (α := ℝ)) e)

lemma injective_fderiv_discSqueeze {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (z : ℂ) :
    Injective (fderiv ℝ (discSqueeze s) z) := by
  have hd : DifferentiableAt ℝ (radialSqueeze 1 (fun _ => s) (0 : ℂ)) z :=
    (((contDiff_radialSqueeze (γ := fun (s : ℝ) _ => s) contDiff_fst 1 (0 : ℂ)).comp
      ((contDiff_const (c := s)).prodMk contDiff_id)).differentiable (by simp)) z
  have hb := (bijective_fderiv_radialSqueeze one_pos le_rfl
    ⟨contDiff_const, antitone_const, fun _ => hs.1, fun _ => hs.2⟩ (0 : ℂ) z).1
  have hd' : HasFDerivAt (discSqueeze s)
      ((4 : ℝ) • fderiv ℝ (radialSqueeze 1 (fun _ => s) (0 : ℂ)) z) z :=
    hd.hasFDerivAt.const_smul (4 : ℝ)
  rw [hd'.fderiv]
  exact fun x y e => hb (smul_right_injective ℂ (four_ne_zero (α := ℝ)) e)

/-- The squeezes carry loops to loops. -/
lemma _root_.Canon.PlaneCurves.IsLoop.discSqueeze {c : ℝ → ℂ} (h : IsLoop c) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : IsLoop fun t => discSqueeze s (c t) :=
  h.comp_immersion (contDiff_discSqueeze.comp ((contDiff_const (c := s)).prodMk contDiff_id))
    (injective_discSqueeze hs) (injective_fderiv_discSqueeze hs)

lemma norm_discSqueeze_one_lt (z : ℂ) : ‖discSqueeze 1 z‖ < 4 := by
  have h := norm_radialSqueeze_sub_lt one_pos (0 : ℂ) z
  rw [sub_zero] at h
  rw [discSqueeze, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  linarith

lemma discSqueeze_one_smul {w : ℂ} (hw : ‖w‖ = 1) (R : ℝ) :
    discSqueeze 1 (R • w) = (4 * R / √(1 + R ^ 2)) • w := by
  simp only [discSqueeze, radialSqueeze, squeezeFactor, sub_zero, zero_add, sub_self, one_mul,
    norm_smul, hw, mul_one, Real.norm_eq_abs, sq_abs, smul_smul]
  congr 1
  ring

/-- The coordinate of a point of the disc in the plane. -/
def planeCoord (z : ℂ) : ℂ := radialUnsqueeze 1 0 ((1 / 4 : ℝ) • z)

lemma discSqueeze_planeCoord {z : ℂ} (hz : ‖z‖ < 4) : discSqueeze 1 (planeCoord z) = z := by
  have h : ‖(1 / 4 : ℝ) • z - 0‖ < 1 := by
    rw [sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    linarith
  rw [discSqueeze, planeCoord, radialSqueeze_radialUnsqueeze one_pos h, smul_smul]
  norm_num

/-- The coordinate of the puncture `(2, 0)`. -/
def punctureCoord : ℂ := planeCoord 2

lemma discSqueeze_punctureCoord : discSqueeze 1 punctureCoord = 2 :=
  discSqueeze_planeCoord (by norm_num)

lemma discSqueeze_one_mem_planeRegion {z : ℂ} :
    discSqueeze 1 z ∈ planeRegion ↔ z ≠ punctureCoord ∧ z ≠ -punctureCoord := by
  have e : ∀ p, discSqueeze 1 z = discSqueeze 1 p ↔ z = p := fun p =>
    (injective_discSqueeze (right_mem_Icc.2 zero_le_one)).eq_iff
  have h := e punctureCoord
  have h' := e (-punctureCoord)
  rw [discSqueeze_neg, discSqueeze_punctureCoord] at h'
  rw [discSqueeze_punctureCoord] at h
  rw [mem_planeRegion, ne_eq, ne_eq, h, h']
  exact and_iff_right (norm_discSqueeze_one_lt z)

lemma contDiffAt_planeCoord {z : ℂ} (hz : ‖z‖ < 4) : ContDiffAt ℝ ∞ planeCoord z := by
  have hd : ContDiff ℝ ∞ fun y : ℂ => (1 / 4 : ℝ) • y - 0 :=
    (contDiff_id.const_smul (1 / 4 : ℝ)).sub contDiff_const
  have hn : (1 : ℝ) ^ 2 - ‖(1 / 4 : ℝ) • z - 0‖ ^ 2 ≠ 0 := by
    rw [sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    nlinarith [norm_nonneg z]
  exact contDiffAt_const.add ((contDiffAt_const.div
    ((contDiffAt_const.sub (hd.norm_sq ℝ).contDiffAt).sqrt hn)
    (Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (by
      rw [sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      nlinarith [norm_nonneg z]) hn.symm))).smul hd.contDiffAt)

/-- A curve of the twice-punctured disc is the squeezed image of a loop of the plane. -/
theorem exists_planeLoop (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc) :
    ∃ c : ℝ → ℂ, IsLoop c ∧ (∀ t, discSqueeze 1 (c t) ∈ planeRegion) ∧
      range (fun t => discSqueeze 1 (c t)) = planeSet γ := by
  have hl := isLoop_curve γ
  set d : ℝ → ℂ := fun t => Complex.equivRealProdCLM.symm (γ t : twicePuncturedDisc).1
  have hd : ∀ t, d t ∈ planeRegion := fun t => planeSet_subset γ ⟨t, rfl⟩
  have hd4 : ∀ t, ‖d t‖ < 4 := fun t => (mem_planeRegion.1 (hd t)).1
  have hsq : ∀ t, discSqueeze 1 (planeCoord (d t)) = d t := fun t => discSqueeze_planeCoord (hd4 t)
  have hc : ContDiff ℝ ∞ fun t => planeCoord (d t) := contDiff_iff_contDiffAt.2 fun t =>
    (contDiffAt_planeCoord (hd4 t)).comp t hl.contDiff.contDiffAt
  refine ⟨fun t => planeCoord (d t), ⟨hc, fun t => congrArg planeCoord (hl.periodic t),
    fun s t h => hl.inj s t (by rw [← hsq s, ← hsq t]; exact congrArg (discSqueeze 1) h),
    fun t h0 => hl.deriv_ne t ?_⟩, fun t => by rw [hsq]; exact hd t,
    congrArg range (funext hsq)⟩
  have hs : DifferentiableAt ℝ (discSqueeze 1) (planeCoord (d t)) :=
    ((contDiff_discSqueeze.comp ((contDiff_const (c := (1 : ℝ))).prodMk contDiff_id)).differentiable
      (by simp)) _
  have := hs.hasFDerivAt.comp_hasDerivAt t ((hc.differentiable (by simp)) t).hasDerivAt
  rw [h0, map_zero] at this
  rw [show d = discSqueeze 1 ∘ fun u => planeCoord (d u) from (funext hsq).symm]
  exact this.deriv

end Canon.Skein.TwicePuncturedDisc

end

import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.MapComp
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPieceLift
import Canon.Other.Proofs.Lemmas.Skein.TorusKnotSurgery.PantsCircle
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.FigureEightResolution

/-!
# A relation in the product of the circle and the twice-punctured disc

The figure eight carried into the product is isotopic to the one with the other crossing carried
there with one more turn about each puncture: along the curve the turn is undone by a change of
height that is the same at the two times of the crossing. Resolving both gives a relation between
the inner loops and the outer loop of all numbers of turns.

## Main results

* `Canon.Skein.PantsCircle.sectionHom_relation`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Function Module

namespace Canon.Skein.PantsCircle

open Skein.TwicePuncturedDisc SolidTorus LensGluing

/-- The point of the plane at time `t` of the figure eight. -/
def eightComplex (t : ℝ) : ℂ := Complex.equivRealProdCLM.symm (eightPoint t)

/-- The difference of the squares of a point of the figure eight and of the punctures, turned
back by a half turn times the height of the crossing. -/
def turnedValue (t : ℝ) : ℂ :=
  (Circle.exp (-(π * cos (2 * π * t))) : ℂ) * ((eightComplex t + 2) * (eightComplex t - 2))

/-- The change of angle along the figure eight. -/
def angleShift (t : ℝ) : ℝ := Complex.arg (turnedValue t)

/-- The figure eight misses the punctures. -/
lemma eightComplex_ne (t : ℝ) : eightComplex t + 2 ≠ 0 ∧ eightComplex t - 2 ≠ 0 :=
  ne_zero_of_mem (x := ((1 : Circle), eightComplex t))
    (by simpa [mem_space, eightComplex] using eightPoint_mem t)

/-- The turned value is never a negative real or zero. -/
lemma turnedValue_mem_slitPlane (t : ℝ) : turnedValue t ∈ Complex.slitPlane := by
  by_contra h
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
  obtain ⟨hre, him⟩ := h
  simp only [turnedValue, eightComplex, eightPoint, sin_two_mul, Complex.mul_re, Complex.mul_im,
    Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, cos_neg, sin_neg,
    Complex.equivRealProdCLM_symm_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat] at hre him
  have hcs := Real.sin_sq_add_cos_sq (2 * π * t)
  have hsin : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < sin (π * x) := fun x hx =>
    sin_pos_of_pos_of_lt_pi (by nlinarith [pi_pos, hx.1]) (by nlinarith [pi_pos, hx.2])
  set c := cos (2 * π * t)
  set s := sin (2 * π * t)
  set C := cos (π * c) with hC
  set S := sin (π * c) with hS
  have hCS : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  set X := 9 * s ^ 2 - 4 * s ^ 2 * c ^ 2 - 4 with hX
  have him' : 12 * s ^ 2 * c * C - X * S = 0 := by linear_combination him
  have hre' : X * C + 12 * s ^ 2 * c * S ≤ 0 := by linear_combination hre
  have hY : 12 * s ^ 2 * c = (X * C + 12 * s ^ 2 * c * S) * S := by
    linear_combination C * him' - 12 * s ^ 2 * c * hCS
  rcases eq_or_ne c 0 with hc | hc
  · rw [hc, mul_zero, cos_zero] at hC
    rw [hc, mul_zero, sin_zero] at hS
    have hs : s ^ 2 = 1 := by rw [← hcs, hc]; ring
    rw [hX, hC, hS, hs, hc] at hre'
    linarith
  rcases eq_or_ne (s ^ 2) 0 with hs | hs
  · have hc1 : |c| = 1 := by
      rw [← sqrt_sq_eq_abs, sqrt_eq_one]
      linarith
    have hCm : C = -1 := by
      rw [hC, ← cos_abs, abs_mul, hc1, mul_one, abs_of_pos pi_pos, cos_pi]
    rw [hX, hCm, hs] at hre'
    linarith
  have hs' : 0 < s ^ 2 := (sq_nonneg s).lt_of_ne (Ne.symm hs)
  have hc2 : |c| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one]
    linarith
  rw [abs_lt] at hc2
  rcases lt_or_gt_of_ne hc with hlt | hgt
  · have hSn : S < 0 := by
      have := hsin (-c) ⟨by linarith, by linarith⟩
      rw [mul_neg, sin_neg] at this
      linarith
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hre' hSn.le, mul_pos hs' (neg_pos.2 hlt)]
  · have hSp : 0 < S := hsin c ⟨hgt, hc2.2⟩
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hre' hSp.le, mul_pos hs' hgt]

/-- Directions multiply. -/
lemma phase_mul_of_ne_zero {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    phase (z * w) = phase z * phase w := by
  conv_lhs => rw [← phase_mul_norm z, mul_assoc, phase_mul _ (mul_ne_zero
    (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)) hw), ← phase_mul_norm w, mul_left_comm,
    ← Complex.ofReal_mul, mul_comm (phase w : ℂ),
    phase_ofReal_mul (mul_pos (norm_pos_iff.2 hz) (norm_pos_iff.2 hw))]

/-- The change of angle is the turn of one turn about each puncture, less a half turn times the
height of the crossing. -/
lemma exp_angleShift (t : ℝ) :
    Circle.exp (angleShift t + π * cos (2 * π * t)) = twist (1, 1) (eightComplex t) := by
  obtain ⟨h₁, h₂⟩ := eightComplex_ne t
  rw [Circle.exp_add, show Circle.exp (angleShift t) = phase (turnedValue t) from rfl, turnedValue,
    phase_mul _ (mul_ne_zero h₁ h₂), mul_right_comm, ← Circle.exp_add, neg_add_cancel,
    Circle.exp_zero, one_mul, twist, zpow_one, zpow_one, phase_mul_of_ne_zero h₁ h₂]

/-- At the crossing there is no change of angle. -/
lemma angleShift_eq_zero {t : ℝ} (h : sin (2 * π * t) = 0) : angleShift t = 0 := by
  have hc : |cos (2 * π * t)| = 1 := by
    rw [← sqrt_sq_eq_abs, sqrt_eq_one]
    have := Real.sin_sq_add_cos_sq (2 * π * t)
    rw [h] at this
    linarith
  have e : turnedValue t = ((4 : ℝ) : ℂ) := by
    have hz : eightComplex t = 0 := by
      simp [eightComplex, eightPoint, sin_two_mul, h]
    rcases (abs_eq one_pos.le).1 hc with hc | hc <;>
      simp [turnedValue, hz, hc, Circle.coe_exp] <;> norm_num
  rw [angleShift, e, Complex.arg_ofReal_of_nonneg (by norm_num)]

/-- The family of lifts to the cover of the figure eights in the product. -/
def eightFamily (p : ℝ × ℝ) : ℝ × ℂ :=
  (2 * π * (1 / 2 + 1 / 4 * cos (2 * π * p.2)) + p.1 * angleShift p.2, eightComplex p.2)

/-- The change of angle is smooth. -/
lemma contDiff_angleShift : ContDiff ℝ ∞ angleShift := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have he : ContDiff ℝ ∞ eightComplex := by
    have : ContDiff ℝ ∞ eightPoint := by unfold eightPoint; fun_prop
    exact Complex.equivRealProdCLM.symm.contDiff.comp this
  have hv : ContDiff ℝ ∞ turnedValue := by
    unfold turnedValue
    simp only [Circle.coe_exp]
    exact (((Complex.ofRealCLM.contDiff.comp
      (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => -(π * cos (2 * π * t)))).mul
        contDiff_const).cexp).mul ((he.add contDiff_const).mul (he.sub contDiff_const))
  have h := Complex.imCLM.contDiff.contDiffAt.comp t
    (((Complex.contDiffAt_log (turnedValue_mem_slitPlane t)).restrict_scalars ℝ (n := ∞)).comp t
      hv.contDiffAt)
  refine h.congr_of_eventuallyEq (.of_forall fun s => ?_)
  simp [angleShift, Complex.log_im]

/-- The family is smooth. -/
lemma contDiff_eightFamily : ContDiff ℝ ∞ eightFamily := by
  have : ContDiff ℝ ∞ eightPoint := by unfold eightPoint; fun_prop
  exact ((by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
    2 * π * (1 / 2 + 1 / 4 * cos (2 * π * p.2))).add
      (contDiff_fst.mul (contDiff_angleShift.comp contDiff_snd))).prodMk
    ((Complex.equivRealProdCLM.symm.contDiff.comp this).comp contDiff_snd)

/-- The figure eight closes up. -/
lemma eightPoint_add_one (t : ℝ) : eightPoint (t + 1) = eightPoint t := by
  simp only [eightPoint, mul_add, mul_one, sin_add_two_pi, Prod.mk.injEq, true_and]
  rw [show 2 * (2 * π * t) + 2 * (2 * π) = 2 * (2 * π * t) + 2 * π + 2 * π from by ring,
    sin_add_two_pi, sin_add_two_pi]

/-- Every member of the family is a knot in the cover. -/
lemma isCoverLink_eightFamily (u : ℝ) :
    IsCoverLink (n := 1) (fun _ t => eightFamily (u, t)) fun _ _ => ((2 * π, 0) : ℝ × ℂ) := by
  refine ⟨fun _ => contDiff_eightFamily.comp (contDiff_const.prodMk contDiff_id),
    fun _ => contDiff_const, fun _ t => ?_, fun _ _ => rfl, fun i j s t h => ?_, fun _ t => ?_⟩
  · simp only [eightFamily, eightComplex, angleShift, turnedValue, eightPoint_add_one, mul_add,
      mul_one, cos_add_two_pi]
  · refine ⟨Subsingleton.elim i j, ?_⟩
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    have hp : eightPoint s = eightPoint t := Complex.equivRealProdCLM.symm.injective h₂
    simp only [eightPoint, Prod.mk.injEq, sin_two_mul] at hp
    have hs : sin (2 * π * s) = sin (2 * π * t) := by linarith [hp.1]
    have hc : cos (2 * π * s) = cos (2 * π * t) := by
      rcases eq_or_ne (sin (2 * π * s)) 0 with h0 | h0
      · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h₁
        simp only [eightFamily, angleShift_eq_zero h0, angleShift_eq_zero (hs ▸ h0)] at hm
        have hd : (cos (2 * π * s) - cos (2 * π * t)) / 4 = m := by
          refine mul_left_cancel₀ (mul_ne_zero two_ne_zero pi_ne_zero) ?_
          linarith
        have hb := abs_le.1 (show |(m : ℝ)| ≤ 1 / 2 by
          rw [← hd, abs_le]
          constructor <;> linarith [neg_one_le_cos (2 * π * s), cos_le_one (2 * π * s),
            neg_one_le_cos (2 * π * t), cos_le_one (2 * π * t)])
        have hm0 : m = 0 := by
          rcases lt_trichotomy m 0 with h' | h' | h'
          · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h'
            linarith [hb.1]
          · exact h'
          · have : (1 : ℝ) ≤ m := by exact_mod_cast h'
            linarith [hb.2]
        rw [hm0] at hd
        simpa [sub_eq_zero] using hd
      · refine mul_left_cancel₀ (mul_ne_zero two_ne_zero h0) ?_
        rw [hp.2, hs]
    obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj hc.symm hs.symm)
    exact ⟨n, by nlinarith [pi_pos, hn]⟩
  · rw [LinearIndependent.pair_iff]
    intro a b hab
    have hX : DifferentiableAt ℝ (fun t => eightFamily (u, t)) t :=
      (contDiff_eightFamily.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t
    have hz : HasDerivAt (fun t => eightComplex t) _ t :=
      (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_eightPoint t)
    have h2 := congrArg Prod.snd hab
    have hd : (deriv (fun t => eightFamily (u, t)) t).2 = _ :=
      ((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt t hX.hasDerivAt).unique hz
    simp only [Prod.snd_add, Prod.smul_snd, hd, smul_zero, add_zero] at h2
    have ha : a = 0 := by
      by_contra ha
      have h0 := (smul_eq_zero.1 h2).resolve_left ha
      simp only [ContinuousLinearEquiv.coe_coe, map_eq_zero_iff _
        Complex.equivRealProdCLM.symm.injective, Prod.mk_eq_zero] at h0
      simp [pi_ne_zero] at h0
      rw [cos_two_mul, h0.1] at h0
      norm_num at h0
    subst ha
    have h1 := congrArg Prod.fst hab
    simp [pi_ne_zero] at h1
    exact ⟨rfl, h1⟩

/-- The family as a smooth family of framed knots in the solid torus. -/
lemma isSmoothFamily_eightFamily :
    FramedLink.IsSmoothFamily fun (_ : Fin 1) p => coverPoint (eightFamily p) (2 * π, 0) :=
  ⟨fun _ => contMDiff_coverPoint contDiff_eightFamily contDiff_const,
    fun s => (isCoverLink_eightFamily s).isFramedLinkBand⟩

/-- The family stays over the disc. -/
lemma eightFamily_mem (p : ℝ × ℝ) : cover (eightFamily p) ∈ space := by
  simpa [mem_space, cover, eightFamily, eightComplex] using eightPoint_mem p.2

/-- The framed points of a figure eight. -/
lemma support_eightKnot {c : ℝ} (hc : |c| ≤ 1 / 4) (hc' : 1 / 8 < |c|) :
    (eightKnot c hc hc').support =
      range fun t => (⟨eightBand c hc (t, 0), ((0, 1) : (ℝ × ℝ) × ℝ)⟩ :
        TangentBundle discModel (twicePuncturedDisc × openUnitInterval)) := by
  have h : ∀ t, bandLongitude discModel (eightBand c hc) 0 t =
      ⟨eightBand c hc (t, 0), ((0, 1) : (ℝ × ℝ) × ℝ)⟩ := fun t =>
    Bundle.TotalSpace.ext rfl (heq_of_eq (mfderiv_eightBand_vertical c hc t))
  ext x
  simp only [FramedLink.support, eightKnot, IsSmoothBand.longitudes, mem_iUnion, mem_range, h,
    exists_const]

/-- The point in the product of a point of a figure eight with a number of turns. -/
lemma tangentMap_val_shearMap_fibreMap (e : ℤ × ℤ) {c : ℝ} (hc : |c| ≤ 1 / 4) (t : ℝ) {a : ℝ}
    (ha : Circle.exp a = twist e (eightComplex t)) :
    tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) Subtype.val
        (tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (shearMap e)
          (tangentMap discModel ((𝓡 1).prod 𝓘(ℝ, ℂ)) fibreMap
            ⟨eightBand c hc (t, 0), ((0, 1) : (ℝ × ℝ) × ℝ)⟩)) =
      coverPoint (2 * π * (1 / 2 + c * cos (2 * π * t)) + a, eightComplex t) (2 * π, 0) := by
  have hp : fibreCoord (discToSpace (eightBand c hc (t, 0))) =
      (2 * π * (1 / 2 + c * cos (2 * π * t)), eightComplex t) := by
    rw [fibreCoord_apply]
    simp [discToSpace, eightBand, eightHeight, eightComplex]
  exact tangentMap_shearMap e
    (y := (2 * π * (1 / 2 + c * cos (2 * π * t)), eightComplex t))
    (by simpa [mem_space, cover, eightComplex] using eightPoint_mem t) ha
    ((tangentMap_fibreMap _ 1).trans (by rw [hp, mul_one]))

/-- The figure eights in the product, with no turns and with one turn about each puncture, are
isotopic. -/
theorem isIsotopic_figureEight :
    ((figureEight.map contMDiff_fibreMap fibreMap_injective
        isOrientationPreserving_fibreMap.injective_mfderiv).map (contMDiff_shearMap 0)
        (shearMap_injective 0) (isOrientationPreserving_shearMap 0).injective_mfderiv).IsIsotopic
      ((figureEightBar.map contMDiff_fibreMap fibreMap_injective
        isOrientationPreserving_fibreMap.injective_mfderiv).map (contMDiff_shearMap (1, 1))
        (shearMap_injective (1, 1))
        (isOrientationPreserving_shearMap (1, 1)).injective_mfderiv) := by
  have : Nonempty space := ⟨⟨_, eightFamily_mem 0⟩⟩
  refine FramedLink.isIsotopic_of_family_in_range contMDiff_subtype_val Subtype.val_injective
    (ManifoldOrientation.bijective_differential_val space) isSmoothFamily_eightFamily
    (fun _ p => ⟨⟨_, eightFamily_mem p⟩, rfl⟩) ?_ ?_
  · simp only [FramedLink.support_map, figureEight, support_eightKnot, ← range_comp]
    show _ = ⋃ _ : Fin 1, range fun t => coverPoint (eightFamily (0, t)) (2 * π, 0)
    rw [iUnion_const]
    refine congrArg range (funext fun t => ?_)
    refine (tangentMap_val_shearMap_fibreMap 0 (by norm_num) t (a := 0)
      (by simp [twist_zero])).trans ?_
    simp [eightFamily]
  · simp only [FramedLink.support_map, figureEightBar, support_eightKnot, ← range_comp]
    show _ = ⋃ _ : Fin 1, range fun t => coverPoint (eightFamily (1, t)) (2 * π, 0)
    rw [iUnion_const]
    refine congrArg range (funext fun t => ?_)
    refine (tangentMap_val_shearMap_fibreMap (1, 1) (by norm_num) t
      (exp_angleShift t)).trans ?_
    simp only [eightFamily, one_mul]
    congr 2
    ring

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The thickened disc in the product with a number of turns about each puncture. -/
def sectionHom (e : ℤ × ℤ) :
    SkeinAlgebra TwicePuncturedDisc.orientation R A →ₗ[R] SkeinModule orientation R A :=
  (SkeinModule.map R A (contMDiff_shearMap e) (shearMap_injective e)
    (isOrientationPreserving_shearMap e)).comp
    (SkeinModule.map R A contMDiff_fibreMap fibreMap_injective isOrientationPreserving_fibreMap)

/-- Shears add to the numbers of turns of a section. -/
lemma map_sectionHom (e f : ℤ × ℤ) (x : SkeinAlgebra TwicePuncturedDisc.orientation R A) :
    SkeinModule.map R A (contMDiff_shearMap e) (shearMap_injective e)
      (isOrientationPreserving_shearMap e) (sectionHom R A f x) = sectionHom R A (e + f) x := by
  exact SkeinModule.map_map_apply (hfo := isOrientationPreserving_shearMap f)
    (hko := isOrientationPreserving_shearMap (e + f))
    (funext fun y => (shearMap_shearMap e f y).symm) ..

/-- A section carries a framed link to its image. -/
lemma sectionHom_mk (e : ℤ × ℤ)
    (L : FramedLink discModel (twicePuncturedDisc × openUnitInterval)) :
    sectionHom R A e (SkeinAlgebra.mk _ R A L) =
      SkeinModule.mk orientation R A ((L.map contMDiff_fibreMap fibreMap_injective
        isOrientationPreserving_fibreMap.injective_mfderiv).map (contMDiff_shearMap e)
          (shearMap_injective e) (isOrientationPreserving_shearMap e).injective_mfderiv) := by
  show SkeinModule.map R A (contMDiff_shearMap e) (shearMap_injective e)
    (isOrientationPreserving_shearMap e) (SkeinModule.map R A contMDiff_fibreMap
      fibreMap_injective isOrientationPreserving_fibreMap (SkeinModule.mk _ R A L)) = _
  rw [SkeinModule.map_mk, SkeinModule.map_mk]

/-- The inner loops and the outer loop of consecutive numbers of turns satisfy a relation. -/
theorem sectionHom_relation (e : ℤ × ℤ) :
    (A : R) • sectionHom R A e (SkeinAlgebra.mk _ R A loopLeft.flatLift *
        SkeinAlgebra.mk _ R A loopRight.flatLift) +
      (↑A⁻¹ : R) • sectionHom R A e (SkeinAlgebra.mk _ R A loopOuter.flatLift) =
    (↑A⁻¹ : R) • sectionHom R A (e + (1, 1)) (SkeinAlgebra.mk _ R A loopLeft.flatLift *
        SkeinAlgebra.mk _ R A loopRight.flatLift) +
      (A : R) • sectionHom R A (e + (1, 1)) (SkeinAlgebra.mk _ R A loopOuter.flatLift) := by
  have h : sectionHom R A 0 (SkeinAlgebra.mk _ R A figureEight) =
      sectionHom R A (1, 1) (SkeinAlgebra.mk _ R A figureEightBar) := by
    rw [sectionHom_mk, sectionHom_mk]
    exact SkeinModule.mk_eq_mk_of_isIsotopic isIsotopic_figureEight
  have h' := congrArg (SkeinModule.map R A (contMDiff_shearMap e) (shearMap_injective e)
    (isOrientationPreserving_shearMap e)) h
  rwa [map_sectionHom, map_sectionHom, add_zero, mk_figureEight, mk_figureEightBar, map_add,
    map_add, map_smul, map_smul, map_smul, map_smul] at h'

end Canon.Skein.PantsCircle

end

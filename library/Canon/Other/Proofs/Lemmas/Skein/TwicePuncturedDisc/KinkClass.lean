import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.CollarLoops
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.FigureEightResolution
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.StackIsotopy

/-!
# The plumbed resolutions

The two plumbings of the punctured torus take the stack of its axes to the stack of the two inner
loops and the two smoothings of their crossing to a figure eight and to a circle with one twist.
Hence such a circle has the class `-A^{∓3}` times that of the outer loop.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set Function

namespace Canon.Skein.TwicePuncturedDisc

open Skein.Torus

/-- The vertically framed circle of radius `3` is isotopic to the outer loop. -/
theorem isIsotopic_roundVertical
    (h : IsDiscSpaceLink (n := 1) (fun _ => roundPoint) fun _ => roundFrame (fun _ =>
        0) fun _ => 1) :
    h.link.IsIsotopic loopOuter.flatLift := by
  have hl : ∀ v ∈ Icc (0 : ℝ) 1, IsDiscSpaceLink (n := 1)
      (fun _ t => (circlePoint 0 (3 + v / 2) t, (1 / 2 : ℝ))) fun _ _ =>
          ((0 : ℝ × ℝ), (1 : ℝ)) := by
    intro v hv
    refine ⟨fun _ => ?_, fun _ => contDiff_const, fun _ t => ⟨mem_twicePuncturedDisc.2 ⟨?_, ?_, ?_⟩,
      by norm_num⟩, fun _ t => ?_, fun _ _ => rfl, fun i j s t hst => ⟨Subsingleton.elim i j, ?_⟩,
      fun _ t => ?_⟩
    · unfold circlePoint; fun_prop
    · simp only [circlePoint, zero_add, mul_pow]
      nlinarith [sin_sq_add_cos_sq (2 * π * t), hv.1, hv.2]
    iterate 2
      intro h
      have : ((circlePoint 0 (3 + v / 2) t).1) ^ 2 + ((circlePoint 0 (3 + v / 2) t).2) ^ 2 = 4 := by
        rw [show circlePoint 0 (3 + v / 2) t = _ from h]; norm_num
      simp only [circlePoint, zero_add, mul_pow] at this
      nlinarith [sin_sq_add_cos_sq (2 * π * t), hv.1, hv.2]
    · simp only [circlePoint, sin_two_pi_mul_add_one, cos_two_pi_mul_add_one]
    · simp only [circlePoint, zero_add, Prod.mk.injEq, and_true] at hst
      have h0 : 3 + v / 2 ≠ 0 := by linarith [hv.1]
      exact exists_int_of_cos_sin (mul_left_cancel₀ h0 hst.1) (mul_left_cancel₀ h0 hst.2)
    · have hd : HasDerivAt (fun t => (circlePoint 0 (3 + v / 2) t, (1 / 2 : ℝ))) _ t :=
        (hasDerivAt_circlePoint 0 (3 + v / 2) t).prodMk (hasDerivAt_const t _)
      rw [hd.deriv]
      refine independent_of_cross (fun h0 => ?_) (.inr ⟨rfl, one_ne_zero⟩)
      simp only [Prod.mk_eq_zero, mul_eq_zero, neg_eq_zero, two_pi_pos.ne', or_false,
        show 3 + v / 2 ≠ 0 by linarith [hv.1], false_or] at h0
      have := sin_sq_add_cos_sq (2 * π * t)
      rw [h0.1, h0.2] at this
      norm_num at this
  have h' := hl 1 (by simp)
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
    (smoothTransition.contDiff : ContDiff ℝ ∞ _).comp contDiff_fst
  have hW : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (circlePoint 0 (3 + smoothTransition p.1 / 2) p.2, (1 / 2 : ℝ)) := by
    unfold circlePoint; fun_prop
  refine .trans _ h'.link _ (h.isIsotopic h'
    (fun _ p => (circlePoint 0 (3 + smoothTransition p.1 / 2) p.2, (1 / 2 : ℝ)))
    (fun _ _ => ((0 : ℝ × ℝ), (1 : ℝ))) (fun _ => hW) (fun _ => contDiff_const) (fun u _ => ?_)
    (fun _ t => ?_) fun _
        t => by simp [smoothTransition.one]) (FramedLink.isIsotopic_of_support_eq ?_)
  · simp only []
    exact hl _ (smoothTransition_mem u)
  · simp [smoothTransition.zero, circlePoint, roundPoint, roundFrame, Prod.mk_zero_zero]
  rw [IsDiscSpaceLink.support_link]
  simp only [spaceFramed_vertical (h'.mem 0 _), FramedLink.support, SimpleClosedCurve.flatLift,
    iUnion_const]
  refine congrArg range (funext fun t => ?_)
  rw [flatBand_eq]
  norm_num [loopOuter, circleCurve]
  rfl

/-- The two orders of the axes and their two plumbings. -/
lemma exists_plumbed_resolution {a q : ℝ} (ha : a ^ 2 = 1 / 100) (hq : q ^ 2 = 1 / 16)
    (haq : a * q < 0) {S : FramedLink torusModel (punctured × openUnitInterval)}
    (hS : S.IsIsotopic (puncturedLink (1 / 2) (by norm_num) (isAngleLink_pushedAxes hq)
      fun i t => crossing_mem_punctured t i)) {c : ℝ} (hac : c = -5 / 2 * a) (hc : |c| ≤ 1 / 4)
    (hc' : 1 / 8 < |c|) (hσ : -10 * a ≠ 0) :
    ∃ (Φ : punctured × openUnitInterval → twicePuncturedDisc × openUnitInterval)
      (hΦ : ContMDiff torusModel discModel ∞ Φ) (hΦinj : Injective Φ)
      (hΦo : IsOrientationPreserving (thickeningOrientation puncturedOrientation)
        (thickeningOrientation orientation) Φ),
      (S.map hΦ hΦinj hΦo.injective_mfderiv).IsIsotopic
        (loopLeft.flatLift.stack loopRight.flatLift) ∧
      (x₃.flatLift.map hΦ hΦinj hΦo.injective_mfderiv).IsIsotopic
        (isDiscSpaceLink_twistedCircle hσ).link ∧
      (otherResolution.flatLift.map hΦ hΦinj hΦo.injective_mfderiv).IsIsotopic
        (eightKnot c hc hc') := by
  obtain ⟨d, hd, Φ, hΦ, hΦinj, hΦo, hiso⟩ := exists_plumbing ha
  refine ⟨Φ, hΦ, hΦinj, hΦo, ?_, ?_, ?_⟩
  · have h0 := isDiscSpaceLink_oval (u := 0) ha hd hq haq (by simp)
    have h : IsDiscSpaceLink
        (fun i t => plumbAngle a d ((![fun t => (2 * π * t, 0), fun t => (0, 2 * π * t)] :
            Fin 2 → ℝ → ℝ × ℝ) i t,
                (![fun _ => 1 / 2 + q, fun _ => 1 / 2 - q] : Fin 2 → ℝ → ℝ) i t))
        fun i t => (1 / 2 * d) • plumbNormalAngle a
          ((![fun t => (2 * π * t, 0), fun t => (0, 2 * π * t)] : Fin 2 → ℝ → ℝ × ℝ) i t) := by
      have e1 := fun i t => (plumbAngle_pushedAxes a d q i t).1
      have e2 := fun i t => (plumbAngle_pushedAxes a d q i t).2
      simpa only [e1, e2] using h0
    exact .trans _ _ _ (hS.map hΦ hΦinj hΦo.injective_mfderiv) (.trans _ _ _
      (hiso 2 _ _ (1 / 2) (by norm_num) (isAngleLink_pushedAxes hq)
        (fun i t => crossing_mem_punctured t i) pushedAxes_mem_plumbCore h)
      (isIsotopic_stack ha hd hq haq h))
  · have h0 := isDiscSpaceLink_kinkTurn (v := 0) ha hd.1 (by simp)
    have h : IsDiscSpaceLink (n := 1) (fun _ t => plumbAngle a d (slidDiagonal 1 (1 / 3) t, 1 / 2))
        fun _ t => ((1 : ℝ) * d) • plumbNormalAngle a (slidDiagonal 1 (1 / 3) t) := by
      have e1 := fun t => (plumbAngle_slid_one a d t).1
      have e2 := fun t => (plumbAngle_slid_one a d t).2
      simp only [e1, e2]
      simpa only [sub_zero, one_mul, zero_smul, add_zero] using h0
    exact .trans _ _ _ ((isIsotopic_slidDiagonal 1 (d := 1) (by simp) (.inl rfl) (u := 1 / 3)
        (by norm_num)).map hΦ hΦinj hΦo.injective_mfderiv) (.trans _ _ _
      (hiso 1 _ _ 1 one_ne_zero (isAngleLink_slidDiagonal (.inl rfl) (by norm_num))
        (fun _ t => slidDiagonal_mem_punctured (.inl rfl) (by norm_num) t)
        (fun _ t => slidDiagonal_mem_plumbCore (.inl rfl) t) h)
      (isIsotopic_twisted ha hd.1 rfl h _))
  · have h0 := isDiscSpaceLink_eightTurn (v := 0) ha hd.1.ne' (by simp)
    have h : IsDiscSpaceLink (n := 1)
        (fun _ t => plumbAngle a d (slidDiagonal (-1) (1 / 3) t, 1 / 2))
        fun _ t => ((1 : ℝ) * d) • plumbNormalAngle a (slidDiagonal (-1) (1 / 3) t) := by
      have e1 := fun t => (plumbAngle_slid_neg_one a d t).1
      have e2 := fun t => (plumbAngle_slid_neg_one a d t).2
      simp only [e1, e2]
      simpa only [sub_zero, one_mul, zero_smul, add_zero] using h0
    exact .trans _ _ _ ((isIsotopic_slidDiagonal (-1) (d := -1) (by simp) (.inr rfl) (u := 1 / 3)
        (by norm_num)).map hΦ hΦinj hΦo.injective_mfderiv) (.trans _ _ _
      (hiso 1 _ _ 1 one_ne_zero (isAngleLink_slidDiagonal (.inr rfl) (by norm_num))
        (fun _ t => slidDiagonal_mem_punctured (.inr rfl) (by norm_num) t)
        (fun _ t => slidDiagonal_mem_plumbCore (.inr rfl) t) h)
      (isIsotopic_eight ha hd.1.ne' hac hc hc' h))

/-- The first plumbing: longitude above the meridian. -/
theorem exists_plumbed_upper :
    ∃ (Φ : punctured × openUnitInterval → twicePuncturedDisc × openUnitInterval)
      (hΦ : ContMDiff torusModel discModel ∞ Φ) (hΦinj : Injective Φ)
      (hΦo : IsOrientationPreserving (thickeningOrientation puncturedOrientation)
        (thickeningOrientation orientation) Φ),
      ((x₁.flatLift.stack x₂.flatLift).map hΦ hΦinj hΦo.injective_mfderiv).IsIsotopic
        (loopLeft.flatLift.stack loopRight.flatLift) ∧
      (x₃.flatLift.map hΦ hΦinj hΦo.injective_mfderiv).IsIsotopic
        (isDiscSpaceLink_twistedCircle (σ := 1) one_ne_zero).link ∧
      (otherResolution.flatLift.map hΦ hΦinj hΦo.injective_mfderiv).IsIsotopic figureEight := by
  obtain ⟨Φ, hΦ, hinj, ho, h1, h2, h3⟩ := exists_plumbed_resolution (a := -1 / 10) (q := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) isIsotopic_pushedAxes_upper (c := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨Φ, hΦ, hinj, ho, h1, ?_, h3⟩
  convert h2 using 5 <;> norm_num

/-- The second plumbing: meridian above the longitude. -/
theorem exists_plumbed_lower :
    ∃ (Φ : punctured × openUnitInterval → twicePuncturedDisc × openUnitInterval)
      (hΦ : ContMDiff torusModel discModel ∞ Φ) (hΦinj : Injective Φ)
      (hΦo : IsOrientationPreserving (thickeningOrientation puncturedOrientation)
        (thickeningOrientation orientation) Φ),
      ((x₂.flatLift.stack x₁.flatLift).map hΦ hΦinj hΦo.injective_mfderiv).IsIsotopic
        (loopLeft.flatLift.stack loopRight.flatLift) ∧
      (x₃.flatLift.map hΦ hΦinj hΦo.injective_mfderiv).IsIsotopic
        (isDiscSpaceLink_twistedCircle (σ := -1) (by norm_num)).link ∧
      (otherResolution.flatLift.map hΦ hΦinj hΦo.injective_mfderiv).IsIsotopic figureEightBar := by
  obtain ⟨Φ, hΦ, hinj, ho, h1, h2, h3⟩ := exists_plumbed_resolution (a := 1 / 10) (q := -(1 / 4))
    (by norm_num) (by norm_num) (by norm_num) isIsotopic_pushedAxes_lower (c := -1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨Φ, hΦ, hinj, ho, h1, ?_, h3⟩
  convert h2 using 5 <;> norm_num

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The circle with a positive twist is `-A⁻³` times the outer loop. -/
theorem mk_twistedCircle_one :
    SkeinAlgebra.mk orientation R A (isDiscSpaceLink_twistedCircle (σ := 1) one_ne_zero).link =
      -(↑A⁻¹ : R) ^ 3 • SkeinAlgebra.mk orientation R A loopOuter.flatLift := by
  obtain ⟨Φ, hΦ, hinj, ho, h1, h2, h3⟩ := exists_plumbed_upper
  have h := congrArg (SkeinModule.map R A hΦ hinj ho) (x₁_mul_x₂ (R := R) A)
  rw [SkeinAlgebra.mk_mul_mk] at h
  have h' : SkeinAlgebra.mk orientation R A (loopLeft.flatLift.stack loopRight.flatLift) =
      (A : R) • SkeinAlgebra.mk orientation R A
          (isDiscSpaceLink_twistedCircle (σ := 1) one_ne_zero).link +
        (↑A⁻¹ : R) • SkeinAlgebra.mk orientation R A figureEight := by
    refine ((SkeinModule.mk_eq_mk_of_isIsotopic h1).symm.trans
      ((SkeinModule.map_mk ..).symm.trans h)).trans ?_
    refine (map_add _ _ _).trans ?_
    refine congrArg₂ (· + ·) ((map_smul _ _ _).trans (congrArg _ ?_))
      ((map_smul _ _ _).trans (congrArg _ ?_))
    · exact (SkeinModule.map_mk ..).trans (SkeinModule.mk_eq_mk_of_isIsotopic h2)
    · exact (SkeinModule.map_mk ..).trans (SkeinModule.mk_eq_mk_of_isIsotopic h3)
  rw [mk_figureEight, SkeinAlgebra.mk_mul_mk, smul_add, smul_smul, smul_smul, Units.inv_mul,
    one_smul, add_left_comm, left_eq_add] at h'
  have h'' := congrArg ((↑A⁻¹ : R) • ·) h'
  simp only [smul_add, smul_smul, Units.inv_mul, one_smul, smul_zero] at h''
  rw [eq_neg_of_add_eq_zero_left h'', neg_smul]
  congr 2
  ring

/-- The circle with a negative twist is `-A³` times the outer loop. -/
theorem mk_twistedCircle_neg_one :
    SkeinAlgebra.mk orientation R A
        (isDiscSpaceLink_twistedCircle (σ := -1) (by norm_num)).link =
      -(A : R) ^ 3 • SkeinAlgebra.mk orientation R A loopOuter.flatLift := by
  obtain ⟨Φ, hΦ, hinj, ho, h1, h2, h3⟩ := exists_plumbed_lower
  have h := congrArg (SkeinModule.map R A hΦ hinj ho) (x₂_mul_x₁ (R := R) A)
  simp only [puncturedClass] at h
  rw [SkeinAlgebra.mk_mul_mk] at h
  have h' : SkeinAlgebra.mk orientation R A (loopLeft.flatLift.stack loopRight.flatLift) =
      (A : R) • SkeinAlgebra.mk orientation R A figureEightBar +
        (↑A⁻¹ : R) • SkeinAlgebra.mk orientation R A
          (isDiscSpaceLink_twistedCircle (σ := -1) (by norm_num)).link := by
    refine ((SkeinModule.mk_eq_mk_of_isIsotopic h1).symm.trans
      ((SkeinModule.map_mk ..).symm.trans h)).trans ?_
    refine (map_add _ _ _).trans ?_
    refine congrArg₂ (· + ·) ((map_smul _ _ _).trans (congrArg _ ?_))
      ((map_smul _ _ _).trans (congrArg _ ?_))
    · exact (SkeinModule.map_mk ..).trans (SkeinModule.mk_eq_mk_of_isIsotopic h3)
    · exact (SkeinModule.map_mk ..).trans (SkeinModule.mk_eq_mk_of_isIsotopic h2)
  rw [mk_figureEightBar, SkeinAlgebra.mk_mul_mk, smul_add, smul_smul, smul_smul, Units.mul_inv,
    one_smul, add_assoc, left_eq_add] at h'
  have h'' := congrArg ((A : R) • ·) h'
  simp only [smul_add, smul_smul, Units.mul_inv, one_smul, smul_zero] at h''
  rw [eq_neg_of_add_eq_zero_right h'', neg_smul]
  congr 2
  ring

end Canon.Skein.TwicePuncturedDisc

end

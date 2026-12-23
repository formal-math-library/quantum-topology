import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveMap
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.BandClass
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SkeinAction
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.TrimmedChart
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedCrossing
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedSlopes

/-!
# Twists along the longitude of an embedded punctured torus

The standard band about the longitude of the punctured torus carries the meridian, by `n` turns,
to a curve isotopic to the line of slope `(n, 1)`. So for an embedding of the punctured torus in a
surface the twist along any positive band about the image of the longitude fixes the class of that
image and carries the class of the image of the meridian to that of the image of this line.  The quarter
turn gives the same for the meridian.

## Main results

* `Skein.Torus.inducedMap_twist`
* `Skein.Torus.inducedMap_twist_meridian`: the same for the meridian, by the quarter turn.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Filter Function Canon.Skein.Plumbing

namespace Canon.Skein.Torus

/-- The turns of the meridian under the twist along the longitude, a lift of degree one. -/
private def meridianStep (t : ℝ) : ℝ := round t + Band.step (2 * (t - round t))

private lemma step_of_le {s : ℝ} (hs : s ≤ -(1 / 2)) : Band.step s = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

private lemma step_of_ge {s : ℝ} (hs : 1 / 2 ≤ s) : Band.step s = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- On every window about an integer the step is read from that integer. -/
private lemma meridianStep_eq {t : ℝ} {m : ℤ} (h : |t - m| < 3 / 4) :
    meridianStep t = m + Band.step (2 * (t - m)) := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 h
  obtain ⟨r₁, r₂⟩ := abs_le.1 (abs_sub_round t)
  rcases lt_trichotomy (round t) m with hr | hr | hr
  · have h' : (round t : ℝ) + 1 ≤ m := by exact_mod_cast Int.add_one_le_iff.2 hr
    have h'' : (m : ℝ) < round t + 2 := by linarith
    have h3 : m = round t + 1 := by
      have : m < round t + 2 := by exact_mod_cast h''
      omega
    subst h3
    push_cast at h₁ h₂ ⊢
    rw [meridianStep, step_of_ge (by linarith), step_of_le (by linarith)]
    ring
  · rw [meridianStep, hr]
  · have h' : (m : ℝ) + 1 ≤ round t := by exact_mod_cast Int.add_one_le_iff.2 hr
    have h'' : (round t : ℝ) < m + 2 := by linarith
    have h3 : round t = m + 1 := by
      have : round t < m + 2 := by exact_mod_cast h''
      omega
    rw [meridianStep, h3]
    push_cast at h₁ h₂ ⊢
    rw [h3] at r₁ r₂
    push_cast at r₁ r₂
    rw [step_of_ge (s := 2 * (t - m)) (by linarith),
      step_of_le (s := 2 * (t - ((m : ℝ) + 1))) (by linarith)]
    ring

private lemma contDiff_meridianStep : ContDiff ℝ ∞ meridianStep := contDiff_iff_contDiffAt.2
    fun t => by
  refine (contDiffAt_const.add (Band.contDiff_step.contDiffAt.comp t
    (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)))).congr_of_eventuallyEq
    (f := fun u : ℝ => (round t : ℝ) + Band.step (2 * (u - round t))) ?_
  have h : |t - round t| < 3 / 4 := (abs_sub_round t).trans_lt (by norm_num)
  filter_upwards [(continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt.eventually
    (gt_mem_nhds h)] with u hu
  exact meridianStep_eq hu

private lemma meridianStep_add_one (t : ℝ) : meridianStep (t + 1) = meridianStep t + 1 := by
  rw [meridianStep, meridianStep, round_add_one]
  push_cast
  ring_nf

private lemma meridianStep_half_add (m : ℤ) : meridianStep (1 / 2 + m) = 1 + m := by
  rw [meridianStep_eq (m := m) (by norm_num [abs_of_nonneg]), step_of_ge (by linarith)]
  ring

/-- Between the turns of the twisted meridian and those of the line the value at a half integer
stays fixed. -/
private def mixStep (τ t : ℝ) : ℝ :=
  (1 - smoothTransition τ) * meridianStep t + smoothTransition τ * (t + 1 / 2)

private lemma contDiff_mixStep : ContDiff ℝ ∞ fun p : ℝ × ℝ => mixStep p.1 p.2 :=
  ((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).mul
    (contDiff_meridianStep.comp contDiff_snd)).add
    ((smoothTransition.contDiff.comp contDiff_fst).mul (contDiff_snd.add contDiff_const))

private lemma mixStep_add_one (τ t : ℝ) : mixStep τ (t + 1) = mixStep τ t + 1 := by
  rw [mixStep, mixStep, meridianStep_add_one]
  ring

/-- The angles of the interpolated meridian. -/
private def meridianAngles (n : ℤ) (τ t : ℝ) : ℝ × ℝ := (2 * π * n * mixStep τ t, 2 * π * t)

private lemma meridianAngles_mem (n : ℤ) (τ t : ℝ) :
    angleMap 1 (meridianAngles n τ t) ∈ punctured := by
  refine angleMap_mem_punctured fun a b ha hb => ?_
  have ht : t = 1 / 2 + b := by
    refine mul_left_cancel₀ (two_pi_pos.ne') ?_
    change 2 * π * t = π + b * (2 * π) at hb
    linear_combination hb
  have hm : mixStep τ t = 1 + b := by
    rw [mixStep, ht, meridianStep_half_add]
    ring
  change 2 * π * n * mixStep τ t = π + a * (2 * π) at ha
  rw [hm] at ha
  refine pi_add_mul_two_pi_ne_zero (a - n * (1 + b)) ?_
  push_cast
  linear_combination -ha

/-- The interpolated meridian. -/
private def twistedMeridian (n : ℤ) (τ : ℝ) :
    SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured :=
  restrictToPunctured
    { toFun := fun t => angleMap 1 (meridianAngles n τ t)
      contMDiff_toFun := (contMDiff_angleMap 1).comp
        ((contDiff_const.mul (contDiff_mixStep.comp (contDiff_const.prodMk contDiff_id))).prodMk
          (contDiff_const.mul contDiff_id)).contMDiff
      periodic := fun t => by
        show angleMap 1 (meridianAngles n τ (t + 1)) = _
        rw [angleMap_one_eq_iff]
        exact ⟨⟨n, by simp only [meridianAngles, mixStep_add_one]; ring⟩,
          1, by simp only [meridianAngles]; push_cast; ring⟩
      injective_mod := fun s t h => by
        obtain ⟨-, m, hm⟩ := angleMap_one_eq_iff.1 h
        change 2 * π * s = 2 * π * t + m * (2 * π) at hm
        refine ⟨-m, mul_left_cancel₀ two_pi_pos.ne' ?_⟩
        push_cast
        linear_combination -hm
      immersion := fun t => by
        refine mfderiv_ne_zero_of_deriv ((contMDiff_angleMap 1).comp
          ((contDiff_const.mul (contDiff_mixStep.comp (contDiff_const.prodMk contDiff_id))).prodMk
            (contDiff_const.mul contDiff_id)).contMDiff) (Or.inr ?_)
        have hd : HasDerivAt (fun s : ℝ => Complex.exp ((2 * π * s : ℝ) * Complex.I))
            (Complex.exp ((2 * π * t : ℝ) * Complex.I) * ((2 * π : ℝ) * Complex.I)) t := by
          have h := (((hasDerivAt_id' t).const_mul (2 * π)).ofReal_comp.mul_const Complex.I).cexp
          simpa using h
        have he : (fun s => ((angleMap 1 (meridianAngles n τ s)).2 : ℂ)) =
            fun s : ℝ => Complex.exp ((2 * π * s : ℝ) * Complex.I) := funext fun s => by
          simp [angleMap, meridianAngles]
        show deriv (fun s => ((angleMap 1 (meridianAngles n τ s)).2 : ℂ)) t ≠ 0
        rw [he, hd.deriv]
        exact mul_ne_zero (Complex.exp_ne_zero _)
          (mul_ne_zero (Complex.ofReal_ne_zero.2 two_pi_pos.ne') Complex.I_ne_zero) }
    fun t => meridianAngles_mem n τ t

private lemma coe_twistedMeridian (n : ℤ) (τ t : ℝ) :
    (twistedMeridian n τ t : Torus) = angleMap 1 (meridianAngles n τ t) := rfl

/-- The twisted meridian has the class of the slope `(n, 1)`. -/
private lemma puncturedClass_twistedMeridian {R : Type*} [CommRing R] (A : Rˣ) (n : ℤ) :
    puncturedClass A (twistedMeridian n 0) = slopeClass A (isCoprime_one_right (x := n)) := by
  have h : (twistedMeridian n 0).IsIsotopic (twistedMeridian n 1) := by
    refine ⟨twistedMeridian n, (ContMDiff.subtypeVal_comp_iff punctured _).1 ?_, rfl, rfl⟩
    exact (contMDiff_angleMap 1).comp (((contDiff_const.mul contDiff_mixStep).prodMk
      (contDiff_const.mul contDiff_snd)).contMDiff.comp
        (contMDiff_fst.prodMk_space contMDiff_snd))
  refine (SkeinAlgebra.mk_eq_of_isIsotopic _ R A h.flatLift).trans ?_
  refine puncturedClass_eq_slopeClass A _ _ (Circle.exp (π * n), 1) (Equiv.refl ℝ) fun t => ?_
  show angleMap 1 (meridianAngles n 1 t) = line _ n 1 t
  simp only [meridianAngles, mixStep, smoothTransition.one, sub_self, zero_mul, zero_add, one_mul]
  simp only [line, angleMap, ← Circle.exp_add]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_one, one_mul]
    congr 1
    ring
  · simp

/-! ### The band about the longitude -/

/-- The band about the longitude. -/
private def longitudeBand (q : ℝ × ℝ) : punctured :=
  toPunctured (2 * π * q.1, π * trim q.2)

private lemma longitudeBand_mem (q : ℝ × ℝ) :
    angleMap 1 (2 * π * q.1, π * trim q.2) ∈ punctured := by
  refine angleMap_mem_punctured fun _ b _ hb => ?_
  change π * trim q.2 = π + b * (2 * π) at hb
  have h : trim q.2 = 1 + 2 * b := mul_left_cancel₀ pi_ne_zero (by linear_combination hb)
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (abs_trim_lt q.2)
  have : (-1 : ℝ) < 2 * b + 1 ∧ (2 * b + 1 : ℝ) < 1 := ⟨by linarith, by linarith⟩
  have : -1 < 2 * b + 1 ∧ 2 * b + 1 < 1 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  omega

private lemma coe_longitudeBand (q : ℝ × ℝ) :
    (longitudeBand q : Torus) = angleMap 1 (2 * π * q.1, π * trim q.2) :=
  coe_toPunctured (longitudeBand_mem q)

private lemma contMDiff_longitudeBand :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞ longitudeBand :=
  contMDiff_toPunctured ((contDiff_const.mul contDiff_fst).prodMk
    (contDiff_const.mul (contDiff_trim.comp contDiff_snd))).contMDiff longitudeBand_mem

private lemma preservesOrientationAt_longitudeBand (q : ℝ × ℝ) :
    PreservesOrientationAt planeManifoldOrientation puncturedOrientation longitudeBand q := by
  have hd : HasFDerivAt (fun q : ℝ × ℝ => ((2 * π * q.1, π * trim q.2) : ℝ × ℝ))
      (((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((π * deriv trim q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
    refine (hasFDerivAt_fst.const_mul (2 * π)).prodMk ?_
    exact (((((contDiff_trim).differentiable (by simp)) q.2).hasDerivAt.comp_hasFDerivAt q
      hasFDerivAt_snd).const_mul π).congr_fderiv (smul_smul _ _ _)
  have hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      fun q : ℝ × ℝ => ((2 * π * q.1, π * trim q.2) : ℝ × ℝ) :=
    ((contDiff_const.mul contDiff_fst).prodMk
      (contDiff_const.mul (contDiff_trim.comp contDiff_snd))).contMDiff
  have hv : PreservesOrientationAt puncturedOrientation orientation
      (Subtype.val : punctured → Torus) (longitudeBand q) :=
    orientation.isOrientationPreserving_comap _ _ _ _
  refine hv.of_comp_left ?_
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (contMDiff_longitudeBand.mdifferentiableAt (by simp))
  rw [show Subtype.val ∘ longitudeBand = angleMap 1 ∘
    fun q : ℝ × ℝ => ((2 * π * q.1, π * trim q.2) : ℝ × ℝ) from funext coe_longitudeBand]
  refine PreservesOrientationAt.comp (isOrientationPreserving_angleMap _) ?_
    ((contMDiff_angleMap 1).mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
  show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) _ q).toLinearMap
    planeOrientation planeOrientation
  rw [differential, mfderiv_eq_fderiv, hd.fderiv]
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  rw [det_of_apply_fst (a := 2 * π) (by simp)]
  simpa using mul_pos two_pi_pos (mul_pos pi_pos (deriv_trim_pos q.2))

private lemma isAnnularBand_longitudeBand :
    IsAnnularBand ((𝓡 1).prod (𝓡 1)) longitudeBand where
  contMDiff := contMDiff_longitudeBand
  periodic x s := Subtype.ext <| by
    rw [coe_longitudeBand, coe_longitudeBand, angleMap_one_eq_iff]
    exact ⟨⟨1, by push_cast; ring⟩, 0, by simp⟩
  injective_mod p q h := by
    have h' := congrArg Subtype.val h
    rw [coe_longitudeBand, coe_longitudeBand, angleMap_one_eq_iff] at h'
    obtain ⟨⟨m, hm⟩, b, hb⟩ := h'
    change 2 * π * p.1 = 2 * π * q.1 + m * (2 * π) at hm
    change π * trim p.2 = π * trim q.2 + b * (2 * π) at hb
    have hb' : trim p.2 = trim q.2 + 2 * b := mul_left_cancel₀ pi_ne_zero (by linear_combination hb)
    obtain ⟨h₁, h₂⟩ := abs_lt.1 (abs_trim_lt p.2)
    obtain ⟨h₃, h₄⟩ := abs_lt.1 (abs_trim_lt q.2)
    have : (-1 : ℝ) < b ∧ (b : ℝ) < 1 := ⟨by linarith, by linarith⟩
    have : -1 < b ∧ b < 1 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    obtain rfl : b = 0 := by omega
    refine ⟨trim_injective (by simpa using hb'), -m, mul_left_cancel₀ two_pi_pos.ne' ?_⟩
    push_cast
    linear_combination -hm
  bijective_mfderiv q := (preservesOrientationAt_longitudeBand q).bijective

private lemma longitudeBand_core (t : ℝ) : longitudeBand (t, 0) = x₁ t :=
  Subtype.ext <| by rw [coe_longitudeBand, coe_x₁]; simp [trim_zero]

/-- The twist along the band moves the meridian to the twisted meridian. -/
private lemma twist_longitudeBand_x₂ (n : ℤ) (t : ℝ) :
    Band.twist longitudeBand n (x₂ t) = twistedMeridian n 0 t := by
  have h0 : mixStep 0 t = meridianStep t := by simp [mixStep]
  set t' := t - round t with ht'
  have habs : |t'| ≤ 1 / 2 := abs_sub_round t
  have hx₂ : (x₂ t : Torus) = angleMap 1 (0, 2 * π * t') := by
    rw [coe_x₂, angleMap_one_eq_iff]
    exact ⟨⟨0, by simp⟩, round t, by simp only [ht']; ring⟩
  by_cases hb : (x₂ t : punctured) ∈ range longitudeBand
  · obtain ⟨⟨x, s⟩, hxs⟩ := hb
    have hq := congrArg Subtype.val hxs
    rw [coe_longitudeBand, hx₂, angleMap_one_eq_iff] at hq
    obtain ⟨⟨a, ha⟩, b, hb⟩ := hq
    change 2 * π * x = 0 + a * (2 * π) at ha
    change π * trim s = 2 * π * t' + b * (2 * π) at hb
    have hxa : x = a := mul_left_cancel₀ two_pi_pos.ne' (by linear_combination ha)
    have hts : trim s = 2 * t' + 2 * b := mul_left_cancel₀ pi_ne_zero (by linear_combination hb)
    obtain ⟨h₁, h₂⟩ := abs_lt.1 (abs_trim_lt s)
    obtain ⟨h₃, h₄⟩ := abs_le.1 habs
    have : (-1 : ℝ) < b ∧ (b : ℝ) < 1 := ⟨by linarith, by linarith⟩
    have : -1 < b ∧ b < 1 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    obtain rfl : b = 0 := by omega
    simp only [Int.cast_zero, mul_zero, add_zero] at hts
    have hstep : Band.step s = Band.step (2 * t') := by
      rcases lt_or_ge |s| (3 / 4) with hs | hs
      · rw [← hts, trim_eq_self hs.le]
      · have hs' : 3 / 4 ≤ |trim s| := not_lt.1 fun h => absurd (abs_trim_lt_iff.1 h) (not_lt.2 hs)
        rcases le_or_gt 0 s with h0s | h0s
        · have : 0 ≤ trim s := trim_zero ▸ trim_strictMono.monotone h0s
          rw [abs_of_nonneg h0s] at hs
          rw [abs_of_nonneg this] at hs'
          rw [step_of_ge (by linarith), step_of_ge (by linarith)]
        · have : trim s < 0 := trim_zero ▸ trim_strictMono h0s
          rw [abs_of_neg h0s] at hs
          rw [abs_of_neg this] at hs'
          rw [step_of_le (by linarith), step_of_le (by linarith)]
    rw [← hxs, Band.twist_apply isAnnularBand_longitudeBand]
    refine Subtype.ext ?_
    rw [coe_twistedMeridian, Band.shear, coe_longitudeBand, angleMap_one_eq_iff, meridianAngles, h0,
      meridianStep, ← ht']
    refine ⟨⟨a - n * round t, ?_⟩, -round t, ?_⟩
    · show 2 * π * (x + n * Band.step s) = _
      rw [hxa, hstep]
      push_cast
      ring
    · show π * trim s = _
      rw [hts, ht']
      push_cast
      ring
  · have ht : |t'| = 1 / 2 := by
      refine habs.eq_of_not_lt fun h => hb ?_
      obtain ⟨s, hs⟩ := exists_trim_eq (y := 2 * t') (by
        rw [abs_mul, abs_two]; linarith)
      refine ⟨(0, s), Subtype.ext ?_⟩
      rw [coe_longitudeBand, hx₂, hs]
      congr 1
      ext <;> simp; ring
    rw [Band.twist_of_notMem hb]
    refine Subtype.ext ?_
    rw [coe_twistedMeridian, coe_x₂, angleMap_one_eq_iff, meridianAngles, h0]
    obtain ⟨k, hk⟩ : ∃ k : ℤ, meridianStep t = k := by
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 ht with h | h
      · exact ⟨round t + 1, by rw [meridianStep, ← ht', h, step_of_ge (by norm_num)]; simp⟩
      · exact ⟨round t, by rw [meridianStep, ← ht', h, step_of_le (by norm_num)]; simp⟩
    exact ⟨⟨-(n * k), by rw [hk]; push_cast; ring⟩, 0, by simp⟩

/-! ### Twists of the surface -/

/-- The core of a band is a simple closed curve. -/
theorem _root_.Canon.IsAnnularBand.exists_coreCurve {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {e : ℝ × ℝ → M}
    (he : IsAnnularBand I e) : ∃ γ : SimpleClosedCurve I M, ∀ t, γ t = e (t, 0) :=
  ⟨{ toFun := fun t => e (t, 0)
     contMDiff_toFun := he.contMDiff.comp (contDiff_id.prodMk contDiff_const).contMDiff
     periodic := fun t => he.periodic t 0
     injective_mod := fun s t h => (he.injective_mod _ _ h).2
     immersion := fun t h0 => by
       have hg : HasFDerivAt (fun u : ℝ => ((u, 0) : ℝ × ℝ))
           ((ContinuousLinearMap.id ℝ ℝ).prod 0) t :=
         (hasFDerivAt_id t).prodMk (hasFDerivAt_const 0 t)
       rw [show (fun u : ℝ => e (u, 0)) = e ∘ fun u : ℝ => ((u, 0) : ℝ × ℝ) from rfl,
         mfderiv_comp t (he.contMDiff.mdifferentiableAt (by simp))
           hg.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv] at h0
       have h1 := (he.bijective_mfderiv (t, 0)).1
         (h0.trans (ContinuousLinearMap.map_zero _).symm)
       rw [hg.fderiv] at h1
       exact one_ne_zero (show (1 : ℝ) = 0 from congrArg Prod.fst h1) }, fun _ => rfl⟩

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {o : ManifoldOrientation (𝓡 2) F} {R : Type*} [CommRing R] (A : Rˣ)

/-- For an embedding of the punctured torus in a surface, the twist by `n` turns along a positive
band about the image of the longitude fixes its class and carries that of the image of the
meridian to that of the image of the slope `(n, 1)`. -/
theorem inducedMap_twist {ι : punctured → F} (hι : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ ι)
    (hi : Injective ι) (ho : IsOrientationPreserving puncturedOrientation o ι)
    {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    (hp : IsOrientationPreserving planeManifoldOrientation o e)
    (hc : range (fun x => e (x, 0)) = ι '' x₁.range) (n : ℤ) :
    SkeinAlgebra.inducedMap R A (Band.contMDiff_twist he n) (Band.twistHomeomorph he n).injective
        (Band.isOrientationPreserving_twist o he n)
        (SkeinAlgebra.inducedMap R A hι hi ho (puncturedClass A x₁)) =
      SkeinAlgebra.inducedMap R A hι hi ho (puncturedClass A x₁) ∧
    SkeinAlgebra.inducedMap R A (Band.contMDiff_twist he n) (Band.twistHomeomorph he n).injective
        (Band.isOrientationPreserving_twist o he n)
        (SkeinAlgebra.inducedMap R A hι hi ho (puncturedClass A x₂)) =
      SkeinAlgebra.inducedMap R A hι hi ho (slopeClass A (isCoprime_one_right (x := n))) := by
  set b := longitudeBand
  have hb := isAnnularBand_longitudeBand
  have himm : ∀ p, Injective (mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 2) ι p) := fun p => (ho p).bijective.1
  have hιb : IsAnnularBand (𝓡 2) (ι ∘ b) :=
    { contMDiff := hι.comp hb.contMDiff
      periodic := fun x s => congrArg ι (hb.periodic x s)
      injective_mod := fun p q h => hb.injective_mod p q (hi h)
      bijective_mfderiv := fun q => by
        rw [mfderiv_comp q (hι.mdifferentiableAt (by simp))
          (hb.contMDiff.mdifferentiableAt (by simp))]
        exact (ho (b q)).bijective.comp (hb.bijective_mfderiv q) }
  have hιp : IsOrientationPreserving planeManifoldOrientation o (ι ∘ b) := fun q =>
    PreservesOrientationAt.comp (ho (b q)) (preservesOrientationAt_longitudeBand q)
      (hι.mdifferentiableAt (by simp)) (hb.contMDiff.mdifferentiableAt (by simp))
  -- the twists along the two bands have one class
  obtain ⟨γ, hγ⟩ := he.exists_coreCurve
  have hclass : Band.twistClass o he n = Band.twistClass o hιb n :=
    Band.twistClass_eq_of_range_eq planeOrientation finrank_euclideanSpace_fin
      (γ := γ) (γ' := x₁.map hι hi himm)
      (by rw [SimpleClosedCurve.range_map, ← hc]; exact congrArg range (funext hγ))
      he hp (fun t => (hγ t).symm) hιb hιp (fun t => congrArg ι (longitudeBand_core t)) n
  have hact : ∀ x, SkeinAlgebra.inducedMap R A (Band.contMDiff_twist he n)
      (Band.twistHomeomorph he n).injective (Band.isOrientationPreserving_twist o he n) x =
      SkeinAlgebra.inducedMap R A (Band.contMDiff_twist hιb n)
        (Band.twistHomeomorph hιb n).injective (Band.isOrientationPreserving_twist o hιb n) x :=
    fun x => congrArg (fun φ => QuantumRep.skeinAction o R A φ x) hclass
  -- the twist of the surface is that of the punctured torus
  have hnat : ∀ x, SkeinAlgebra.inducedMap R A (Band.contMDiff_twist hιb n)
      (Band.twistHomeomorph hιb n).injective (Band.isOrientationPreserving_twist o hιb n)
        (SkeinAlgebra.inducedMap R A hι hi ho x) =
      SkeinAlgebra.inducedMap R A hι hi ho (SkeinAlgebra.inducedMap R A (Band.contMDiff_twist hb n)
        (Band.twistHomeomorph hb n).injective
        (Band.isOrientationPreserving_twist puncturedOrientation hb n) x) := by
    refine SkeinAlgebra.map_map_eq _ _ _ _ _ _ _ _ _ _ _ _ (funext fun p => ?_)
    show Band.twist (ι ∘ b) n (ι p) = ι (Band.twist b n p)
    by_cases hp : p ∈ range b
    · obtain ⟨q, rfl⟩ := hp
      rw [Band.twist_apply hb]
      exact Band.twist_apply hιb n q
    · rw [Band.twist_of_notMem hp, Band.twist_of_notMem]
      rintro ⟨q, hq⟩
      exact hp ⟨q, hi hq⟩
  have hmove : ∀ α β : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured,
      Band.twist b n '' α.range = β.range →
      SkeinAlgebra.inducedMap R A (Band.contMDiff_twist hb n)
        (Band.twistHomeomorph hb n).injective
        (Band.isOrientationPreserving_twist puncturedOrientation hb n) (puncturedClass A α) =
      puncturedClass A β :=
    fun α β h => SkeinAlgebra.map_mk_flatLift_of_range_eq A _ _ _ α β h
  constructor
  · rw [hact, hnat, hmove x₁ x₁]
    rw [SimpleClosedCurve.range, ← range_comp]
    have hfix : ∀ t, Band.twist b n (x₁ t) = b (t + n * Band.step 0, 0) := fun t => by
      rw [← longitudeBand_core]
      exact Band.twist_apply hb n (t, 0)
    simp only [comp_def]
    rw [funext hfix, show (fun t : ℝ => b (t + n * Band.step 0, 0)) =
      x₁.toFun ∘ (Equiv.addRight (n * Band.step 0 : ℝ)) from
        funext fun t => longitudeBand_core _]
    exact (Equiv.surjective _).range_comp _
  · rw [hact, hnat, hmove x₂ (twistedMeridian n 0), puncturedClass_twistedMeridian]
    rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
    exact congrArg range (funext (twist_longitudeBand_x₂ n))

/-- For an embedding of the punctured torus in a surface, the twist by `n` turns along a positive
band about the image of the meridian fixes its class and carries that of the image of the
longitude to that of the image of the slope `(1, -n)`. -/
theorem inducedMap_twist_meridian {ι : punctured → F}
    (hι : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ ι)
    (hi : Injective ι) (ho : IsOrientationPreserving puncturedOrientation o ι)
    {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    (hp : IsOrientationPreserving planeManifoldOrientation o e)
    (hc : range (fun x => e (x, 0)) = ι '' x₂.range) (n : ℤ) :
    SkeinAlgebra.inducedMap R A (Band.contMDiff_twist he n) (Band.twistHomeomorph he n).injective
        (Band.isOrientationPreserving_twist o he n)
        (SkeinAlgebra.inducedMap R A hι hi ho (puncturedClass A x₂)) =
      SkeinAlgebra.inducedMap R A hι hi ho (puncturedClass A x₂) ∧
    SkeinAlgebra.inducedMap R A (Band.contMDiff_twist he n) (Band.twistHomeomorph he n).injective
        (Band.isOrientationPreserving_twist o he n)
        (SkeinAlgebra.inducedMap R A hι hi ho (puncturedClass A x₁)) =
      SkeinAlgebra.inducedMap R A hι hi ho (slopeClass A (isCoprime_one_left (x := -n))) := by
  have hdet : (0 : ℤ) * 0 - (-1) * 1 = 1 := by norm_num
  set q := puncturedAffine hdet quarterTurn_fixes_puncture
  have hq := contMDiff_puncturedAffine hdet quarterTurn_fixes_puncture
  have hqi := puncturedAffine_injective hdet quarterTurn_fixes_puncture
  have hqo := isOrientationPreserving_puncturedAffine hdet quarterTurn_fixes_puncture
  have hx : ∀ t, q (x₁ t) = x₂ t := fun t => Subtype.ext <| by
    show affineMap _ 0 (-1) 1 0 (x₁ t : Torus) = (x₂ t : Torus)
    rw [coe_x₁, coe_x₂, affineMap_angleMap]
    simp
  have hqc : q '' x₁.range = x₂.range := by
    rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
    exact congrArg range (funext hx)
  obtain ⟨h₁, h₂⟩ := inducedMap_twist A (hι.comp hq) (hi.comp hqi)
    (ho.comp hqo (hι.mdifferentiable (by simp)) (hq.mdifferentiable (by simp))) he hp
    (by rw [image_comp, hqc, hc]) n
  have key : ∀ (z₀ : Torus) (hfix : affineMap z₀ 0 (-1) 1 0 puncture = puncture),
      z₀ = puncture / linearMap 0 (-1) 1 0 puncture →
      puncturedSymmetry hdet hfix A = puncturedLinear A hdet := by
    rintro _ _ rfl
    rfl
  have hQ : ∀ x, SkeinAlgebra.inducedMap R A hq hqi hqo x = puncturedLinear A hdet x := fun x =>
    congrArg (fun φ => φ x) (key _ quarterTurn_fixes_puncture (by
      rw [eq_div_iff_mul_eq']
      exact quarterTurn_fixes_puncture))
  have e₁ : puncturedLinear A hdet (puncturedClass A x₁) = puncturedClass A x₂ := by
    rw [puncturedClass_x₁, puncturedClass_x₂,
      puncturedLinear_slopeClass A hdet _ (isCoprime_one_right (x := (0 : ℤ))) (by ring) (by ring)]
  have e₂ : puncturedLinear A hdet (puncturedClass A x₂) = puncturedClass A x₁ := by
    have hc : IsCoprime (-1 : ℤ) (-0) := isCoprime_one_left.neg_neg
    rw [puncturedClass_x₁, puncturedClass_x₂,
      puncturedLinear_slopeClass A hdet _ hc (by ring) (by ring),
      slopeClass_neg A isCoprime_one_left hc]
  have e₃ : puncturedLinear A hdet (slopeClass A (isCoprime_one_right (x := n))) =
      slopeClass A (isCoprime_one_left (x := -n)) := by
    have hc : IsCoprime (-1 : ℤ) (-(-n)) := isCoprime_one_left.neg_neg
    rw [puncturedLinear_slopeClass A hdet _ hc (by ring) (by ring),
      slopeClass_neg A isCoprime_one_left hc]
  have hE : ∀ {x y}, puncturedLinear A hdet x = y →
      SkeinAlgebra.inducedMap R A (hι.comp hq) (hi.comp hqi)
        (ho.comp hqo (hι.mdifferentiable (by simp)) (hq.mdifferentiable (by simp))) x =
      SkeinAlgebra.inducedMap R A hι hi ho y := fun {x y} h => by
    rw [SkeinAlgebra.map_map hι hi ho hq hqi hqo, hQ, h]
  exact ⟨(congrArg _ (hE e₁).symm).trans (h₁.trans (hE e₁)),
    (congrArg _ (hE e₂).symm).trans (h₂.trans (hE e₃))⟩

end Canon.Skein.Torus

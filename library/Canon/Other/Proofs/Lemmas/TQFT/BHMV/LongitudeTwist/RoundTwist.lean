import Canon.Other.Proofs.Lemmas.Skein.MapIsotopy
import Canon.Other.Proofs.Lemmas.Skein.Slide.RoundTwistValue
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LongitudeTwist.SlitTurn
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The twist polynomial on the round tube turns what is beside it

A link away from the round tube is isotopic to one on the lower half of the shell, where the turn
above the height of the core is deformed to the shear along the longitude by moving the angle
through the phase of the turn. So the tube coloured by the twist polynomial beside a link is the
link turned above the height of the core.

## Main results

* `Canon.RoundTube.mk_twist_union`: the blow-down at the round tube.
-/

noncomputable section

open Module Set Real Polynomial
open scoped Manifold ContDiff Topology

namespace Canon.RoundTube

open BHMVPlanar (slitTurn slitCompl)
open Skein.Torus (threaded orientation)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The points away from the tube miss the slit at the height of the core. -/
lemma mem_slitCompl_of_mem_outside {q : E3} (hq : q ∈ outside) :
    q ∈ slitCompl 0 (1 / 2) := by
  by_contra hc
  change ¬(_ ∨ _ ∨ _) at hc
  simp only [not_or, not_lt, not_not] at hc
  obtain ⟨hz, h0, h1⟩ := hc
  simp only [StandardSurface.sqDist, StandardSurface.innerRadius, StandardSurface.outerRadius,
    StandardSurface.centreBetween] at h0 h1
  norm_num at h0 h1
  have hax : q 0 ≠ 3 ∨ q 1 ≠ 0 := by
    by_contra hh
    push Not at hh
    rw [hh.1, hh.2] at h0
    norm_num at h0
  obtain ⟨⟨u, w⟩, rfl⟩ := (range_spin ▸ hax : q ∈ range spin)
  refine hq (closure_range_tube ▸ ⟨(u, w), ?_, rfl⟩)
  have hre : w.re = 0 := by
    simp [spin] at hz
    linarith
  show ‖w‖ ≤ 1
  rw [Complex.norm_eq_sqrt_sq_add_sq, hre, Real.sqrt_le_one]
  have hu : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, Circle.normSq_coe]
  have e : (spin (u, w) 0 - 3) ^ 2 + spin (u, w) 1 ^ 2 = 9 / 4 * exp (w.im / 2) := by
    rw [show w.im / 2 = w.im / 4 + w.im / 4 by ring, exp_add]
    simp [spin]
    linear_combination (9 / 4 * exp (w.im / 4) ^ 2) * hu
  rw [e] at h0 h1
  by_contra hb
  rcases le_or_gt 1 w.im with hi | hi
  · have : exp (1 / 2 : ℝ) ≤ exp (w.im / 2) := exp_le_exp.2 (by linarith)
    linarith [add_one_le_exp (1 / 2 : ℝ)]
  · have hi' : w.im < -1 := by nlinarith
    have h2 : exp (w.im / 2) * exp (-(w.im / 2)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    have h3 : 3 / 2 ≤ exp (-(w.im / 2)) := le_trans (by linarith) (add_one_le_exp _)
    nlinarith [exp_pos (w.im / 2)]

/-- Away from the tube, the turn above the height of the core. -/
def turnOutside (x : outside) : E3 := slitTurn 0 (1 / 2) 1 x

/-- The turn away from the tube is smooth. -/
lemma contMDiff_turnOutside : ContMDiff (𝓡 3) (𝓡 3) ∞ turnOutside :=
  BHMVPlanar.contMDiff_slitTurn_comp contMDiff_subtype_val
    fun x => mem_slitCompl_of_mem_outside x.2

/-- The turn away from the tube is injective. -/
lemma turnOutside_injective : Function.Injective turnOutside :=
  BHMVPlanar.slitTurn_injective.comp Subtype.val_injective

/-- The turn away from the tube has injective differential. -/
lemma injective_mfderiv_turnOutside (x : outside) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) turnOutside x) :=
  BHMVPlanar.injective_mfderiv_slitTurn_comp contMDiff_subtype_val
    (fun y => mem_slitCompl_of_mem_outside y.2)
    (fun y => (ManifoldOrientation.bijective_differential_val (I := 𝓡 3) outside y).injective) x

/-- The angle of the turn, as a function of the transverse coordinate of the turned solid torus. -/
def turnAngle (w : ℂ) : ℝ :=
  2 * π * smoothTransition ((9 / 4 * exp (w.im / 2) - 25 / 16) / (3 / 2))

/-- The turn in the coordinates of the turned solid torus. -/
lemma slitTurn_spin (u : Circle) (w : ℂ) :
    slitTurn 0 (1 / 2) 1 (spin (u, w)) =
      spin (Circle.exp (if 0 < w.re then turnAngle w else 0) * u, w) := by
  have hiff : 1 / 2 < spin (u, w) 2 ↔ 0 < w.re := by
    simp [spin]
  by_cases hw : 0 < w.re
  · rw [slitTurn, if_pos (hiff.2 hw), if_pos hw]
    have ha : StandardSurface.angle 0 (0 + 1) 1 (spin (u, w) 0, spin (u, w) 1) = turnAngle w := by
      have hu : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
        rw [sq, sq, ← Complex.normSq_apply, Circle.normSq_coe]
      simp only [StandardSurface.angle, StandardSurface.sqDist, StandardSurface.innerRadius,
        StandardSurface.outerRadius, StandardSurface.centreBetween, turnAngle]
      norm_num
      congr 3
      simp [spin]
      rw [show w.im / 2 = w.im / 4 + w.im / 4 by ring, exp_add]
      linear_combination (9 / 4 * exp (w.im / 4) ^ 2) * hu
    have hc : ((Circle.exp (turnAngle w) * u : Circle) : ℂ) =
        (cos (turnAngle w) + sin (turnAngle w) * Complex.I) * (u : ℂ) := by
      rw [Circle.coe_mul, Circle.coe_exp, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    simp only [StandardSurface.turn, ha]
    ext i
    fin_cases i <;>
      simp [spin, StandardSurface.centreBetween, hc, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
        <;> ring
  · rw [slitTurn, if_neg (hiff.not.2 hw), if_neg hw, Circle.exp_zero, one_mul]

/-- The angle of the turn less the angle about the core, a single-valued phase outside the unit
disc. -/
def turnPhase (w : ℂ) : ℝ :=
  (if 0 ≤ w.re then turnAngle w else 0) - Complex.arg (Complex.I * w) + π / 2

/-- The transition is over at the top and not begun at the bottom. -/
lemma turnAngle_eq {w : ℂ} (h : 1 / 2 < |w.im| / 2) :
    turnAngle w = if 0 ≤ w.im then 2 * π else 0 := by
  rw [turnAngle]
  split_ifs with hi
  · rw [abs_of_nonneg hi] at h
    rw [smoothTransition.one_of_one_le, mul_one]
    have := (add_one_le_exp (w.im / 2))
    rw [le_div_iff₀ (by norm_num)]
    linarith
  · rw [abs_of_neg (not_le.1 hi)] at h
    rw [smoothTransition.zero_of_nonpos, mul_zero]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num)
    have h2 : exp (w.im / 2) * exp (-(w.im / 2)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    have h3 : 3 / 2 ≤ exp (-(w.im / 2)) := le_trans (by linarith) (add_one_le_exp _)
    nlinarith [exp_pos (w.im / 2)]

/-- The argument is smooth off the cut. -/
lemma contDiffAt_arg_mul {c w : ℂ} (h : c * w ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (fun z : ℂ => Complex.arg (c * z)) w := by
  have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => (Complex.log (c * z)).im) w :=
    Complex.imCLM.contDiff.contDiffAt.comp w
      (((Complex.contDiffAt_log h).restrict_scalars ℝ).comp w (contDiffAt_const.mul contDiffAt_id))
  simpa [Complex.log_im] using h1

/-- The phase is smooth outside the unit disc. -/
lemma contDiffAt_turnPhase {w : ℂ} (hw : 1 < ‖w‖) : ContDiffAt ℝ ∞ turnPhase w := by
  have hA : ContDiff ℝ ∞ turnAngle := by
    have : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
    unfold turnAngle
    exact contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))
  rcases lt_trichotomy w.re 0 with hre | hre | hre
  · refine ((contDiffAt_const.sub (contDiffAt_arg_mul (c := Complex.I) (w := w) ?_)).add
      contDiffAt_const).congr_of_eventuallyEq
      (f := fun z => (0 : ℝ) - (Complex.I * z).arg + π / 2) ?_
    · exact .inr (by simpa using hre.ne)
    · filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).eventually_mem hre]
        with z (hz : z.re < 0)
      rw [turnPhase, if_neg hz.not_ge]
  · have hi : 1 < |w.im| := by
      rwa [Complex.norm_eq_sqrt_sq_add_sq, hre, zero_pow two_ne_zero, zero_add,
        Real.sqrt_sq_eq_abs] at hw
    rcases le_or_gt 0 w.im with hp | hp
    · rw [abs_of_nonneg hp] at hi
      refine ((contDiffAt_const.sub (contDiffAt_arg_mul (c := -Complex.I) (w := w) ?_)).add
        contDiffAt_const).congr_of_eventuallyEq
        (f := fun z => π - (-Complex.I * z).arg + π / 2) ?_
      · exact .inl (by simpa using zero_lt_one.trans hi)
      · filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).eventually_mem hi]
          with z (hz : 1 < z.im)
        rw [turnPhase, turnAngle_eq (by rw [abs_of_pos (by linarith)]; linarith),
          if_pos (show (0 : ℝ) ≤ z.im by linarith), neg_mul]
        rcases lt_trichotomy z.re 0 with h | h | h
        · rw [if_neg h.not_ge,
            Complex.arg_neg_eq_arg_add_pi_of_im_neg (x := Complex.I * z) (by simpa using h)]
          ring
        · rw [if_pos h.ge, show Complex.I * z = ((-z.im : ℝ) : ℂ) by
              apply Complex.ext <;> simp [h],
            Complex.arg_ofReal_of_neg (by linarith), ← Complex.ofReal_neg, neg_neg,
            Complex.arg_ofReal_of_nonneg (by linarith)]
          ring
        · rw [if_pos h.le,
            Complex.arg_neg_eq_arg_sub_pi_of_im_pos (x := Complex.I * z) (by simpa using h)]
          ring
    · rw [abs_of_neg hp] at hi
      refine ((contDiffAt_const.sub (contDiffAt_arg_mul (c := Complex.I) (w := w) ?_)).add
        contDiffAt_const).congr_of_eventuallyEq
        (f := fun z => (0 : ℝ) - (Complex.I * z).arg + π / 2) ?_
      · exact .inl (by simpa using hp)
      · filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).eventually_mem
          (show w.im < -1 by linarith)] with z (hz : z.im < -1)
        rw [turnPhase, turnAngle_eq (by rw [abs_of_neg (by linarith)]; linarith),
          if_neg (show ¬(0 : ℝ) ≤ z.im by linarith), ite_self]
  · refine ((hA.contDiffAt.sub (contDiffAt_arg_mul (c := Complex.I) (w := w) ?_)).add
      contDiffAt_const).congr_of_eventuallyEq
      (f := fun z => turnAngle z - (Complex.I * z).arg + π / 2) ?_
    · exact .inr (by simpa using hre.ne')
    · filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).eventually_mem hre]
        with z (hz : 0 < z.re)
      rw [turnPhase, if_pos hz.le]

/-- Outside the unit disc the turn is the direction times the phase. -/
lemma exp_turnPhase {w : ℂ} (hw : 1 < ‖w‖) {v : Circle} {ρ : ℝ} (hρ : 0 < ρ)
    (hv : w = ρ • (v : ℂ)) :
    Circle.exp (if 0 < w.re then turnAngle w else 0) = Circle.exp (turnPhase w) * v := by
  have hI : Complex.exp ((π / 2 : ℝ) * Complex.I) = Complex.I := by
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
  have harg : Complex.exp ((Complex.arg (Complex.I * w) : ℝ) * Complex.I) = Complex.I * v := by
    have h := Complex.norm_mul_exp_arg_mul_I (Complex.I * w)
    have hn : ‖Complex.I * w‖ = ρ := by
      rw [norm_mul, Complex.norm_I, hv, norm_smul, Real.norm_of_nonneg hρ.le, Circle.norm_coe]
      ring
    rw [hn, hv, Complex.real_smul, ← mul_assoc Complex.I, mul_comm Complex.I (ρ : ℂ),
      mul_assoc] at h
    have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
    rw [hv, Complex.real_smul]
    refine mul_left_cancel₀ hρ' (Eq.trans ?_ h)
    rw [mul_left_comm Complex.I]
  have hite : Circle.exp (if 0 < w.re then turnAngle w else 0) =
      Circle.exp (if 0 ≤ w.re then turnAngle w else 0) := by
    rcases lt_trichotomy w.re 0 with h | h | h
    · rw [if_neg h.not_gt, if_neg h.not_ge]
    · rw [if_neg (by rw [h]; exact lt_irrefl 0), if_pos h.ge]
      have hi : 1 < |w.im| := by
        rwa [Complex.norm_eq_sqrt_sq_add_sq, h, zero_pow two_ne_zero, zero_add,
          Real.sqrt_sq_eq_abs] at hw
      rw [turnAngle_eq (by linarith)]
      split_ifs <;> simp [Circle.exp_two_pi]
    · rw [if_pos h, if_pos h.le]
  rw [hite, turnPhase]
  refine Subtype.ext ?_
  simp only [Circle.coe_mul, Circle.coe_exp, Complex.ofReal_add, Complex.ofReal_sub, add_mul,
    sub_mul, Complex.exp_add, Complex.exp_sub, hI, harg]
  field_simp [Circle.coe_ne_zero v, Complex.I_ne_zero]

/-- The point of the turned solid torus over a point of the lower half of the shell. -/
def transverse (p : Torus × openUnitInterval) : ℂ := (SolidTorus.shell (Skein.lower p)).2

/-- The lower half of the shell is outside the unit disc. -/
lemma one_lt_norm_transverse (p : Torus × openUnitInterval) : 1 < ‖transverse p‖ := by
  rw [transverse, SolidTorus.norm_shell_snd]
  refine Real.lt_sqrt_of_sq_lt ?_
  show 1 ^ 2 < (1 - (p.2 : ℝ) / 2) / ((p.2 : ℝ) / 2)
  rw [one_pow, lt_div_iff₀ (by linarith [p.2.2.1])]
  linarith [p.2.2.2]

/-- The stages between the turn and the shear, as maps of the thickened torus. -/
def stage (e : ℤ) (s : ℝ) (p : Torus × openUnitInterval) : Torus × openUnitInterval :=
  ((Circle.exp (e * ((1 - s) * turnPhase (transverse p))) * p.1.2 ^ e * p.1.1, p.1.2), p.2)

/-- The stages are smooth together. -/
lemma contMDiff_stage (e : ℤ) :
    ContMDiff (𝓘(ℝ).prod (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ))) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ∞
      fun q : ℝ × (Torus × openUnitInterval) => stage e q.1 q.2 := by
  have hw : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ transverse :=
    contMDiff_snd.comp (SolidTorus.contMDiff_shell.comp Skein.contMDiff_lower)
  have hφ : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ fun p => turnPhase (transverse p) :=
    fun p => (contDiffAt_turnPhase (one_lt_norm_transverse p)).contMDiffAt.comp p (hw p)
  have hθ : ContMDiff (𝓘(ℝ).prod (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ))) 𝓘(ℝ) ∞
      fun q : ℝ × (Torus × openUnitInterval) =>
        (e : ℝ) * ((1 - q.1) * turnPhase (transverse q.2)) :=
    contMDiff_const.mul ((contMDiff_const.sub contMDiff_fst).mul (hφ.comp contMDiff_snd))
  have hz : ContMDiff (𝓡 1) (𝓡 1) ∞ fun x : Circle => x ^ e := by
    cases e with
    | ofNat m => simpa using contMDiff_pow (I := 𝓡 1) (G := Circle) (n := ∞) m
    | negSucc m => simpa using (contMDiff_pow (I := 𝓡 1) (G := Circle) (n := ∞) (m + 1)).inv
  exact ((((contMDiff_circleExp.comp hθ).mul
    (hz.comp (contMDiff_snd.comp (contMDiff_fst.comp contMDiff_snd)))).mul
      (contMDiff_fst.comp (contMDiff_fst.comp contMDiff_snd))).prodMk
    (contMDiff_snd.comp (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd)

/-- Each stage is smooth. -/
lemma contMDiff_stage_apply (e : ℤ) (s : ℝ) :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ∞ (stage e s) :=
  ContMDiff.comp (g := fun q : ℝ × (Torus × openUnitInterval) => stage e q.1 q.2)
    (f := fun p => (s, p)) (contMDiff_stage e) (contMDiff_const.prodMk contMDiff_id)

/-- The stages of opposite turns are inverse to each other. -/
lemma stage_neg_stage (e : ℤ) (s : ℝ) (p : Torus × openUnitInterval) :
    stage (-e) s (stage e s p) = p := by
  have ht : transverse (stage e s p) = transverse p := rfl
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  show Circle.exp (((-e : ℤ) : ℝ) * ((1 - s) * turnPhase (transverse (stage e s p)))) *
    p.1.2 ^ (-e) * (Circle.exp (e * ((1 - s) * turnPhase (transverse p))) * p.1.2 ^ e * p.1.1) = _
  rw [ht, Int.cast_neg, neg_mul, Circle.exp_neg, zpow_neg, ← mul_inv, inv_mul_cancel_left]

/-- Each stage has injective differential. -/
lemma injective_mfderiv_stage (s : ℝ) (p : Torus × openUnitInterval) :
    Function.Injective (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ))
      (stage 1 s) p) := by
  have hs : ∀ e, ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ∞
      (stage e s) := fun e => contMDiff_stage_apply e s
  have h1 := HasMFDerivAt.comp (x := p) (g := stage (-1) s)
    ((hs (-1)).mdifferentiableAt (by simp)).hasMFDerivAt
    ((hs 1).mdifferentiableAt (x := p) (by simp)).hasMFDerivAt
  have h2 := hasMFDerivAt_id (I := ((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) p
  rw [show (id : Torus × openUnitInterval → Torus × openUnitInterval) =
    stage (-1) s ∘ stage 1 s from (funext (stage_neg_stage 1 s)).symm] at h2
  have h3 := hasMFDerivAt_unique h1 h2
  intro v w e
  have hv := DFunLike.congr_fun h3 v
  have hw := DFunLike.congr_fun h3 w
  exact hv.symm.trans ((congrArg _ e).trans hw)

/-- The first stage is the turn and the last the shear. -/
lemma shell_lower_stage (p : Torus × openUnitInterval) :
    shell (Skein.lower (stage 1 0 p)) = slitTurn 0 (1 / 2) 1 (shell (Skein.lower p)) ∧
      stage 1 1 p = Prod.map (Skein.Torus.linearMap 1 1 0 1) id p := by
  constructor
  · show spin (Circle.exp (((1 : ℤ) : ℝ) * ((1 - 0) * turnPhase (transverse p))) * p.1.2 ^ (1 : ℤ) *
      p.1.1, transverse p) = slitTurn 0 (1 / 2) 1 (spin (p.1.1, transverse p))
    rw [slitTurn_spin, exp_turnPhase (one_lt_norm_transverse p)
      (SolidTorus.shellRadius_pos (Skein.lower p).2.2) (v := p.1.2) rfl]
    simp
  · refine Prod.ext (Prod.ext ?_ ?_) rfl <;>
      simp [stage, Skein.Torus.linearMap, mul_comm]

variable {K : Type*} [Field K] {B : Kˣ} {r : ℕ}

/-- At a primitive `4r`-th root of unity the tube coloured by the twist polynomial, beside a link
away from it, is that link turned above the height of the core. -/
theorem mk_twist_union (hA : IsPrimitiveRoot B (4 * r)) (hr : 2 ≤ r) (hrr : (r : K) ≠ 0)
    (rest : FramedLink (𝓡 3) outside) :
    SkeinModule.union₂ K B contMDiff_tube tube_injective isOrientationPreserving_tube
        contMDiff_subtype_val Subtype.val_injective
        (ManifoldOrientation.isOrientationPreserving_restrict (standardOrientation 3) outside)
        disjoint_range_tube_outside
        (LensSpace.shellMap K B (aeval (threaded B 1 0) (Skein.twistPolynomial B r)))
        (SkeinModule.mk _ K B rest) =
      SkeinModule.mk _ K B (rest.map contMDiff_turnOutside turnOutside_injective
        injective_mfderiv_turnOutside) := by
  obtain ⟨L, hL⟩ := exists_isotopic_lowerShell rest
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hL, union_eq_skein_mul,
    skein_twistPolynomial_mul hA hr hrr,
    SkeinModule.mk_eq_mk_of_isIsotopic (hL.map contMDiff_turnOutside turnOutside_injective
      injective_mfderiv_turnOutside)]
  have hf : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞ (shell ∘ Skein.lower) :=
    contMDiff_shell.comp Skein.contMDiff_lower
  have hfi : Function.Injective (shell ∘ Skein.lower) :=
    shell_injective.comp Skein.lower_injective
  have hfd : ∀ x, Function.Injective
      (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) (shell ∘ Skein.lower) x) :=
    (isOrientationPreserving_shell.comp (Skein.isOrientationPreserving_lower orientation)
      (contMDiff_shell.mdifferentiable (by simp))
      (Skein.contMDiff_lower.mdifferentiable (by simp))).injective_mfderiv
  let g : ℝ → Torus × openUnitInterval → E3 := fun s => shell ∘ Skein.lower ∘ stage 1 s
  have hg : ContMDiff (𝓘(ℝ).prod (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ))) (𝓡 3) ∞
      fun q : ℝ × (Torus × openUnitInterval) => g q.1 q.2 := hf.comp (contMDiff_stage 1)
  have hs : ∀ s, ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ∞
      (stage 1 s) := contMDiff_stage_apply 1
  have hgi : ∀ s, Function.Injective (g s) := fun s => hfi.comp
    (Function.LeftInverse.injective (stage_neg_stage 1 s))
  have hgd : ∀ s x, Function.Injective
      (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) (g s) x) := fun s x => by
    rw [show g s = (shell ∘ Skein.lower) ∘ stage 1 s from rfl,
      mfderiv_comp x (hf.mdifferentiableAt (by simp)) ((hs s).mdifferentiableAt (by simp))]
    exact (hfd _).comp (injective_mfderiv_stage s x)
  have e0 : g 0 = turnOutside ∘ lowerShell := funext fun p => (shell_lower_stage p).1
  have e1 : g 1 = (shell ∘ Skein.lower) ∘ Prod.map (Skein.Torus.linearMap 1 1 0 1) id :=
    funext fun p => congrArg (shell ∘ Skein.lower) (shell_lower_stage p).2
  have hg' : ∀ s, ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞ (g s) := fun s =>
    hf.comp (hs s)
  refine Eq.trans ?_ ((SkeinModule.mk_eq_mk_of_isIsotopic
    (.rel _ _ (L.isotopyStep_map_family hg hgi hgd rfl rfl (hg' 0) (hg' 1) (hgi 0) (hgi 1)
      (hgd 0) (hgd 1)))).symm.trans
    (SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)))
  · rw [shear, Skein.Torus.skeinLinearMap, SkeinAlgebra.inducedMap_mk]
    set L' := L.map (Skein.contMDiff_thicken Skein.Torus.contMDiff_linearMap) _ _
    refine (SkeinModule.map_mk contMDiff_shell shell_injective isOrientationPreserving_shell
      L').trans ((SkeinModule.mk_eq_mk_of_isIsotopic ((FramedLink.IsIsotopic.map
        (FramedLink.isIsotopic_map_vmap Skein.lowerHalf L') contMDiff_shell shell_injective
          isOrientationPreserving_shell.injective_mfderiv))).symm.trans
      (SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)))
    simp only [L', FramedLink.support_map, ← Skein.lower_eq_vmap]
    rw [image_image, image_image, e1]
    refine image_congr' fun v => ?_
    rw [tangentMap_comp_at _ (hf.mdifferentiableAt (by simp))
      ((Skein.contMDiff_thicken Skein.Torus.contMDiff_linearMap).mdifferentiableAt (by simp)),
      tangentMap_comp_at _ (contMDiff_shell.mdifferentiableAt (by simp))
      (Skein.contMDiff_lower.mdifferentiableAt (by simp))]
  · rw [FramedLink.support_map, FramedLink.support_map, FramedLink.support_map, image_image, e0]
    refine image_congr' fun v => ?_
    exact tangentMap_comp_at _ (contMDiff_turnOutside.mdifferentiableAt (by simp))
      (contMDiff_lowerShell.mdifferentiableAt (by simp))

end Canon.RoundTube

end

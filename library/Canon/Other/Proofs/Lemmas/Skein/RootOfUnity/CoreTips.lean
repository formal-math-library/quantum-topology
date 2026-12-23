import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.CoreArcs
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.TipLemma
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.TipPair
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.TipShellRelations
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# The two sides of a filled core

In the unit tube about the core the standard tips of a strand on the two sides of the core are,
up to isotopy off the core, the arcs that cross round the core in a thin shell. So a functional
with the relations of filling the core back in takes one value on links that differ by the side.

## Main results

* `Canon.SolidTorus.apply_mk_eq_of_tipBand`
-/

noncomputable section

open Set Function Metric Filter Bundle Real
open scoped Manifold ContDiff Topology

namespace Canon.SolidTorus

open Skein.LineKink (Space)
open Skein.ShellTip (cap shellFramed shellPoint crossArc legHeight progress)
open Skein.Torus (squash)

/-- The factor of the shell whose part above the ends of the standard tips is the unit tube. -/
def tipScale : ℝ := √(13 / 19)

lemma tipScale_pos : 0 < tipScale := Real.sqrt_pos.2 (by norm_num)

/-- The distance from the core of the level `l` of that shell. -/
def levelRadius (l : ℝ) : ℝ := tipScale * shellRadius (Skein.Torus.Window.height (squash l))

/-- The distance from the core along a crossing arc. -/
def tipRadius (t : ℝ) : ℝ := levelRadius (legHeight t)

/-- The real part of a crossing arc, seen in the disc. -/
def tipReal (t : ℝ) : ℝ := -(tipRadius t * Real.cos (π * progress t))

/-- The imaginary part of the arcs between a tip and a crossing arc. -/
def tipImag (σ : ℝ) (p : ℝ × ℝ) : ℝ :=
  σ * ((1 - smoothTransition p.1) * tipHeight (tipReal p.2) +
    smoothTransition p.1 * (tipRadius p.2 * Real.sin (π * progress p.2)))

lemma levelRadius_pos (l : ℝ) : 0 < levelRadius l :=
  mul_pos tipScale_pos (shellRadius_pos (Skein.ShellTip.height_squash_mem l))

lemma contDiff_levelRadius : ContDiff ℝ ∞ levelRadius :=
  contDiff_iff_contDiffAt.2 fun l => contDiffAt_const.mul
    (ContDiffAt.comp (g := shellRadius) (f := fun l => Skein.Torus.Window.height (squash l)) l
      (contDiffAt_shellRadius (Skein.ShellTip.height_squash_mem l))
      (contDiff_const.add (Skein.Torus.contDiff_squash.div_const 8)).contDiffAt)

lemma contDiff_tipReal : ContDiff ℝ ∞ tipReal :=
  ((contDiff_levelRadius.comp Skein.ShellTip.contDiff_legHeight).mul
    (Real.contDiff_cos.comp (contDiff_const.mul Skein.ShellTip.contDiff_progress))).neg

lemma contDiff_tipImag (σ : ℝ) : ContDiff ℝ ∞ (tipImag σ) :=
  contDiff_const.mul (((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).mul
    ((contDiff_tipHeight.comp contDiff_tipReal).comp contDiff_snd)).add
    ((smoothTransition.contDiff.comp contDiff_fst).mul
      (((contDiff_levelRadius.comp Skein.ShellTip.contDiff_legHeight).mul
        (Real.contDiff_sin.comp (contDiff_const.mul Skein.ShellTip.contDiff_progress))).comp
          contDiff_snd)))

lemma levelRadius_eq {l : ℝ} (hl : |l| ≤ 1) :
    levelRadius l = √(13 / 19 * ((4 - l) / (4 + l))) := by
  have h4 : 0 < 4 + l := by linarith [(abs_le.1 hl).1]
  rw [levelRadius, tipScale, Skein.Torus.squash_eq_self hl, shellRadius,
    ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 13 / 19)]
  congr 1
  simp only [Skein.Torus.Window.height]
  congr 1
  rw [div_eq_div_iff (by linarith [(abs_le.1 hl).1]) h4.ne']
  ring

lemma tipRadius_lt_one {t : ℝ} (ht : |t| < 4) : tipRadius t < 1 := by
  have h := Skein.ShellTip.lt_legHeight (R := 4) (by norm_num) ht
  have h0 := Skein.ShellTip.legHeight_nonpos t
  rw [tipRadius, levelRadius_eq (abs_le.2 ⟨by linarith, by linarith⟩),
    Real.sqrt_lt' one_pos, one_pow, ← mul_div_assoc, div_lt_one (by linarith)]
  linarith

lemma tipRadius_eq_one {t : ℝ} (ht : |t| = 4) : tipRadius t = 1 := by
  rw [tipRadius, Skein.ShellTip.legHeight_of_two_le (by linarith), ht,
    levelRadius_eq (by norm_num)]
  norm_num

lemma half_lt_tipRadius (t : ℝ) : 1 / 2 < tipRadius t := by
  obtain ⟨h0, h1⟩ := Skein.ShellTip.height_squash_mem (legHeight t)
  have hs : squash (legHeight t) ≤ 0 := by
    have := (strictMono_of_deriv_pos Skein.Torus.deriv_squash_pos).monotone
      (Skein.ShellTip.legHeight_nonpos t)
    rwa [Skein.Torus.squash_eq_self (x := 0) (by simp)] at this
  have h2 : 1 ≤ shellRadius (Skein.Torus.Window.height (squash (legHeight t))) := by
    rw [shellRadius, Real.one_le_sqrt, le_div_iff₀ h0]
    simp only [Skein.Torus.Window.height]
    linarith
  calc (1 : ℝ) / 2 < tipScale := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    _ ≤ _ := le_mul_of_one_le_right tipScale_pos.le h2

lemma progress_zero : progress 0 = 1 / 2 := by
  have h : 0 < expNegInvGlue (1 / 2) := expNegInvGlue.pos_of_pos (by norm_num)
  rw [progress, show ((0 : ℝ) + 2) / 4 = 1 / 2 by norm_num, smoothTransition,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  field_simp
  ring

lemma sin_progress_nonneg (t : ℝ) : 0 ≤ Real.sin (π * progress t) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le (Skein.ShellTip.progress_nonneg t))
    (mul_le_of_le_one_right pi_pos.le (Skein.ShellTip.progress_le_one t))

lemma sin_progress_eq_zero {t : ℝ} (h : 2 ≤ |t|) : Real.sin (π * progress t) = 0 := by
  rcases le_abs.1 h with h | h
  · rw [Skein.ShellTip.progress_of_ge h, mul_one, Real.sin_pi]
  · rw [Skein.ShellTip.progress_of_le (by linarith), mul_zero, Real.sin_zero]

/-- Along a crossing arc the real part increases. -/
lemma deriv_tipReal_pos (t : ℝ) : 0 < deriv tipReal t := by
  -- the distance from the core changes against the level
  obtain ⟨c, hc, hr⟩ : ∃ c > 0, HasDerivAt tipRadius (-c * deriv legHeight t) t := by
    obtain ⟨h0, h1⟩ := Skein.ShellTip.height_squash_mem (legHeight t)
    set h := Skein.Torus.Window.height (squash (legHeight t))
    have hq : 0 < (1 - h) / h := div_pos (sub_pos.2 h1) h0
    have hh : HasDerivAt (fun t => Skein.Torus.Window.height (squash (legHeight t)))
        (deriv squash (legHeight t) * deriv legHeight t / 8) t :=
      (((Skein.Torus.contDiff_squash.differentiable (by simp) _).hasDerivAt.comp t
        (Skein.ShellTip.contDiff_legHeight.differentiable (by simp) t).hasDerivAt).div_const
          8).const_add (1 / 2)
    refine ⟨tipScale * (deriv squash (legHeight t) / 8) / h ^ 2 / (2 * √((1 - h) / h)), ?_, ?_⟩
    · have := tipScale_pos
      have := Skein.Torus.deriv_squash_pos (legHeight t)
      positivity
    · refine ((((hh.const_sub 1).fun_div hh h0.ne').sqrt hq.ne').const_mul tipScale).congr_deriv ?_
      have := (Real.sqrt_pos.2 hq).ne'
      simp only [show Skein.Torus.Window.height (squash (legHeight t)) = h from rfl]
      field_simp
      ring
  have hp : HasDerivAt progress (deriv progress t) t :=
    (Skein.ShellTip.contDiff_progress.differentiable (by simp) t).hasDerivAt
  have hd : HasDerivAt tipReal (c * (deriv legHeight t * Real.cos (π * progress t)) +
      tipRadius t * (π * deriv progress t) * Real.sin (π * progress t)) t := by
    refine ((hr.fun_mul ((Real.hasDerivAt_cos _).comp t (hp.const_mul π))).neg).congr_deriv ?_
    simp only [comp_apply]
    ring
  have hrad : 0 < tipRadius t := levelRadius_pos _
  have hpd : 0 ≤ deriv progress t := Skein.ShellTip.progress_mono.deriv_nonneg
  have hsin := sin_progress_nonneg t
  have hlp : 0 ≤ deriv legHeight t * Real.cos (π * progress t) := by
    rcases le_or_gt |t| 1 with h | h
    · have hmax : IsLocalMax legHeight t := .of_forall fun y => by
        rw [Skein.ShellTip.legHeight_of_abs_le_one h]
        exact Skein.ShellTip.legHeight_nonpos y
      rw [hmax.deriv_eq_zero, zero_mul]
    rcases lt_abs.1 h with h | h
    · refine mul_nonneg_of_nonpos_of_nonpos (Skein.ShellTip.deriv_legHeight_of_one_lt h).1.le
        (Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_)
      · have := mul_le_mul_of_nonneg_left
            (Skein.ShellTip.progress_mono (show (0 : ℝ) ≤ t by linarith))
          pi_pos.le
        rw [progress_zero] at this
        linarith
      · linarith [mul_le_of_le_one_right pi_pos.le (Skein.ShellTip.progress_le_one t), pi_pos]
    · refine mul_nonneg ?_ (Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_)
      · simpa using (Skein.ShellTip.deriv_legHeight_of_one_lt h).2.le
      · linarith [mul_nonneg pi_pos.le (Skein.ShellTip.progress_nonneg t), pi_pos]
      · have := mul_le_mul_of_nonneg_left
            (Skein.ShellTip.progress_mono (show t ≤ 0 by linarith)) pi_pos.le
        rw [progress_zero] at this
        linarith
  rw [hd.deriv]
  rcases lt_or_ge |t| 2 with h | h
  · refine add_pos_of_nonneg_of_pos (mul_nonneg hc.le hlp) (mul_pos (mul_pos hrad
      (mul_pos pi_pos (Skein.ShellTip.deriv_progress_pos h))) ?_)
    obtain ⟨h1, h2⟩ := abs_lt.1 h
    refine Real.sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (smoothTransition.pos_of_pos (by linarith)))
      ((mul_lt_iff_lt_one_right pi_pos).2 (smoothTransition.lt_one_of_lt_one (by linarith)))
  · refine add_pos_of_pos_of_nonneg (mul_pos hc (lt_of_le_of_ne hlp (Ne.symm ?_)))
      (mul_nonneg (mul_nonneg hrad.le (mul_nonneg pi_pos.le hpd)) hsin)
    refine mul_ne_zero (Skein.ShellTip.deriv_legHeight_ne_zero (by linarith)) fun h0 => ?_
    have := Real.sin_sq_add_cos_sq (π * progress t)
    rw [h0, sin_progress_eq_zero h] at this
    norm_num at this

lemma strictMono_tipReal : StrictMono tipReal := strictMono_of_deriv_pos deriv_tipReal_pos

lemma tipReal_neg_four : tipReal (-4) = -1 := by
  rw [tipReal, tipRadius_eq_one (by norm_num), Skein.ShellTip.progress_of_le (by norm_num)]
  simp

lemma tipReal_four : tipReal 4 = 1 := by
  rw [tipReal, tipRadius_eq_one (by norm_num), Skein.ShellTip.progress_of_ge (by norm_num)]
  simp

lemma tipReal_image : tipReal '' Ioo (-4) 4 = Ioo (-1) 1 := by
  refine Subset.antisymm ?_ ?_
  · rintro - ⟨t, ht, rfl⟩
    rw [← tipReal_neg_four, ← tipReal_four]
    exact ⟨strictMono_tipReal ht.1, strictMono_tipReal ht.2⟩
  · rw [← tipReal_neg_four, ← tipReal_four]
    exact intermediate_value_Ioo (by norm_num) contDiff_tipReal.continuous.continuousOn

lemma tipHeight_tipReal_eq_zero {t : ℝ} (h : 2 ≤ |t|) : tipHeight (tipReal t) = 0 := by
  refine tipHeight_eq_zero ?_
  have hc : |Real.cos (π * progress t)| = 1 := by
    rcases le_abs.1 h with h | h
    · simp [Skein.ShellTip.progress_of_ge h]
    · simp [Skein.ShellTip.progress_of_le (show t ≤ -2 by linarith)]
  have hr : 0 < tipRadius t := levelRadius_pos _
  rw [tipReal, abs_neg, abs_mul, hc, mul_one, abs_of_pos hr]
  exact (half_lt_tipRadius t).le

/-- The arcs between a tip and a crossing arc, in the cover of the tube. -/
def tipPath (σ : ℝ) (p : ℝ × ℝ) : ℝ × ℂ :=
  (0, (tipReal p.2 : ℂ) + (tipImag σ p : ℂ) * Complex.I)

lemma contDiff_tipPath (σ : ℝ) : ContDiff ℝ ∞ (tipPath σ) :=
  contDiff_const.prodMk ((Complex.ofRealCLM.contDiff.comp (contDiff_tipReal.comp contDiff_snd)).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_tipImag σ)).mul contDiff_const))

lemma norm_tipPath_snd_lt {σ : ℝ} (hσ : |σ| = 1) {s t : ℝ} (ht : |t| < 4) :
    ‖(tipPath σ (s, t)).2‖ < 1 := by
  have hr1 := tipRadius_lt_one ht
  have hr0 : 0 < tipRadius t := levelRadius_pos _
  set ξ := tipReal t
  set a := tipHeight ξ
  set b := tipRadius t * Real.sin (π * progress t)
  have hb : ξ ^ 2 + b ^ 2 = tipRadius t ^ 2 := by
    simp only [ξ, b, tipReal]
    linear_combination (tipRadius t ^ 2) * Real.sin_sq_add_cos_sq (π * progress t)
  have hr2 : tipRadius t ^ 2 < 1 := by nlinarith
  have ha : ξ ^ 2 + a ^ 2 < 1 := by
    rcases le_or_gt (1 / 2) |ξ| with h | h
    · simp only [a, tipHeight_eq_zero h]
      nlinarith [sq_nonneg b]
    · obtain ⟨u1, u2⟩ := tipHeight_mem_Icc ξ
      have e : ξ ^ 2 < (1 / 2) ^ 2 :=
          by rw [← sq_abs]; exact pow_lt_pow_left₀ h (abs_nonneg _) two_ne_zero
      have e' : a ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ u1 u2 2
      linarith
  have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  rw [Complex.norm_def, Real.sqrt_lt' one_pos, Complex.normSq_apply]
  have hT := smoothTransition.nonneg s
  have hT' := smoothTransition.le_one s
  set T := smoothTransition s
  simp only [tipPath, tipImag, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  show ξ * ξ + σ * ((1 - T) * a + T * b) * (σ * ((1 - T) * a + T * b)) < 1 ^ 2
  have e : σ * ((1 - T) * a + T * b) * (σ * ((1 - T) * a + T * b)) =
      ((1 - T) * a + T * b) ^ 2 := by linear_combination ((1 - T) * a + T * b) ^ 2 * hσ2
  have key : (1 - T) * (ξ ^ 2 + a ^ 2) + T * (ξ ^ 2 + b ^ 2) < 1 := by
    simpa using convex_Iio (1 : ℝ) ha (show ξ ^ 2 + b ^ 2 < 1 by linarith) (sub_nonneg.2 hT') hT
      (sub_add_cancel 1 T)
  nlinarith [mul_nonneg (mul_nonneg hT (sub_nonneg.2 hT')) (sq_nonneg (a - b))]

lemma tipPath_snd_ne_zero {σ : ℝ} (hσ : |σ| = 1) (s t : ℝ) : (tipPath σ (s, t)).2 ≠ 0 := by
  intro h
  have hre : tipReal t = 0 := by simpa [tipPath] using congrArg Complex.re h
  have him : tipImag σ (s, t) = 0 := by simpa [tipPath] using congrArg Complex.im h
  have hr : 0 < tipRadius t := levelRadius_pos _
  have hcos : Real.cos (π * progress t) = 0 := by
    simpa [tipReal, hr.ne'] using hre
  have hsin : Real.sin (π * progress t) = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (π * progress t), sin_progress_nonneg t]
  simp only [tipImag, hre, tipHeight_zero, hsin, mul_one] at him
  rcases mul_eq_zero.1 him with h0 | h0
  · simp [h0] at hσ
  · nlinarith [half_lt_tipRadius t, smoothTransition.nonneg s, smoothTransition.le_one s]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {τ : Circle × ℂ → M}
  (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ) (hi : Injective τ)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
include hτ hi in
/-- The arcs between a tip and a crossing arc are a family of arcs in the unit tube. -/
lemma isArcFamily_tipPath (hd : ∀ p, Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ p)) {σ : ℝ}
    (hσ : |σ| = 1) :
    IsArcFamily (τ '' (univ ×ˢ ball 0 1)) 4
      fun p => tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ (coverPoint (tipPath σ p) (2 * π, 0)) := by
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞
      fun p => tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ (coverPoint (tipPath σ p) (2 * π, 0)) :=
    fun p => contMDiffAt_tubePoint hτ (contDiff_tipPath σ).contDiffAt contDiffAt_const
  refine ⟨hsm, fun s => ⟨fun t _ => ?_,
    (Bundle.contMDiff_proj (IB := I) (n := ∞) (TangentSpace I : M → Type _)).continuous.comp
      (hsm.continuous.comp (Continuous.prodMk_right s)),
    fun t ht => ⟨cover (tipPath σ (s, t)), ⟨mem_univ _, mem_ball_zero_iff.2
      (norm_tipPath_snd_lt hσ (abs_lt.2 ht))⟩, rfl⟩, fun t ht => ?_, fun a _ b _ e => ?_⟩,
    fun s t ht => ?_⟩
  · have hc : ContDiff ℝ ∞ fun u => tipPath σ (s, u) :=
      (contDiff_tipPath σ).comp (contDiff_const.prodMk contDiff_id)
    refine isBandAt_tubePoint hτ hd hc.contDiffAt contDiffAt_const ?_
    have hre : HasDerivAt (fun u => ((tipPath σ (s, u)).2).re)
        ((deriv (fun u => tipPath σ (s, u)) t).2).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
        ((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt t
          (hc.differentiable (by simp) t).hasDerivAt)
    have hne : ((deriv (fun u => tipPath σ (s, u)) t).2).re ≠ 0 := by
      rw [← hre.deriv, show (fun u => ((tipPath σ (s, u)).2).re) = tipReal from
        funext fun u => by simp [tipPath]]
      exact (deriv_tipReal_pos t).ne'
    rw [LinearIndependent.pair_iff]
    intro a b e
    obtain rfl : a = 0 := by
      have := congrArg (fun z : ℝ × ℂ => z.2.re) e
      simpa [hne] using this
    have := congrArg Prod.fst e
    simp [pi_ne_zero] at this
    exact ⟨rfl, this⟩
  · rintro ⟨p, ⟨-, hp⟩, e⟩
    obtain rfl := hi (a₁ := p) (a₂ := cover (tipPath σ (s, t))) e
    have h2 : 2 ≤ |t| := by linarith
    rw [mem_ball_zero_iff] at hp
    rcases le_abs.1 h2 with h | h
    · obtain rfl : t = 4 := by rw [abs_of_nonneg (by linarith)] at ht; exact ht
      simp [tipPath, tipImag, tipHeight_tipReal_eq_zero h2, sin_progress_eq_zero h2, cover] at hp
      simp [tipReal_four] at hp
    · obtain rfl : t = -4 := by rw [abs_of_nonpos (by linarith)] at ht; linarith
      simp [tipPath, tipImag, tipHeight_tipReal_eq_zero h2, sin_progress_eq_zero h2, cover] at hp
      simp [tipReal_neg_four] at hp
  · refine strictMono_tipReal.injective ?_
    have h := congrArg (fun z : Circle × ℂ => z.2.re)
      (hi (a₁ := cover (tipPath σ (s, a))) (a₂ := cover (tipPath σ (s, b))) e)
    simpa [cover, tipPath] using h
  · have h2 : 2 ≤ |t| := by linarith
    have e : ∀ u, tipPath σ (u, t) = (0, (tipReal t : ℂ)) := fun u => by
      simp [tipPath, tipImag, tipHeight_tipReal_eq_zero h2, sin_progress_eq_zero h2]
    simp only [e]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
include hτ in
/-- A point of the shell framed along the core, in the coordinates of the tube. -/
lemma tangentMap_val_shellFramed (x : Space) :
    tangentMap I I (Subtype.val : coreComplement τ → M)
        (shellFramed I (coreShift hτ hi (isRadialProfile_id.const_mul tipScale_pos))
          (x, EuclideanSpace.single 0 1)) =
      tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ (coverPoint
        (2 * π * x 0, levelRadius (x 2) • Complex.exp ((2 * π * x 1 : ℝ) * Complex.I))
        (2 * π, 0)) := by
  set ι := coreShift hτ hi (isRadialProfile_id.const_mul tipScale_pos)
  set G : Space → ℝ × ℂ := fun x =>
    (2 * π * x 0, levelRadius (x 2) • Complex.exp ((2 * π * x 1 : ℝ) * Complex.I))
  have hG : ContDiff ℝ ∞ G :=
    (contDiff_const.mul (EuclideanSpace.proj (0 : Fin 3)).contDiff).prodMk
      ((contDiff_levelRadius.comp (EuclideanSpace.proj (2 : Fin 3)).contDiff).smul
        (((Complex.ofRealCLM.contDiff.comp
          (contDiff_const.mul (EuclideanSpace.proj (1 : Fin 3)).contDiff)).mul
          contDiff_const).cexp))
  have hd : fderiv ℝ G x (EuclideanSpace.single 0 1) = (2 * π, 0) := by
    have hl : HasLineDerivAt ℝ G (2 * π, 0) x (EuclideanSpace.single 0 1) := by
      show HasDerivAt _ _ 0
      have e : (fun t : ℝ => G (x + t • EuclideanSpace.single 0 1)) = fun t => (2 * π * (x 0 + t),
          levelRadius (x 2) • Complex.exp ((2 * π * x 1 : ℝ) * Complex.I)) := by
        funext t
        simp [G]
      rw [e]
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (x 0)).const_mul (2 * π)
    rw [← (hG.differentiable (by simp) x).lineDeriv_eq_fderiv, hl.lineDeriv]
  have he : (Subtype.val : coreComplement τ → M) ∘ ι ∘ shellPoint = (τ ∘ cover) ∘ G := by
    funext y
    refine congrArg τ ?_
    refine Prod.ext ?_ ?_
    · simp [radialShift, shell, shellPoint, Skein.Torus.angleMap, cover, G]
    · simp only [radialShift, cover, G, levelRadius]
      rw [mul_div_assoc, id, div_self (norm_ne_zero_iff.2 (shell_snd_ne_zero _)), mul_one]
      simp only [shell, shellPoint, Skein.Torus.angleMap, Prod.snd_one, one_mul, smul_smul,
        Circle.coe_exp, Skein.Torus.coe_toHeight (Skein.ShellTip.height_squash_mem (y 2))]
  have hι : ContMDiff (𝓡 3) I ∞ (ι ∘ shellPoint) :=
    (contMDiff_coreShift hτ hi _).comp Skein.ShellTip.contMDiff_shellPoint
  rw [tangentMap_coverPoint hτ]
  show tangentMap I I Subtype.val (tangentMap (𝓡 3) I (ι ∘ shellPoint) ⟨x, _⟩) = _
  rw [← tangentMap_comp_at _ (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      (hι.mdifferentiableAt (by simp)), he,
    tangentMap_comp_at _ ((hτ.comp contMDiff_cover).mdifferentiableAt (by simp))
      (hG.differentiable (by simp) x).mdifferentiableAt, ← hd]
  simp only [tangentMap, mfderiv_eq_fderiv]
  rfl

variable (ho : IsOrientationPreserving orientation o τ)
  {C : Set (TangentBundle I M)}

include hτ hi ho in
/-- A link that holds a tip in the unit tube is isotopic off the core to one that holds a
crossing arc in the shell. -/
lemma exists_holdsArc_crossArc [Nonempty (coreComplement τ)] {σ : ℝ} (hσ : |σ| = 1)
    {L : FramedLink I (coreComplement τ)}
    (hL : HoldsArc (τ '' (univ ×ˢ ball 0 1)) C 1
      (fun ξ => tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ (tipBand σ ξ))
      (L.map contMDiff_subtype_val Subtype.val_injective
        (o.isOrientationPreserving_restrict (coreComplement τ)).injective_mfderiv)) :
    ∃ L' : FramedLink I (coreComplement τ), L.IsIsotopic L' ∧
      HoldsArc (cap (coreShift hτ hi (isRadialProfile_id.const_mul tipScale_pos)) 4)
        (tangentMap I I Subtype.val ⁻¹' C) 4
        (fun t => shellFramed I (coreShift hτ hi (isRadialProfile_id.const_mul tipScale_pos))
          (crossArc (0, 1 / 2) (-(σ / 2)) t)) L' := by
  set ι := coreShift hτ hi (isRadialProfile_id.const_mul tipScale_pos)
  set P : ℝ × ℝ → TangentBundle I M := fun p =>
    tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ (coverPoint (tipPath σ p) (2 * π, 0))
  have h0 : (fun t => P (0, t)) =
      (fun ξ => tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ (tipBand σ ξ)) ∘ tipReal := by
    funext t
    simp [P, tipPath, tipImag, tipBand]
  obtain ⟨L', hiso, hL'⟩ := exists_isIsotopic_of_arcFamily (o := o) (τ := τ)
    (isArcFamily_tipPath hτ hi (fun p => (ho p).bijective.injective) hσ) (fun s t _ =>
      apply_mem_coreComplement hτ.continuous hi (tipPath_snd_ne_zero hσ s t))
    (L := L) (C := C) ⟨hL.1, by
      rw [hL.2]
      show _ = C ∪ (fun t => P (0, t)) '' Ioo (-4) 4
      rw [h0, image_comp, tipReal_image]⟩
  refine ⟨L', hiso, ?_, ?_⟩
  · refine disjoint_left.2 ?_
    rintro x ⟨z, hz, rfl⟩ ⟨q, hq, e⟩
    refine disjoint_left.1 hL'.1 (mem_image_of_mem _ hz) ?_
    refine ⟨radialShift (fun r => tipScale * id r) (shell q), ⟨mem_univ _, ?_⟩,
      congrArg Subtype.val e⟩
    rw [mem_ball_zero_iff, norm_radialShift_snd (isRadialProfile_id.const_mul tipScale_pos)
      (shell_snd_ne_zero q), norm_shell_snd, id, tipScale, shellRadius,
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 13 / 19), Real.sqrt_lt' one_pos, one_pow,
      ← mul_div_assoc, div_lt_one q.2.2.1]
    simp only [Skein.Torus.Window.height, mem_ofPred_eq] at hq
    linarith
  · have hinj := injective_tangentMap (I := I) (J := I) Subtype.val_injective
      (o.isOrientationPreserving_restrict (coreComplement τ)).injective_mfderiv
    have h := hL'.2
    rw [FramedLink.support_map] at h
    have h1 : (fun t => P (1, t)) = tangentMap I I Subtype.val ∘
        fun t => shellFramed I ι (crossArc (0, 1 / 2) (-(σ / 2)) t) := by
      funext t
      rw [comp_apply, crossArc, tangentMap_val_shellFramed hτ hi]
      refine congrArg (fun q => tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ (coverPoint q (2 * π, 0))) ?_
      refine Prod.ext (by simp [tipPath]) ?_
      show (tipPath σ (1, t)).2 = levelRadius (legHeight t) •
        Complex.exp ((2 * π * (1 / 2 + progress t * -(σ / 2)) : ℝ) * Complex.I)
      rw [show 2 * π * (1 / 2 + progress t * -(σ / 2)) = π - σ * (π * progress t) by ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      apply Complex.ext <;> rcases (abs_eq zero_le_one).1 hσ with rfl | rfl <;>
        simp [tipPath, tipImag, tipReal, tipRadius, Real.cos_add, Real.sin_add]
    rw [← preimage_image_eq L'.support hinj, h]
    show _ ⁻¹' (C ∪ (fun t => P (1, t)) '' Ioo (-4) 4) = _
    rw [h1, image_comp, preimage_union, preimage_image_eq _ hinj]

variable {R : Type*} [CommRing R] {A : Rˣ} {W : Type*} [AddCommGroup W] [Module R W]
  (hA : IsUnit ((A : R) ^ 4 - 1))
  (G : SkeinModule (o.restrict (coreComplement τ)) R A →ₗ[R] W)
  (hdisc : ∀ x, G (coreUnion hτ hi ho R A (Skein.Torus.threaded A 0 1) x) =
    (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) • G x)
  (hframed : ∀ x, G (coreUnion hτ hi ho R A (Skein.Torus.threaded A 1 1) x) =
    (-(A : R) ^ 3) • G (coreUnion hτ hi ho R A (Skein.Torus.threaded A 1 0) x))

include hτ hi ho hA hdisc hframed in
/-- Links that differ by the side on which a standard tip passes the core have one value. -/
theorem apply_mk_eq_of_tipBand {L L' : FramedLink I (coreComplement τ)}
    (hL : HoldsArc (τ '' (univ ×ˢ ball 0 1)) C 1
      (fun ξ => tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ (tipBand 1 ξ))
      (L.map contMDiff_subtype_val Subtype.val_injective
        (o.isOrientationPreserving_restrict (coreComplement τ)).injective_mfderiv))
    (hL' : HoldsArc (τ '' (univ ×ˢ ball 0 1)) C 1
      (fun ξ => tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ (tipBand (-1) ξ))
      (L'.map contMDiff_subtype_val Subtype.val_injective
        (o.isOrientationPreserving_restrict (coreComplement τ)).injective_mfderiv)) :
    G (SkeinModule.mk _ R A L) = G (SkeinModule.mk _ R A L') := by
  have : Nonempty (coreComplement τ) :=
    ⟨⟨τ (1, 1), apply_mem_coreComplement hτ.continuous hi one_ne_zero⟩⟩
  obtain ⟨L₁, hi₁, h₁⟩ := exists_holdsArc_crossArc hτ hi ho (by norm_num) hL
  obtain ⟨L₂, hi₂, h₂⟩ := exists_holdsArc_crossArc hτ hi ho (by norm_num) hL'
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hi₁, SkeinModule.mk_eq_mk_of_isIsotopic hi₂]
  rw [show -((-1 : ℝ) / 2) = 1 / 2 by norm_num] at h₂
  have hs := contMDiff_coreShift hτ hi (isRadialProfile_id.const_mul tipScale_pos)
  have hbij := fun q => ((isOrientationPreserving_coreShift hτ hi ho
    (isRadialProfile_id.const_mul tipScale_pos)) q).bijective
  have : Nonempty (Torus × openUnitInterval) := ⟨(1, Skein.Torus.toHeight 0)⟩
  have hopen := Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hs.continuous
    (coreShift_injective hτ hi _) (IsOpenMap.of_nhds_le fun q =>
      (map_nhds_and_contMDiffAt_invFunOn isOpen_univ hs.contMDiffOn
        (coreShift_injective hτ hi _).injOn (mem_univ q) (hbij q)).1.ge)
  exact (Skein.ShellTip.apply_mk_crossArc_eq hopen hs
    (isOrientationPreserving_coreShift hτ hi ho _) hA
    (shellRelations_coreShift hτ hi ho tipScale_pos G hdisc hframed) h₂ h₁).symm

end Canon.SolidTorus

end

/-
The integral of the exponential of the exponent near a saddle.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.ExponentTaylor
import Canon.VolumeConjecture.Modularity.Proofs.Effective.LatticeHypotheses
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The core of the effective saddle estimate of a q-Pochhammer sum

At a saddle `z₀` with a plane `w ↦ z₀ + M w` on which the potential decreases, the real part of the
integral of the exponential of the exponent over the ball `|w|² ≤ R`, less its value at the saddle,
is at least an explicit share of the Gaussian integral, at every level from a given one on.  All
hypotheses are bounds of finitely many numbers attached to the saddle.

## Main definitions

* `VolumeConjecture.ModularityAux.CoreBudget`: the numbers of an estimate.

## Main results

* `VolumeConjecture.ModularityAux.le_re_setIntegral_exponent`: the estimate.
* `VolumeConjecture.ModularityAux.setIntegral_image_mulVec`: the integral in the variable `x`.
-/

noncomputable section

open MeasureTheory Finset Matrix VolumeConjecture.Expansion
open scoped Real

namespace VolumeConjecture.ModularityAux

variable {n : ℕ}

/-- The numbers of an estimate: the decay `decay` of the potential and `rate` of the bound of the
exponential, bounds of the forms, the shares `share` of the square of the imaginary part and the
parameters of the tails. -/
structure CoreBudget (m : ℕ) where
  /-- The bounds of the arguments. -/
  term : Fin m → CoreTerm
  /-- The decay of the potential on the plane. -/
  decay : ℝ
  /-- The decay of the bound of the exponential. -/
  rate : ℝ
  /-- The square of the radius of the ball. -/
  radiusSq : ℝ
  /-- The error of the real part of the Hessian form. -/
  hessRe : ℝ
  /-- The error of the imaginary part of the Hessian form. -/
  hessIm : ℝ
  /-- The bound of the real part of the quadratic form of order `N⁰`. -/
  quadRe : ℝ
  /-- The bound of its imaginary part. -/
  quadIm : ℝ
  /-- The share of the linear form. -/
  shareLinear : ℝ
  /-- The share of the cubic form. -/
  shareCubic : ℝ
  /-- The share of the constant. -/
  shareConst : ℝ
  /-- The share of the quadratic forms. -/
  shareQuad : ℝ
  /-- The shares of the fourth powers. -/
  shareQuartic : Fin m → ℝ
  /-- The shares of the lengths. -/
  shareLength : Fin m → ℝ
  /-- The free share of the tail of the main term outside the ball. -/
  tail : ℝ
  /-- The free share of the tail of the bound outside the ball. -/
  tailBound : ℝ
  /-- The orders of the moments of the tail of the main term. -/
  order : Fin m → ℕ
  /-- The orders of the moments of the tail of the bound. -/
  orderBound : Fin m → ℕ

namespace CoreBudget

variable {D : DilogData n} (C : CoreBudget D.numTerms)

/-- The validity of the numbers at a saddle for a plane, apart from the bound of the potential. -/
structure Holds (z₀ : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (N₀ : ℝ) : Prop where
  term : ∀ j, (C.term j).Holds D z₀ M N₀ C.radiusSq j
  radiusSq_nonneg : 0 ≤ C.radiusSq
  rate_pos : 0 < C.rate
  rate_le : C.rate + sqSum (fun a => (linearVec D z₀ M a).re) / N₀ + decayLoss D C.term N₀ ≤
    C.decay
  hessRe_nonneg : 0 ≤ C.hessRe
  hessIm_nonneg : 0 ≤ C.hessIm
  hessRe_le : ∀ w, |(D.lineDeriv2 z₀ (planeVec M w)).re + sqSum w| ≤ C.hessRe * sqSum w
  hessIm_le : ∀ w, |(D.lineDeriv2 z₀ (planeVec M w)).im| ≤ C.hessIm * sqSum w
  quadRe_nonneg : 0 ≤ C.quadRe
  quadIm_nonneg : 0 ≤ C.quadIm
  quadRe_le : ∀ w, |(quadExtra D z₀ M w).re| ≤ C.quadRe * sqSum w
  quadIm_le : ∀ w, |(quadExtra D z₀ M w).im| ≤ C.quadIm * sqSum w
  shareLinear_pos : 0 < C.shareLinear
  shareLinear_le :
    sqSum (fun a => (linearVec D z₀ M a).im) ≤ C.rate * N₀ * C.shareLinear ^ 2
  shareCubic_pos : 0 < C.shareCubic
  shareCubic_le : ∑ x, ∑ y, ∑ z, ∑ x', ∑ y', ∑ z',
    cubicTensor D z₀ M x y z * cubicTensor D z₀ M x' y' z' *
      gaussianWeight [x, y, z, x', y', z'] ≤ C.rate ^ 3 * N₀ * C.shareCubic ^ 2
  shareConst_pos : 0 < C.shareConst
  shareConst_le : slabConst D C.term N₀ ≤ C.shareConst
  shareQuad_pos : 0 < C.shareQuad
  shareQuad_le : (n : ℝ) * (n + 2) * (C.hessIm / 2 + C.quadIm / N₀) ^ 2 ≤
    (C.rate * C.shareQuad) ^ 2
  shareQuartic_pos : ∀ j, 0 < C.shareQuartic j
  shareQuartic_le : ∀ j, 105 * (quarticCoeff D C.term j * (C.term j).sq ^ 2) ^ 2 ≤
    (C.rate ^ 2 * N₀ * C.shareQuartic j) ^ 2
  shareLength_pos : ∀ j, 0 < C.shareLength j
  shareLength_le : ∀ j, cubicCoeff D C.term N₀ j ^ 2 * (C.term j).sq ≤
    C.rate * N₀ * C.shareLength j ^ 2
  tail_pos : 0 < C.tail
  tail_le : C.tail ≤ 1
  tailBound_pos : 0 < C.tailBound
  tailBound_le : C.tailBound ≤ 1

/-- The share of the Gaussian integral that is lost, at levels from `N₀` on. -/
def loss (N₀ : ℝ) : ℝ :=
  slabConst D C.term N₀ + C.hessRe / 2 * n + C.quadRe * n / N₀ +
    3 * (∑ j, quarticCoeff D C.term j * (C.term j).sq ^ 2) / N₀ +
    tailShare n N₀ C.radiusSq C.tail (fun j => (C.term j).sqRe) (fun j => (C.term j).slab) C.order +
    Real.exp (ballConst D C.term N₀) * Real.sqrt (1 / C.rate) ^ n *
      ((C.shareLinear + C.shareCubic + C.shareConst + C.shareQuad + ∑ j, C.shareQuartic j +
          ∑ j, C.shareLength j) ^ 2 / 2 +
        tailShare n (C.rate * N₀) C.radiusSq C.tailBound (fun j => (C.term j).sqRe)
          (fun j => (C.term j).slab) C.orderBound)

end CoreBudget

variable (D : DilogData n)

/-- The displaced arguments lie in the strip over the ball. -/
theorem mem_strip_of_holds {z₀ : Fin n → ℂ} {M : Matrix (Fin n) (Fin n) ℂ}
    {T : Fin D.numTerms → CoreTerm} {N₀ R : ℝ} (hT : ∀ j, (T j).Holds D z₀ M N₀ R j)
    (hN₀ : 0 < N₀) {N : ℕ} (hNN : N₀ ≤ N) {w : Fin n → ℝ} (hw : sqSum w ≤ R) :
    ∀ j, (D.term j).arg (z₀ + planeVec M w) + (D.term j).shift / N ∈ Canon.FiveTwo.strip := by
  intro j
  have h := hT j
  have hN' : (0 : ℝ) < N := hN₀.trans_le hNN
  have := (h.ball_bounds (t := (D.term j).arg (z₀ + planeVec M w) + (D.term j).shift / N)
    (r := ((D.term j).shift).re / N) (d := (∑ a, planeDir D M j a * w a).re)
    (by rw [abs_div, abs_of_pos hN']; exact div_le_div_of_nonneg_left (abs_nonneg _) hN₀ hNN)
    (abs_re_sum_le _ w h.sqRe_le h.re_nonneg h.re_le hw)
    (by simp [arg_add, sum_coeff_mul_planeVec, Complex.div_natCast_re])).1
  simpa [Canon.FiveTwo.strip] using this

/-- **The core of the effective saddle estimate.** -/
theorem le_re_setIntegral_exponent (hn : 0 < n) {z₀ : Fin n → ℂ} {M : Matrix (Fin n) (Fin n) ℂ}
    {N₀ : ℝ} (hN₀ : 32 ≤ N₀) (C : CoreBudget D.numTerms) (hC : C.Holds z₀ M N₀)
    (hcrit : ∀ u, D.lineDeriv z₀ u = 0)
    (hform : ∀ w, sqSum w ≤ C.radiusSq → (D.potential (z₀ + planeVec M w)).re ≤
      (D.potential z₀).re - C.decay / 2 * sqSum w)
    {N : ℕ} (hN : N₀ ≤ N) :
    (1 - C.loss N₀) * Real.sqrt (2 * π / N) ^ n ≤
      (∫ w in {w | sqSum w ≤ C.radiusSq},
        Complex.exp (D.exponent N (z₀ + planeVec M w) - D.exponent N z₀)).re := by
  have h0 : (0 : ℝ) < N₀ := by linarith
  have hN32 : 32 ≤ N := Nat.cast_le.1 ((by exact_mod_cast hN₀ : ((32 : ℕ) : ℝ) ≤ N₀).trans hN)
  have hψ : ContinuousOn (fun w => D.exponent N (z₀ + planeVec M w) - D.exponent N z₀)
      {w | sqSum w ≤ C.radiusSq} := by
    refine (((DilogData.differentiableOn_exponent (D := D) (by omega)).continuousOn).comp
      (continuous_const.add ?_).continuousOn fun w hw => ?_).sub continuousOn_const
    · exact continuous_pi fun i => by
        simp only [planeVec, Matrix.mulVec, dotProduct]
        fun_prop
    · exact mem_strip_of_holds D hC.term h0 hN hw
  have hβ : ∀ w : Fin n → ℝ, sqSum w ≤ C.radiusSq → _ := fun w hw =>
    re_exponent_le D hC.term h0 hN32 hN hw (hform w hw)
  refine le_of_eq_of_le ?_ (le_re_setIntegral_ball (ι := Fin D.numTerms) hn h0 hN hC.radiusSq_nonneg
    hψ (κ := C.rate) (l := fun a => (linearVec D z₀ M a).re) hC.rate_pos
    (le_sub_iff_add_le.2 hC.rate_le) hβ
    (p := planeDir D M) (δ := fun j => (C.term j).slab) (P := fun j => (C.term j).sq)
    (Pr := fun j => (C.term j).sqRe) (fun j => (hC.term j).slab_pos) (fun j => (hC.term j).sq_le)
    (fun j => (hC.term j).sqRe_le) (e₀ := slabConst D C.term N₀) (a := C.hessRe / 2)
    (b := C.quadRe) (g := quarticCoeff D C.term) ?_ (by linarith [hC.hessRe_nonneg])
    hC.quadRe_nonneg ?_
    (fun w hw hs => exponent_even_le D hC.term h0 hN32 hN hcrit hw hs (hC.hessRe_le w)
      (hC.quadRe_le w))
    (fun w hw hs => abs_im_exponent_le D hC.term h0 hN32 hN hcrit hw hs (hC.hessIm_le w)
      (hC.quadIm_le w))
    (by linarith [hC.hessIm_nonneg]) hC.quadIm_nonneg hC.shareLinear_pos hC.shareLinear_le
    hC.shareCubic_pos hC.shareCubic_le hC.shareConst_pos hC.shareConst_le hC.shareQuad_pos
    hC.shareQuad_le hC.shareQuartic_pos hC.shareQuartic_le hC.shareLength_pos hC.shareLength_le
    hC.tail_pos hC.tail_le hC.tailBound_pos hC.tailBound_le C.order C.orderBound)
  · rw [CoreBudget.loss]
  · exact sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (add_nonneg
      (div_nonneg (hC.term j).derivBound_nonneg (by positivity))
      (div_nonneg (mul_nonneg (mul_nonneg (hC.term j).quarticBound_nonneg (by norm_num))
        (Even.pow_nonneg ⟨2, rfl⟩ _)) (by positivity)))
  · exact fun j => mul_nonneg (mul_nonneg (abs_nonneg _) (hC.term j).quarticBound_nonneg)
      (by norm_num)

/-- The integral over the image `x = x₀ + B w` of a set of `w`. -/
theorem setIntegral_image_mulVec {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0)
    (x₀ : Fin n → ℝ) {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) (f : (Fin n → ℝ) → ℂ) :
    ∫ x in (fun w => x₀ + B *ᵥ w) '' S, f x = |B.det| • ∫ w in S, f (x₀ + B *ᵥ w) := by
  have hinj : Set.InjOn (fun w => x₀ + B *ᵥ w) S := fun u _ v _ h =>
    Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det B).2 (Ne.isUnit hB))
      (add_left_cancel h)
  have hd : ∀ w ∈ S, HasFDerivWithinAt (fun w => x₀ + B *ᵥ w)
      (Matrix.toLin' B).toContinuousLinearMap S w := fun w _ =>
    ((Matrix.toLin' B).toContinuousLinearMap.hasFDerivAt.const_add x₀).hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS hd hinj,
    ← integral_smul]
  simp [ContinuousLinearMap.det, LinearMap.det_toLin']

end VolumeConjecture.ModularityAux

end

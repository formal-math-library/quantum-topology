/-
Tests for the involution of a lens space by complex conjugation.
-/
import Canon.Lemmas.Links3.BranchedCover.LensSpaceConj
import Canon.Manifold3.BranchedCover.Sanity
import Canon.Published3.BranchedCover.LensSpaceInvolution

/-!
# Tests for the involution of a lens space

* It sends the class of `(z, w)` to that of `(z̄, w̄)`, is an involution and is never the identity.
* It fixes the classes of real points, and in `L(2, 1)` also the class of `(i, 0)`.
* The quotient of `L(3, 1)` is the 3-sphere, branched along a trefoil, the two-bridge knot `b(3,
  1)`.
-/

namespace Published3.LensSpaceInvolutionSanity

open Metric Manifold3

variable {p : ℕ} {q : ℤ} {x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}

/-- The class of `(z, w)` goes to the class of `(z̄, w̄)`. -/
theorem lensSpaceInvolution_mk (h0 : y.1 0 = starRingEnd ℂ (x.1 0))
    (h1 : y.1 1 = starRingEnd ℂ (x.1 1)) :
    lensSpaceInvolution p q (LensSpace.mk p q x) = LensSpace.mk p q y :=
  congrArg (LensSpace.mk p q) (ComplexSphere.ext h0.symm h1.symm)

theorem involutive_lensSpaceInvolution : Function.Involutive (lensSpaceInvolution p q) :=
  (lensSpaceInvolution p q).left_inv

/-- The class of a point with real coordinates is fixed. -/
theorem lensSpaceInvolution_mk_of_im_eq_zero (h0 : (x.1 0).im = 0) (h1 : (x.1 1).im = 0) :
    lensSpaceInvolution p q (LensSpace.mk p q x) = LensSpace.mk p q x :=
  lensSpaceInvolution_mk (Complex.conj_eq_iff_im.2 h0).symm (Complex.conj_eq_iff_im.2 h1).symm

/-- In `L(2, 1)` the class of `(i, 0)` is fixed. -/
theorem lensSpaceInvolution_mk_I : lensSpaceInvolution 2 1
    (LensSpace.mk 2 1 (ComplexSphere.mk Complex.I 0 (by simp))) =
      LensSpace.mk 2 1 (ComplexSphere.mk Complex.I 0 (by simp)) := by
  rw [lensSpaceInvolution_mk (y := ComplexSphere.mk (-Complex.I) 0 (by simp)) (by simp) (by simp)]
  refine Quotient.sound ⟨1, ?_, by simp⟩
  simp only [ComplexSphere.mk_zero, zpow_one]
  rw [Circle.coe_exp_two_pi_div_two]
  ring

/-- The involution is not the identity: it moves the class of `(1, i) / √2`. -/
theorem exists_lensSpaceInvolution_ne : ∃ e, lensSpaceInvolution p q e ≠ e := by
  have h2 : (√2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by rw [inv_pow, Real.sq_sqrt zero_le_two, one_div]
  have h0 : (√2)⁻¹ ≠ (0 : ℝ) := fun h => by norm_num [h] at h2
  have hx : ‖(((√2)⁻¹ : ℝ) : ℂ)‖ ^ 2 + ‖(((√2)⁻¹ : ℝ) : ℂ) * Complex.I‖ ^ 2 = 1 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, h2]
    norm_num
  refine ⟨LensSpace.mk p q (ComplexSphere.mk _ _ hx), fun h => ?_⟩
  obtain ⟨k, h3, h4⟩ := Quotient.exact h
  have h5 : Circle.exp (2 * Real.pi / p) ^ k = 1 := by
    have h6 : (((√2)⁻¹ : ℝ) : ℂ) =
        (Circle.exp (2 * Real.pi / p) ^ k : Circle) * starRingEnd ℂ (((√2)⁻¹ : ℝ) : ℂ) := h3
    rw [Complex.conj_ofReal] at h6
    exact Circle.ext (mul_right_cancel₀ (Complex.ofReal_ne_zero.2 h0)
      (h6.symm.trans (one_mul _).symm))
  have h6 : Circle.exp (2 * Real.pi / p) ^ (q * k) = 1 := by
    rw [mul_comm q, zpow_mul, h5, one_zpow]
  have h7 : (((√2)⁻¹ : ℝ) : ℂ) * Complex.I = (Circle.exp (2 * Real.pi / p) ^ (q * k) : Circle) *
      starRingEnd ℂ ((((√2)⁻¹ : ℝ) : ℂ) * Complex.I) := h4
  rw [h6, map_mul, Complex.conj_ofReal, Circle.coe_one, one_mul, Complex.conj_I, mul_neg,
    self_eq_neg, mul_eq_zero] at h7
  exact h7.elim (Complex.ofReal_ne_zero.2 h0) Complex.I_ne_zero

/-- **The quotient of `L(3, 1)` is the 3-sphere, branched along a trefoil.** -/
theorem exists_isDoubleBranchedCover_trefoil :
    ∃ P : LensSpace 3 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ e e', P e = P e' ↔ e' = e ∨ e' = lensSpaceInvolution 3 1 e) ∧
        IsDoubleBranchedCover P {y | ∃ t : ℝ,
          (y.1 0 : ℂ) + (y.1 1 : ℂ) * Complex.I = Complex.exp (2 * t * Complex.I) / (√2 : ℝ) ∧
          (y.1 2 : ℂ) + (y.1 3 : ℂ) * Complex.I = Complex.exp (-3 * t * Complex.I) / (√2 : ℝ)} := by
  refine ⟨TrefoilCover.lensTrefoilMap ∘ TrefoilCover.lensTurn, fun e e' => ?_, ?_⟩
  · have h : TrefoilCover.lensTurn (lensSpaceInvolution 3 1 e) =
        TrefoilCover.lensInvolution (TrefoilCover.lensTurn e) := by
      obtain ⟨x, rfl⟩ := TrefoilCover.exists_mk_eq e
      exact TrefoilCover.lensTurn_conj (y := sphereConj x) rfl rfl
    refine (TrefoilCover.lensTrefoilMap_eq_iff _ _).trans ?_
    rw [← h, TrefoilCover.lensTurn.injective.eq_iff, TrefoilCover.lensTurn.injective.eq_iff]
  · refine IsDoubleBranchedCover.comp_homeomorph ?_ TrefoilCover.lensTurn
    have hset : {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ∃ t : ℝ,
        (y.1 0 : ℂ) + (y.1 1 : ℂ) * Complex.I = Complex.exp (2 * t * Complex.I) / (√2 : ℝ) ∧
        (y.1 2 : ℂ) + (y.1 3 : ℂ) * Complex.I = Complex.exp (-3 * t * Complex.I) / (√2 : ℝ)} =
        TrefoilCover.lensTrefoilMap '' {e | TrefoilCover.lensInvolution e = e} := by
      rw [TrefoilCover.image_lensTrefoilMap_fixed]
      ext y
      exact (BranchedCover.exists_sqrt_two_mul_sq_iff _ _).symm
    rw [hset]
    exact isDoubleBranchedCover_iff_sq.2
      ⟨fun _ hx => TrefoilCover.isEvenlyCovered_lensTrefoilMap hx,
        fun _ hb => TrefoilCover.exists_charts_sq_lensTrefoilMap hb⟩

end Published3.LensSpaceInvolutionSanity

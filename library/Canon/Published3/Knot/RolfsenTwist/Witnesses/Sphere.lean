/-
The Rolfsen twists of the three-sphere along a great circle.
-/
import Canon.Lemmas.Knot.Stereographic
import Canon.Published3.Knot.RolfsenTwist.Witnesses.Wedge

/-!
# Twists along a great circle

In the sphere `S³ ⊂ ℂ²` the map `(z₁, z₂) ↦ (e^{i n arg z₂} z₁, z₂)` is a Rolfsen twist of order `n`
along the circle `z₂ = 0`, for the chart given by stereographic projection.

## Main results

* `Published3.RolfsenTwist.isRolfsenTwist_sphereTwist`
-/

open Complex Topology
open scoped Real

namespace Published3.RolfsenTwist

open TwistAngle

/-- The chart of the three-sphere given by stereographic projection. -/
noncomputable def sphereChart (p : ℂ × ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Knot.stereoInv !₂[p.1.re, p.1.im, p.2]

theorem isOpenEmbedding_sphereChart : IsOpenEmbedding sphereChart := by
  let e : ℂ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun p => !₂[p.1.re, p.1.im, p.2]
      invFun := fun x => (⟨x 0, x 1⟩, x 2)
      left_inv := fun p => rfl
      right_inv := fun x => by ext i; fin_cases i <;> rfl
      continuous_toFun := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        fin_cases i
        exacts [continuous_re.comp continuous_fst, continuous_im.comp continuous_fst,
          continuous_snd]
      continuous_invFun := by
        refine Continuous.prodMk ?_ (by fun_prop)
        exact equivRealProdCLM.symm.continuous.comp (by fun_prop :
          Continuous fun x : EuclideanSpace ℝ (Fin 3) => (x 0, x 1)) }
  exact Knot.isOpenEmbedding_stereoInv.comp e.isOpenEmbedding

/-- The point `(u z₁, z₂)` of `ℂ² = ℝ⁴`, for the point `(z₁, z₂)`. -/
noncomputable def mulFst (u : ℂ) (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[(u * ⟨y 0, y 1⟩).re, (u * ⟨y 0, y 1⟩).im, y 2, y 3]

theorem mulFst_mulFst (u v : ℂ) (y : EuclideanSpace ℝ (Fin 4)) :
    mulFst u (mulFst v y) = mulFst (u * v) y := by
  have h : (⟨(mulFst v y) 0, (mulFst v y) 1⟩ : ℂ) = v * ⟨y 0, y 1⟩ := rfl
  unfold mulFst at h ⊢
  rw [h, mul_assoc]
  rfl

theorem mulFst_one (y : EuclideanSpace ℝ (Fin 4)) : mulFst 1 y = y := by
  unfold mulFst
  rw [one_mul]
  ext i
  fin_cases i <;> rfl

theorem norm_mulFst {u : ℂ} (hu : ‖u‖ = 1) (y : EuclideanSpace ℝ (Fin 4)) :
    ‖mulFst u y‖ = ‖y‖ := by
  have h : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := Complex.sq_norm u
    rw [hu, normSq_apply] at this
    linarith
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Knot.norm_sq_eq_sum_four,
    Knot.norm_sq_eq_sum_four]
  simp [mulFst]
  linear_combination (y 0 ^ 2 + y 1 ^ 2) * h

/-- The second complex coordinate of a point of `ℂ² = ℝ⁴`. -/
noncomputable def sndCoord (y : EuclideanSpace ℝ (Fin 4)) : ℂ := ⟨y 2, y 3⟩

/-- The map `(z₁, z₂) ↦ (e^{i n arg z₂} z₁, z₂)` of the three-sphere. -/
noncomputable def sphereTurn (n : ℤ) (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨mulFst (exp (arg (sndCoord y) * I) ^ n) y, by
    rw [mem_sphere_zero_iff_norm, norm_mulFst, norm_eq_of_mem_sphere]
    rw [norm_zpow, norm_exp_ofReal_mul_I, one_zpow]⟩

theorem sphereTurn_sphereTurn (n m : ℤ) (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphereTurn n (sphereTurn m y) = sphereTurn (n + m) y := by
  apply Subtype.ext
  change mulFst (exp (arg (sndCoord y) * I) ^ n) (mulFst (exp (arg (sndCoord y) * I) ^ m) y) = _
  rw [mulFst_mulFst, ← zpow_add₀ (exp_ne_zero _)]
  rfl

theorem sphereTurn_zero (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphereTurn 0 y = y := by
  apply Subtype.ext
  change mulFst (exp (arg (sndCoord y) * I) ^ (0 : ℤ)) y = y
  rw [zpow_zero, mulFst_one]

/-- The bijection `(z₁, z₂) ↦ (e^{i n arg z₂} z₁, z₂)` of the three-sphere. -/
noncomputable def sphereTwist (n : ℤ) :
    Equiv.Perm (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  toFun := sphereTurn n
  invFun := sphereTurn (-n)
  left_inv y := by rw [sphereTurn_sphereTurn, neg_add_cancel, sphereTurn_zero]
  right_inv y := by rw [sphereTurn_sphereTurn, add_neg_cancel, sphereTurn_zero]

/-- The second complex coordinate vanishes on the circle only. -/
theorem sndCoord_ne_zero {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ∉ sphereChart '' modelCircle) : sndCoord y ≠ 0 := by
  intro h
  have h2 : y.1 2 = 0 := congrArg re h
  have h3 : y.1 3 = 0 := congrArg im h
  have h1 := norm_eq_of_mem_sphere y
  have h4 := Knot.norm_sq_eq_sum_four y.1
  rw [h1, h2, h3] at h4
  have h5 : ‖(⟨y.1 0, y.1 1⟩ : ℂ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, normSq_mk]
    linarith
  refine hy ⟨(⟨y.1 0, y.1 1⟩, 0), ⟨h5, rfl⟩, Subtype.ext ?_⟩
  unfold sphereChart
  rw [Knot.stereoInv_of_norm_eq_one]
  · ext i
    fin_cases i
    exacts [rfl, rfl, h2.symm, h3.symm]
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Knot.norm_sq_eq_sum_three]
    change y.1 0 ^ 2 + y.1 1 ^ 2 + 0 ^ 2 = 1 ^ 2
    linarith

theorem continuousOn_sphereTwist (n : ℤ) :
    ContinuousOn (sphereTwist n) (sphereChart '' modelCircle)ᶜ := by
  have hs : Continuous fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => sndCoord y :=
    equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous fun y :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (y.1 2, y.1 3))
  have hf : Continuous fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (⟨y.1 0, y.1 1⟩ : ℂ) :=
    equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous fun y :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (y.1 0, y.1 1))
  have hu : ContinuousOn (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      exp (arg (sndCoord y) * I) ^ n) (sphereChart '' modelCircle)ᶜ := by
    have h1 : ContinuousOn (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        sndCoord y / ‖sndCoord y‖) (sphereChart '' modelCircle)ᶜ :=
      hs.continuousOn.div (continuous_ofReal.comp hs.norm).continuousOn fun y hy =>
        ofReal_ne_zero.2 (norm_ne_zero_iff.2 (sndCoord_ne_zero hy))
    refine (h1.congr fun y hy => ?_).zpow₀ n fun y _ => Or.inl (exp_ne_zero _)
    rw [eq_div_iff (ofReal_ne_zero.2 (norm_ne_zero_iff.2 (sndCoord_ne_zero hy))), mul_comm]
    exact norm_mul_exp_arg_mul_I _
  have hm := hu.mul hf.continuousOn
  refine IsInducing.subtypeVal.continuousOn_iff.2 ((PiLp.continuous_toLp 2 _).comp_continuousOn
    (continuousOn_pi.2 fun i => ?_))
  fin_cases i
  · exact continuous_re.comp_continuousOn hm
  · exact continuous_im.comp_continuousOn hm
  · exact (by fun_prop : Continuous fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      y.1 2).continuousOn
  · exact (by fun_prop : Continuous fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      y.1 3).continuousOn

theorem sphereChart_apply (p : ℂ × ℝ) : (sphereChart p : EuclideanSpace ℝ (Fin 4)) =
    !₂[2 * p.1.re / (‖p.1‖ ^ 2 + p.2 ^ 2 + 1), 2 * p.1.im / (‖p.1‖ ^ 2 + p.2 ^ 2 + 1),
      2 * p.2 / (‖p.1‖ ^ 2 + p.2 ^ 2 + 1),
      (‖p.1‖ ^ 2 + p.2 ^ 2 - 1) / (‖p.1‖ ^ 2 + p.2 ^ 2 + 1)] := by
  have h : ‖(!₂[p.1.re, p.1.im, p.2] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = ‖p.1‖ ^ 2 + p.2 ^ 2 := by
    rw [Knot.norm_sq_eq_sum_three, Complex.sq_norm, normSq_apply]
    change p.1.re ^ 2 + p.1.im ^ 2 + p.2 ^ 2 = _
    ring
  rw [sphereChart, Knot.stereoInv_apply, h]
  rfl

/-- On the circle the second complex coordinate vanishes. -/
theorem sndCoord_of_mem {p : ℂ × ℝ} (hp : p ∈ modelCircle) : sndCoord (sphereChart p) = 0 := by
  rw [sndCoord, sphereChart_apply, hp.1, hp.2]
  apply Complex.ext
  · change 2 * 0 / _ = (0 : ℝ)
    rw [mul_zero, zero_div]
  · change (1 ^ 2 + 0 ^ 2 - 1) / _ = (0 : ℝ)
    rw [show (1 : ℝ) ^ 2 + 0 ^ 2 - 1 = 0 by norm_num, zero_div]

/-- In the chart the argument of the second coordinate is a right angle minus the meridian angle. -/
theorem exp_arg_sndCoord {p : ℂ × ℝ} (hp : p ∉ modelCircle) :
    exp (arg (sndCoord (sphereChart p)) * I) = exp ((π / 2 - meridianAngle p : ℝ) * I) := by
  set w : ℂ := ⟨‖p.1‖ ^ 2 + p.2 ^ 2 - 1, 2 * p.2⟩ with hw
  have hw0 : w ≠ 0 := mk_ne_zero (norm_nonneg _) (pair_ne hp)
  have h1 : sndCoord (sphereChart p) =
      ((‖p.1‖ ^ 2 + p.2 ^ 2 + 1)⁻¹ : ℝ) * (I * starRingEnd ℂ w) := by
    rw [sndCoord, sphereChart_apply]
    apply Complex.ext
    · rw [re_ofReal_mul, I_mul_re, conj_im]
      change 2 * p.2 / _ = _ * - -(2 * p.2)
      rw [neg_neg, div_eq_inv_mul]
    · rw [im_ofReal_mul, I_mul_im, conj_re]
      exact div_eq_inv_mul _ _
  rw [h1, arg_real_mul _ (by positivity)]
  have h2 := norm_mul_exp_arg_mul_I w
  have h3 := norm_mul_exp_arg_mul_I (I * starRingEnd ℂ w)
  have h4 : ‖I * starRingEnd ℂ w‖ = ‖w‖ := by
    rw [norm_mul, norm_I, one_mul, RCLike.norm_conj]
  have h5 : exp ((π / 2 - meridianAngle p : ℝ) * I) = I * starRingEnd ℂ (exp (arg w * I)) := by
    rw [← exp_conj, map_mul, conj_ofReal, conj_I, ofReal_sub, sub_mul, sub_eq_add_neg, exp_add]
    congr 1
    · push_cast
      exact exp_pi_div_two_mul_I
    · rw [mul_neg]
      rfl
  rw [h5]
  apply mul_left_cancel₀ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw0))
  rw [← h4, h3, h4, mul_left_comm]
  conv_lhs => rw [← h2]
  rw [map_mul, conj_ofReal]

/-- The bijection `(z₁, z₂) ↦ (e^{i n arg z₂} z₁, z₂)` of the three-sphere is a Rolfsen twist of
order `n` along the circle `z₂ = 0`. -/
theorem isRolfsenTwist_sphereTwist (n : ℤ) : IsRolfsenTwist sphereChart n (sphereTwist n) := by
  refine ⟨isOpenEmbedding_sphereChart, fun y hy => ?_, continuousOn_sphereTwist n, ?_,
    fun _ => n * (π / 2), n * (π / 2), continuousOn_const, tendsto_const_nhds, fun p hp => ?_⟩
  · apply Subtype.ext
    change mulFst (exp (arg (sndCoord y) * I) ^ n) y = y
    by_cases h : y.1 3 = 1
    · -- the point at infinity
      have h1 := Knot.norm_sq_eq_sum_four y.1
      rw [norm_eq_of_mem_sphere, h] at h1
      have h2 : y.1 0 = 0 := by nlinarith [sq_nonneg (y.1 0), sq_nonneg (y.1 1), sq_nonneg (y.1 2)]
      have h3 : y.1 1 = 0 := by nlinarith [sq_nonneg (y.1 0), sq_nonneg (y.1 1), sq_nonneg (y.1 2)]
      have h4 : (⟨y.1 0, y.1 1⟩ : ℂ) = 0 := Complex.ext h2 h3
      rw [mulFst, h4, mul_zero]
      ext i
      fin_cases i
      exacts [h2.symm, h3.symm, rfl, rfl]
    · -- a point of the circle
      have h1 : sphereChart (⟨Knot.stereoProj y 0, Knot.stereoProj y 1⟩, Knot.stereoProj y 2) =
          y := by
        refine Subtype.ext (Eq.trans ?_ (Knot.stereoInv_stereoProj (norm_eq_of_mem_sphere y) h))
        rw [sphereChart]
        congr 2
        ext i
        fin_cases i <;> rfl
      set p : ℂ × ℝ := (⟨Knot.stereoProj y 0, Knot.stereoProj y 1⟩, Knot.stereoProj y 2)
      have hp : p ∈ modelCircle := by_contra fun hp => hy ⟨p, hp, h1⟩
      rw [← h1, sndCoord_of_mem hp, arg_zero, ofReal_zero, zero_mul, exp_zero, one_zpow, mulFst_one]
  · exact continuousOn_sphereTwist (-n)
  · apply Subtype.ext
    have h : exp ((n * (π / 2) - n * meridianAngle p : ℝ) * I) =
        exp (arg (sndCoord (sphereChart p)) * I) ^ n := by
      rw [exp_arg_sndCoord hp, ← exp_int_mul]
      push_cast
      ring_nf
    rw [h]
    have hu : ‖exp (arg (sndCoord (sphereChart p)) * I) ^ n‖ = 1 := by
      rw [norm_zpow, norm_exp_ofReal_mul_I, one_zpow]
    change mulFst (exp (arg (sndCoord (sphereChart p)) * I) ^ n) (sphereChart p) = _
    set u := exp (arg (sndCoord (sphereChart p)) * I) ^ n
    rw [sphereChart_apply, sphereChart_apply, norm_mul, hu, one_mul]
    ext i
    fin_cases i
    · simp [mulFst]
      ring
    · simp [mulFst]
      ring
    · rfl
    · rfl

end Published3.RolfsenTwist

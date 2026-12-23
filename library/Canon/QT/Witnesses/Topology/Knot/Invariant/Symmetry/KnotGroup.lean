import Canon.Topology.Knot.Invariant.Symmetry.KnotGroup

open Function Set Real

local notation "ℝ³" =>
  EuclideanSpace ℝ (Fin 3)

theorem ParametrizedKnot.FigureEightModel.im_eq_of_re_eq (p q r : ℝ) (hq : p ^ 2 + q ^ 2 = 1)
    (hr : p ^ 2 + r ^ 2 = 1) (hdouble : p * q = p * r)
    (htriple : 3 * p ^ 2 * q - q ^ 3 = 3 * p ^ 2 * r - r ^ 3) : q = r := by
  linear_combination 4 * p * hdouble - htriple - q * hq + r * hr

theorem ParametrizedKnot.FigureEightModel.eq_of_re_eq (A B : ℂ) (hA : ‖A‖ = 1) (hB : ‖B‖ = 1)
    (hre : A.re = B.re) (hsq : (A ^ 2).im = (B ^ 2).im) (hcube : A ^ 3 = B ^ 3) : A = B := by
  have key : ∀ C : ℂ, ‖C‖ = 1 → C.re ^ 2 + C.im ^ 2 = 1 := fun C hC => by
    have e := Complex.normSq_eq_norm_sq C
    rw [hC, one_pow, Complex.normSq_apply] at e
    linear_combination e
  refine Complex.ext hre
    (ParametrizedKnot.FigureEightModel.im_eq_of_re_eq A.re A.im B.im (key A hA) ?_ ?_ ?_)
  · rw [hre]
    exact key B hB
  · have e := hsq
    simp only [sq, Complex.mul_im] at e
    rw [← hre] at e
    linear_combination e / 2
  · have e := congrArg Complex.im hcube
    simp only [pow_three, Complex.mul_re, Complex.mul_im] at e
    rw [← hre] at e
    linear_combination e

noncomputable def ParametrizedKnot.figureEightKnot :
    ParametrizedKnot where
  toFun u := !₂[(2 + ((u ^ 2 : Circle) : ℂ).re) * ((u ^ 3 : Circle) : ℂ).re,
    (2 + ((u ^ 2 : Circle) : ℂ).re) * ((u ^ 3 : Circle) : ℂ).im, ((u ^ 4 : Circle) : ℂ).im]
  injective' z w h := by
    -- A positive radius and a point of the circle are determined by their product.
    have circ : ∀ x : Circle, (x : ℂ).re ^ 2 + (x : ℂ).im ^ 2 = 1 := fun x => by
      have e := Complex.normSq_eq_norm_sq (x : ℂ)
      rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at e
      linear_combination e
    have polar : ∀ X Y : ℝ, 0 < X → 0 < Y → ∀ u v : Circle,
        X * (u : ℂ).re = Y * (v : ℂ).re → X * (u : ℂ).im = Y * (v : ℂ).im →
          X = Y ∧ u = v := by
      intro X Y hX hY u v hr hi
      have hmul : X * (X + Y) = Y * (X + Y) := by
        linear_combination (X * (u : ℂ).re + Y * (v : ℂ).re) * hr +
          (X * (u : ℂ).im + Y * (v : ℂ).im) * hi - X ^ 2 * circ u + Y ^ 2 * circ v
      have hXY : X = Y := mul_right_cancel₀ (add_pos hX hY).ne' hmul
      rw [← hXY] at hr hi
      have huv : (u : ℂ) = (v : ℂ) :=
        Complex.ext (mul_left_cancel₀ hX.ne' hr) (mul_left_cancel₀ hX.ne' hi)
      exact ⟨hXY, Circle.coe_injective huv⟩
    have radius_pos : ∀ x : Circle, 0 < 2 + (x : ℂ).re := fun x => by
      have e := (abs_le.1 (Complex.abs_re_le_norm (x : ℂ))).1
      rw [Circle.norm_coe] at e
      linarith
    have h0 := congrArg (· 0) h
    have h1 := congrArg (· 1) h
    have h2 := congrArg (· 2) h
    simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2
    obtain ⟨hrad, h3⟩ :=
      polar _ _ (radius_pos (z ^ 2)) (radius_pos (w ^ 2)) (z ^ 3) (w ^ 3) h0 h1
    have hre : ((z ^ 2 : Circle) : ℂ).re = ((w ^ 2 : Circle) : ℂ).re := add_left_cancel hrad
    -- The fourth and sixth powers, read as powers of the square.
    have e4 : ∀ x : Circle, ((x ^ 2 : Circle) : ℂ) ^ 2 = ((x ^ 4 : Circle) : ℂ) := fun x => by
      simp only [Circle.coe_pow]
      ring
    have e6 : ∀ x : Circle, ((x ^ 2 : Circle) : ℂ) ^ 3 = ((x ^ 3 : Circle) : ℂ) ^ 2 :=
      fun x => by
        simp only [Circle.coe_pow]
        ring
    have hcoe : ((z ^ 2 : Circle) : ℂ) = ((w ^ 2 : Circle) : ℂ) := by
      refine ParametrizedKnot.FigureEightModel.eq_of_re_eq _ _ ?_ ?_ hre ?_ ?_
      · exact Circle.norm_coe _
      · exact Circle.norm_coe _
      · rw [e4, e4]
        exact h2
      · rw [e6, e6, h3]
    have hsq : z ^ 2 = w ^ 2 := Circle.coe_injective hcoe
    have e : z ^ 2 * z = z ^ 2 * w :=
      calc z ^ 2 * z = z ^ 3 := (pow_succ z 2).symm
        _ = w ^ 3 := h3
        _ = w ^ 2 * w := pow_succ w 2
        _ = z ^ 2 * w := by rw [hsq]
    exact mul_left_cancel e
  contDiff' := by
    have reP : ∀ (n : ℕ) (s : ℝ), ((Circle.exp s ^ n : Circle) : ℂ).re = cos (n * s) :=
      fun n s => by
        simp only [Circle.coe_exp, ← Circle.exp_nsmul, nsmul_eq_mul, Complex.exp_ofReal_mul_I_re]
    have imP : ∀ (n : ℕ) (s : ℝ), ((Circle.exp s ^ n : Circle) : ℂ).im = sin (n * s) :=
      fun n s => by
        simp only [Circle.coe_exp, ← Circle.exp_nsmul, nsmul_eq_mul, Complex.exp_ofReal_mul_I_im]
    simp only [reP, imP, Nat.cast_ofNat]
    refine contDiff_euclidean.2 fun k => ?_
    fin_cases k
    all_goals
      simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
        Fin.reduceFinMk, Fin.mk_one, Fin.zero_eta]
      fun_prop
  deriv_ne_zero' t := by
    have reP : ∀ (n : ℕ) (s : ℝ), ((Circle.exp s ^ n : Circle) : ℂ).re = cos (n * s) :=
      fun n s => by
        simp only [Circle.coe_exp, ← Circle.exp_nsmul, nsmul_eq_mul, Complex.exp_ofReal_mul_I_re]
    have imP : ∀ (n : ℕ) (s : ℝ), ((Circle.exp s ^ n : Circle) : ℂ).im = sin (n * s) :=
      fun n s => by
        simp only [Circle.coe_exp, ← Circle.exp_nsmul, nsmul_eq_mul, Complex.exp_ofReal_mul_I_im]
    simp only [reP, imP, Nat.cast_ofNat]
    have lin : ∀ c : ℝ, HasDerivAt (fun s : ℝ => c * s) c t := fun c =>
      ((hasDerivAt_id' (x := t)).const_mul c).congr_deriv (mul_one c)
    have hrad := (lin 2).cos.const_add 2
    have hd := (hasDerivAt_pi (φ := fun s => ![(2 + cos (2 * s)) * cos (3 * s),
        (2 + cos (2 * s)) * sin (3 * s), sin (4 * s)])
      (φ' := ![-sin (2 * t) * 2 * cos (3 * t) + (2 + cos (2 * t)) * (-sin (3 * t) * 3),
        -sin (2 * t) * 2 * sin (3 * t) + (2 + cos (2 * t)) * (cos (3 * t) * 3),
        cos (4 * t) * 4])).2 fun k => by
      fin_cases k
      exacts [hrad.mul (lin 3).cos, hrad.mul (lin 3).sin, (lin 4).sin]
    rw [show deriv (fun s => !₂[(2 + cos (2 * s)) * cos (3 * s), (2 + cos (2 * s)) * sin (3 * s),
      sin (4 * s)]) t = _ from ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt
        |>.comp_hasDerivAt t hd).deriv]
    intro hzero
    have hx : -sin (2 * t) * 2 * cos (3 * t) + (2 + cos (2 * t)) * (-sin (3 * t) * 3)
      = 0 := congrArg (· 0) hzero
    have hy : -sin (2 * t) * 2 * sin (3 * t) + (2 + cos (2 * t)) * (cos (3 * t) * 3)
      = 0 := congrArg (· 1) hzero
    -- The angular component of the velocity is three times the radius, which is positive.
    have hr : 2 + cos (2 * t) = 0 := by
      linear_combination (cos (3 * t) * hy - sin (3 * t) * hx) / 3 -
        (2 + cos (2 * t)) * sin_sq_add_cos_sq (3 * t)
    linarith [neg_one_le_cos (2 * t)]

theorem ParametrizedKnot.zero_mem_complement_figureEightKnot : !₂[(0 : ℝ), 0, 0] ∈
    figureEightKnot.complement := by
  rintro ⟨u, hu⟩
  have hx : (2 + ((u ^ 2 : Circle) : ℂ).re) * ((u ^ 3 : Circle) : ℂ).re = 0 := congrArg (· 0) hu
  have hy : (2 + ((u ^ 2 : Circle) : ℂ).re) * ((u ^ 3 : Circle) : ℂ).im = 0 := congrArg (· 1) hu
  have hpos : 0 < 2 + ((u ^ 2 : Circle) : ℂ).re := by
    have e := (abs_le.1 (Complex.abs_re_le_norm ((u ^ 2 : Circle) : ℂ))).1
    rw [Circle.norm_coe] at e
    linarith
  have hre := (mul_eq_zero.1 hx).resolve_left hpos.ne'
  have him := (mul_eq_zero.1 hy).resolve_left hpos.ne'
  exact Circle.coe_ne_zero (u ^ 3) (Complex.ext hre him)

noncomputable def ParametrizedKnot.figureEightBase : figureEightKnot.complement :=
  ⟨!₂[(0 : ℝ), 0, 0],
    zero_mem_complement_figureEightKnot⟩

noncomputable def ParametrizedKnot.figureEightKnotGroupOne : figureEightKnot.knotGroup
    figureEightBase := 1

/-
Tests for the potential functions of the surgeries on the figure-eight knot.
-/
import Canon.Published3.WRT.FigureEightPotential
import Canon.Lemmas.Dilogarithm.Deriv
import Canon.Lemmas.StateIntegral.Volume

/-!
# Tests for the potential functions of the surgeries on the figure-eight knot

The number `p'`, the functions of an integral slope, the volume of the complement of the knot as a
value, and the partial derivatives: where they vanish, the edge equation of the ideal triangulation
of the complement and the equation of the Dehn filling hold.
-/

namespace Published3.FigureEightPotentialSanity

open Complex

/-- The number `p'` is an inverse of `p` modulo `q` between `-q` and `0`. -/
theorem slopeInverse_spec {p : ℤ} {q : ℕ+} (h : IsCoprime (q : ℤ) p) :
    p * slopeInverse p q ≡ 1 [ZMOD (q : ℕ)] ∧ -(q : ℤ) < slopeInverse p q ∧
      slopeInverse p q ≤ 0 := by
  refine ⟨(ZMod.intCast_eq_intCast_iff _ _ _).1 ?_, ?_, ?_⟩
  · have hu : IsUnit ((-p : ℤ) : ZMod q) := (ZMod.coe_int_isUnit_iff_isCoprime _ _).2 h.neg_right
    rw [slopeInverse, Int.cast_mul, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val,
      mul_neg, ← neg_mul, ← Int.cast_neg, ZMod.mul_inv_of_unit _ hu, Int.cast_one]
  · exact neg_lt_neg (Int.ofNat_lt.2 (ZMod.val_lt _))
  · exact neg_nonpos.2 (Int.natCast_nonneg _)

/-- For an integral slope the number `p'` is zero. -/
theorem slopeInverse_one (p : ℤ) : slopeInverse p 1 = 0 := by
  rw [slopeInverse, neg_eq_zero, Int.natCast_eq_zero]
  exact Nat.lt_one_iff.1 (ZMod.val_lt _)

/-- For an integral slope the function `V⁺` is
`-p x² + 4xy - Li₂(e^{-2i(y+x)}) + Li₂(e^{2i(y-x)})`. -/
theorem integral_slope (p : ℤ) (x y : ℂ) :
    figureEightSurgeryPotential p 1 1 x y =
      -p * x ^ 2 + 4 * x * y - dilog (exp (-2 * I * (y + x))) + dilog (exp (2 * I * (y - x))) := by
  rw [figureEightSurgeryPotential, slopeInverse_one]
  push_cast
  ring

/-- At `x = 0` and `y = π/6` the value is `i` times the volume of the complement of the figure-eight
knot, up to the real constant of the slope. -/
theorem volume (p : ℤ) (q : ℕ+) (ε : ℤˣ) :
    figureEightSurgeryPotential p q ε 0 (Real.pi / 6) =
      I * Hyperbolic.figureEightVolume 0 - slopeInverse p q * Real.pi ^ 2 / q := by
  have hπ := Real.pi_pos
  have h₁ : exp (2 * I * (Real.pi / 6 - 0)) = exp ((Real.pi / 3 : ℝ) * I) := by
    congr 1
    push_cast
    ring
  have h₂ : exp (-2 * I * (Real.pi / 6 + 0)) = exp ((5 * Real.pi / 3 : ℝ) * I) := by
    rw [exp_eq_exp_iff_exists_int]
    exact ⟨-1, by push_cast; ring⟩
  have h₃ : Hyperbolic.lobachevsky (5 * Real.pi / 3 / 2) =
      -Hyperbolic.lobachevsky (Real.pi / 3 / 2) := by
    rw [← Hyperbolic.lobachevsky_neg, ← Hyperbolic.lobachevsky_add_pi (-(Real.pi / 3 / 2))]
    congr 1
    ring
  have h₄ : 2 * (dilog (exp ((Real.pi / 3 : ℝ) * I))).im = Hyperbolic.figureEightVolume 0 := by
    rw [← two_mul_im_dilog_eq_figureEightVolume]
    push_cast
    rw [div_mul_eq_mul_div]
  have h₅ : dilog (exp ((Real.pi / 3 : ℝ) * I)) - dilog (exp ((5 * Real.pi / 3 : ℝ) * I)) =
      I * Hyperbolic.figureEightVolume 0 := by
    apply Complex.ext
    · rw [sub_re, dilog_exp_mul_I_re (by positivity) (by linarith),
        dilog_exp_mul_I_re (by positivity) (by linarith), re_mul_ofReal, I_re]
      ring
    · rw [sub_im, dilog_exp_mul_I_im (5 * Real.pi / 3), h₃, im_mul_ofReal, I_im, ← h₄,
        dilog_exp_mul_I_im]
      ring
  rw [figureEightSurgeryPotential, h₁, h₂, ← h₅]
  ring

/-- For the slope `1/2` the constant is `π²/2`. -/
theorem volume_half (ε : ℤˣ) :
    figureEightSurgeryPotential 1 2 ε 0 (Real.pi / 6) =
      I * Hyperbolic.figureEightVolume 0 + Real.pi ^ 2 / 2 := by
  have h : slopeInverse 1 2 = -1 := by
    obtain ⟨h₁, h₂, h₃⟩ := slopeInverse_spec (p := 1) (q := 2) isCoprime_one_right
    change 1 * slopeInverse 1 2 % 2 = 1 % 2 at h₁
    change -2 < slopeInverse 1 2 at h₂
    omega
  rw [volume, h]
  push_cast
  ring

/-- The partial derivative by `y`. -/
theorem hasDerivAt_snd (p : ℤ) (q : ℕ+) (ε : ℤˣ) (x y : ℂ)
    (h₁ : 1 - exp (-2 * I * (y + x)) ∈ slitPlane) (h₂ : 1 - exp (2 * I * (y - x)) ∈ slitPlane) :
    HasDerivAt (figureEightSurgeryPotential p q ε x)
      (4 * x - 2 * I * log (1 - exp (-2 * I * (y + x))) - 2 * I * log (1 - exp (2 * I * (y - x))))
      y := by
  have e₁ : HasDerivAt (fun y => exp (-2 * I * (y + x))) (exp (-2 * I * (y + x)) * (-2 * I)) y := by
    simpa using (((hasDerivAt_id y).add_const x).const_mul (-2 * I)).cexp
  have e₂ : HasDerivAt (fun y => exp (2 * I * (y - x))) (exp (2 * I * (y - x)) * (2 * I)) y := by
    simpa using (((hasDerivAt_id y).sub_const x).const_mul (2 * I)).cexp
  have d₁ := (hasDerivAt_dilog_of_one_sub_mem_slitPlane (exp_ne_zero _) h₁).comp y e₁
  have d₂ := (hasDerivAt_dilog_of_one_sub_mem_slitPlane (exp_ne_zero _) h₂).comp y e₂
  have d₃ := ((hasDerivAt_id y).const_mul (4 * x)).const_add
    ((-p * x ^ 2 + (ε : ℤ) * (2 * Real.pi * x)) / q - 2 * Real.pi * x)
  refine (((d₃.sub d₁).add d₂).sub_const (slopeInverse p q * Real.pi ^ 2 / q : ℂ)).congr_deriv ?_
  have n₁ := exp_ne_zero (-2 * I * (y + x))
  have n₂ := exp_ne_zero (2 * I * (y - x))
  field_simp
  ring

/-- Where the partial derivative by `y` vanishes, the numbers `A = e^{2i(y+x)}` and
`B = e^{2i(y-x)}` satisfy the edge equation of two ideal tetrahedra that form the complement of the
figure-eight knot. -/
theorem edge_equation {p : ℤ} {q : ℕ+} {ε : ℤˣ} {x y : ℂ}
    (h₁ : 1 - exp (-2 * I * (y + x)) ∈ slitPlane) (h₂ : 1 - exp (2 * I * (y - x)) ∈ slitPlane)
    (h : deriv (figureEightSurgeryPotential p q ε x) y = 0) :
    exp (2 * I * (y + x)) * (1 - (exp (2 * I * (y + x)))⁻¹) ^ 2 *
      (exp (2 * I * (y - x)) * (1 - (exp (2 * I * (y - x)))⁻¹) ^ 2) = 1 := by
  rw [(hasDerivAt_snd p q ε x y h₁ h₂).deriv] at h
  have e : log (1 - exp (-2 * I * (y + x))) + log (1 - exp (2 * I * (y - x))) = -2 * I * x := by
    linear_combination I / 2 * h + (log (1 - exp (-2 * I * (y + x))) +
      log (1 - exp (2 * I * (y - x)))) * I_sq
  have e' := congrArg exp e
  rw [exp_add, exp_log (slitPlane_ne_zero h₁), exp_log (slitPlane_ne_zero h₂)] at e'
  have e₁ : exp (2 * I * (y + x)) = (exp (-2 * I * (y + x)))⁻¹ := by
    rw [← exp_neg]
    congr 1
    ring
  have e₂ : exp (-2 * I * x) ^ 2 = exp (-2 * I * (y + x)) * exp (2 * I * (y - x)) := by
    rw [← exp_nat_mul, ← exp_add]
    congr 1
    push_cast
    ring
  have n₁ := exp_ne_zero (-2 * I * (y + x))
  have n₂ := exp_ne_zero (2 * I * (y - x))
  rw [← e', mul_pow] at e₂
  rw [e₁]
  generalize exp (-2 * I * (y + x)) = a at n₁ e₂ ⊢
  generalize exp (2 * I * (y - x)) = b at n₂ e₂ ⊢
  field_simp
  linear_combination e₂

/-- The partial derivative by `x`. -/
theorem hasDerivAt_fst (p : ℤ) (q : ℕ+) (ε : ℤˣ) (x y : ℂ)
    (h₁ : 1 - exp (-2 * I * (y + x)) ∈ slitPlane) (h₂ : 1 - exp (2 * I * (y - x)) ∈ slitPlane) :
    HasDerivAt (fun x => figureEightSurgeryPotential p q ε x y)
      ((-2 * p * x + (ε : ℤ) * (2 * Real.pi)) / q - 2 * Real.pi + 4 * y -
        2 * I * log (1 - exp (-2 * I * (y + x))) + 2 * I * log (1 - exp (2 * I * (y - x)))) x := by
  have e₁ : HasDerivAt (fun x => exp (-2 * I * (y + x))) (exp (-2 * I * (y + x)) * (-2 * I)) x := by
    simpa using (((hasDerivAt_id x).const_add y).const_mul (-2 * I)).cexp
  have e₂ : HasDerivAt (fun x => exp (2 * I * (y - x))) (exp (2 * I * (y - x)) * (-(2 * I))) x := by
    simpa using (((hasDerivAt_id x).const_sub y).const_mul (2 * I)).cexp
  have d₁ := (hasDerivAt_dilog_of_one_sub_mem_slitPlane (exp_ne_zero _) h₁).comp x e₁
  have d₂ := (hasDerivAt_dilog_of_one_sub_mem_slitPlane (exp_ne_zero _) h₂).comp x e₂
  have d₃ := ((((((hasDerivAt_id x).pow 2).const_mul (-p : ℂ)).add
    (((hasDerivAt_id x).const_mul (2 * Real.pi : ℂ)).const_mul ((ε : ℤ) : ℂ))).div_const
      (q : ℂ)).sub ((hasDerivAt_id x).const_mul (2 * Real.pi : ℂ))).add
        (((hasDerivAt_id x).const_mul 4).mul_const y)
  refine (((d₃.sub d₁).add d₂).sub_const (slopeInverse p q * Real.pi ^ 2 / q : ℂ)).congr_deriv ?_
  have n₁ := exp_ne_zero (-2 * I * (y + x))
  have n₂ := exp_ne_zero (2 * I * (y - x))
  simp only [id]
  field_simp
  ring

/-- Where the partial derivative of `V⁺` by `x` vanishes, the logarithms `u = 2ix` and
`v = 2πi - 4iy - 2 log (1 - e^{-2i(y+x)}) + 2 log (1 - e^{2i(y-x)})` of the holonomies of the
meridian and of the longitude satisfy the equation `p u + q v = 2πi` of the Dehn filling. -/
theorem filling_equation {p : ℤ} {q : ℕ+} {x y : ℂ}
    (h₁ : 1 - exp (-2 * I * (y + x)) ∈ slitPlane) (h₂ : 1 - exp (2 * I * (y - x)) ∈ slitPlane)
    (h : deriv (fun x => figureEightSurgeryPotential p q 1 x y) x = 0) :
    p * (2 * I * x) + q * (2 * Real.pi * I - 4 * I * y - 2 * log (1 - exp (-2 * I * (y + x))) +
      2 * log (1 - exp (2 * I * (y - x)))) = 2 * Real.pi * I := by
  rw [(hasDerivAt_fst p q 1 x y h₁ h₂).deriv] at h
  have hq : (q : ℂ) ≠ 0 := by simp
  generalize log (1 - exp (-2 * I * (y + x))) = a at h ⊢
  generalize log (1 - exp (2 * I * (y - x))) = b at h ⊢
  field_simp at h
  push_cast at h
  linear_combination -I * h + 2 * q * (b - a) * I_sq

end Published3.FigureEightPotentialSanity

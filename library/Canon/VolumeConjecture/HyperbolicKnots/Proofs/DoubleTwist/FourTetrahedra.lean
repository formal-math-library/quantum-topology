import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.Potential

/-!
# Two octahedra and four tetrahedra

The rate of a double twist knot is a sum over two octahedra with the parameters `z₁` and `z₂`.  It
is also the sum of the rates of four tetrahedra, whose angles `π ν₁, …, π ν₄` add up to `π`.  The
colours `u = (z₁ + z₂) / 2`, `v = (g' z₂ - g' z₁) / (2 π i)`, where `g = TwistKnots.innerRate`, and
a third colour are affine coordinates of these angles.

## Main definitions

* `KashaevVolumeConjecture.DoubleTwist.tetrahedronAngle`: the angles.  They are its values at
  `(z₁, z₂)`, `(z₂, z₁)`, `(-z₂, -z₁)` and `(-z₁, -z₂)`.
* `KashaevVolumeConjecture.DoubleTwist.thirdColour`: the third colour.

## Main results

* `KashaevVolumeConjecture.DoubleTwist.tetrahedronAngle_eq`: the angles in terms of the colours.
* `KashaevVolumeConjecture.DoubleTwist.lobDeriv_add`: the derivatives along the colours.
* `KashaevVolumeConjecture.DoubleTwist.sum_lob`: the two sums have the same value.
-/

noncomputable section

open Complex Set
open WRT.FigureEightAsymptotics (lob lobDeriv hasDerivAt_lob lobDeriv_eq)
open scoped Real

namespace KashaevVolumeConjecture.DoubleTwist

open TwistKnots

variable {z₁ z₂ : ℂ}

/-- The strict bound of the argument of a sine. -/
theorem abs_arg_sin_lt {α : ℂ} (h₀ : 0 < α.re) (h₁ : α.re < π / 2) :
    |arg (2 * sin α)| < π / 2 - α.re := by
  have hπ := Real.pi_pos
  have hs := Real.sin_pos_of_pos_of_lt_pi h₀ (by linarith)
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith, h₁⟩
  have ht := abs_lt.1 (Real.abs_tanh_lt_one α.im)
  have h2 : arg (2 * sin α) = arg (sin α) := by
    rw [← ofReal_ofNat, arg_real_mul _ two_pos]
  have h3 : Real.arctan (Real.cos α.re / Real.sin α.re) = π / 2 - α.re := by
    rw [← Real.arctan_tan (x := π / 2 - α.re) (by linarith) (by linarith),
      Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]
  have h4 := div_pos hc hs
  rw [h2, ← re_add_im α, WRT.FigureEightAsymptotics.arg_sin_eq_arctan h₀ (by linarith),
    re_add_im, ← h3, abs_lt, ← Real.arctan_neg]
  exact ⟨Real.arctan_strictMono (by nlinarith), Real.arctan_strictMono (by nlinarith)⟩

/-- The first angle of the four tetrahedra, in units of `π`. -/
def tetrahedronAngle (z₁ z₂ : ℂ) : ℂ :=
  1 / 4 + (z₁ + z₂) / 4 -
    I * (log (2 * sin (π / 4 - π * z₂ / 2)) - log (2 * sin (π / 4 - π * z₁ / 2))) / (2 * π)

/-- The real part of the angle. -/
theorem re_tetrahedronAngle (z₁ z₂ : ℂ) : π * (tetrahedronAngle z₁ z₂).re =
    (π - (π / 4 - π * z₁.re / 2) - (π / 4 - π * z₂.re / 2) +
      (arg (2 * sin (π / 4 - π * z₂ / 2)) - arg (2 * sin (π / 4 - π * z₁ / 2)))) / 2 := by
  have hπ := Real.pi_ne_zero
  have h : ∀ w : ℂ, (I * w / (2 * π)).re = -w.im / (2 * π) := fun w => by
    rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl, div_ofReal_re, I_mul_re]
  rw [tetrahedronAngle, sub_re, h, sub_im, log_im, log_im]
  simp only [add_re, div_ofNat_re, one_re]
  field_simp
  ring

/-- The angles are positive. -/
theorem re_tetrahedronAngle_mem (h₁ : z₁.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2))
    (h₂ : z₂.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) : (tetrahedronAngle z₁ z₂).re ∈ Ioo (0 : ℝ) 1 := by
  have hπ := Real.pi_pos
  have h := re_tetrahedronAngle z₁ z₂
  obtain ⟨-, b₁⟩ := re_angle_mem h₁
  obtain ⟨-, b₂⟩ := re_angle_mem h₂
  have a₁ := abs_lt.1 (abs_arg_sin_lt b₁.1 b₁.2)
  have a₂ := abs_lt.1 (abs_arg_sin_lt b₂.1 b₂.2)
  rw [re_angle_sub] at b₁ b₂ a₁ a₂
  constructor
  · refine pos_of_mul_pos_right (a := π) ?_ hπ.le
    rw [h]
    linarith [a₁.1, a₁.2, a₂.1, a₂.2, b₁.1, b₂.1]
  · refine lt_of_mul_lt_mul_left (a := π) ?_ hπ.le
    rw [h]
    linarith [a₁.1, a₁.2, a₂.1, a₂.2, b₁.1, b₂.1]

/-- The sine of the angle. -/
theorem two_mul_sin_tetrahedronAngle {β₁ β₂ p₁ p₂ : ℂ} (h₁ : cexp p₁ = 2 * sin β₁)
    (h₂ : cexp p₂ = 2 * sin β₂) : 2 * sin ((π - β₁ - β₂) / 2 - I * (p₂ - p₁) / 2) =
      2 * sin (β₁ + β₂) * cexp (-(p₁ + p₂) / 2 - I * (β₂ - β₁) / 2) := by
  have e : ∀ x : ℂ, 2 * sin x = (cexp (-(I * x)) - cexp (I * x)) * I := fun x => by
    rw [sin, mul_comm I x, neg_mul]
    ring
  have e₁ : cexp (I * β₁) = cexp (I * β₁ / 2) ^ 2 := by rw [← exp_nat_mul]; ring_nf
  have e₂ : cexp (I * β₂) = cexp (I * β₂ / 2) ^ 2 := by rw [← exp_nat_mul]; ring_nf
  have q₁ : cexp p₁ = cexp (p₁ / 2) ^ 2 := by rw [← exp_nat_mul]; ring_nf
  have q₂ : cexp p₂ = cexp (p₂ / 2) ^ 2 := by rw [← exp_nat_mul]; ring_nf
  rw [e, exp_neg, e₁, q₁] at h₁
  rw [e, exp_neg, e₂, q₂] at h₂
  have hx : I * ((π - β₁ - β₂) / 2 - I * (p₂ - p₁) / 2) =
      π / 2 * I + p₂ / 2 - (I * β₁ / 2 + I * β₂ / 2 + p₁ / 2) := by
    linear_combination -(p₂ - p₁) / 2 * I_sq
  have hy : -(p₁ + p₂) / 2 - I * (β₂ - β₁) / 2 = I * β₁ / 2 - (p₁ / 2 + p₂ / 2 + I * β₂ / 2) := by
    ring
  rw [e, e, exp_neg, exp_neg, hx, hy, mul_add, exp_add (I * β₁), e₁, e₂]
  simp only [exp_sub, exp_add, exp_pi_div_two_mul_I]
  have n₁ := exp_ne_zero (I * β₁ / 2)
  have n₂ := exp_ne_zero (I * β₂ / 2)
  have n₃ := exp_ne_zero (p₁ / 2)
  have n₄ := exp_ne_zero (p₂ / 2)
  generalize cexp (I * β₁ / 2) = a at *
  generalize cexp (I * β₂ / 2) = b at *
  generalize cexp (p₁ / 2) = c at *
  generalize cexp (p₂ / 2) = d at *
  have hI := I_ne_zero
  field_simp at h₁ h₂ ⊢
  linear_combination b ^ 4 * h₁ + h₂ - b ^ 2 * d ^ 2 * I_sq

/-- **The derivative of the rate** at the angle. -/
theorem lobDeriv_tetrahedronAngle (h₁ : z₁.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2))
    (h₂ : z₂.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) : lobDeriv (π * tetrahedronAngle z₁ z₂) =
      log (2 * sin (π / 4 - π * z₁ / 2)) + log (2 * sin (π / 4 - π * z₂ / 2)) -
        2 * log (2 * sin (π / 4 - π * z₁ / 2 + (π / 4 - π * z₂ / 2))) + π * I * (z₁ - z₂) / 2 := by
  have hπ := Real.pi_pos
  have h := re_tetrahedronAngle_mem h₁ h₂
  have hre : (π * tetrahedronAngle z₁ z₂).re = π * (tetrahedronAngle z₁ z₂).re := re_ofReal_mul _ _
  obtain ⟨-, b₁⟩ := re_angle_mem h₁
  obtain ⟨-, b₂⟩ := re_angle_mem h₂
  have hA : π * tetrahedronAngle z₁ z₂ =
      (π - (π / 4 - π * z₁ / 2) - (π / 4 - π * z₂ / 2)) / 2 -
        I * (log (2 * sin (π / 4 - π * z₂ / 2)) - log (2 * sin (π / 4 - π * z₁ / 2))) / 2 := by
    have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
    rw [tetrahedronAngle]
    field_simp
    ring
  have a₁ := abs_lt.1 (abs_arg_sin_lt b₁.1 b₁.2)
  have a₂ := abs_lt.1 (abs_arg_sin_lt b₂.1 b₂.2)
  rw [lobDeriv_eq (by rw [hre]; exact mul_pos hπ h.1)
    (by rw [hre]; exact mul_lt_of_lt_one_right hπ h.2), hA]
  have e : π * I * (z₁ - z₂) / 2 = I * ((π / 4 - π * z₂ / 2) - (π / 4 - π * z₁ / 2)) := by ring
  rw [e]
  generalize (π : ℂ) / 4 - π * z₁ / 2 = β₁ at *
  generalize (π : ℂ) / 4 - π * z₂ / 2 = β₂ at *
  have n₁ : 2 * sin β₁ ≠ 0 := fun h => by
    have := WRT.FigureEightAsymptotics.re_two_mul_sin_pos b₁.1 (by linarith [b₁.2])
    simp [h] at this
  have n₂ : 2 * sin β₂ ≠ 0 := fun h => by
    have := WRT.FigureEightAsymptotics.re_two_mul_sin_pos b₂.1 (by linarith [b₂.2])
    simp [h] at this
  have n₃ : 2 * sin (β₁ + β₂) ≠ 0 := fun h => by
    have := WRT.FigureEightAsymptotics.re_two_mul_sin_pos (α := β₁ + β₂)
      (by simpa using add_pos b₁.1 b₂.1) (by simpa using (by linarith [b₁.2, b₂.2]))
    simp [h] at this
  rw [two_mul_sin_tetrahedronAngle (exp_log n₁) (exp_log n₂), ← exp_log n₃, ← exp_add, exp_log n₃,
    log_exp]
  · ring
  all_goals
    have h₃ := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl
      (WRT.FigureEightAsymptotics.re_two_mul_sin_pos (α := β₁ + β₂)
        (by simpa using add_pos b₁.1 b₂.1) (by simpa using (by linarith [b₁.2, b₂.2])))))
    have hi : (log (2 * sin (β₁ + β₂)) + (-(log (2 * sin β₁) + log (2 * sin β₂)) / 2 -
        I * (β₂ - β₁) / 2)).im = arg (2 * sin (β₁ + β₂)) -
          (arg (2 * sin β₁) + arg (2 * sin β₂)) / 2 - (β₂.re - β₁.re) / 2 := by
      rw [add_im, sub_im, div_ofNat_im, div_ofNat_im, neg_im, add_im, I_mul_im, sub_re, log_im,
        log_im, log_im]
      ring
    rw [hi]
    linarith [h₃.1, h₃.2, a₁.1, a₁.2, a₂.1, a₂.2, b₁.1, b₂.1]

/-- The third colour of the four tetrahedra. -/
def thirdColour (z₁ z₂ : ℂ) : ℂ :=
  (log (2 * sin (π / 4 - π * z₂ / 2)) + log (2 * sin (π / 4 + π * z₂ / 2)) -
    log (2 * sin (π / 4 - π * z₁ / 2)) - log (2 * sin (π / 4 + π * z₁ / 2))) / (2 * π * I)

/-- The four angles are the barycentric coordinates of the three colours. -/
theorem tetrahedronAngle_eq (h₁ : z₁.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2))
    (h₂ : z₂.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) {u v s : ℂ} (hu : u = (z₁ + z₂) / 2)
    (hv : v = (innerSlope z₂ - innerSlope z₁) / (2 * π * I)) (hs : s = thirdColour z₁ z₂) :
    tetrahedronAngle z₁ z₂ = 1 / 4 + (u + v + s) / 2 ∧
      tetrahedronAngle z₂ z₁ = 1 / 4 + (u - v - s) / 2 ∧
      tetrahedronAngle (-z₂) (-z₁) = 1 / 4 + (-u + v - s) / 2 ∧
      tetrahedronAngle (-z₁) (-z₂) = 1 / 4 + (-u - v + s) / 2 := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hI := I_ne_zero
  rw [innerSlope_eq h₁, innerSlope_eq h₂] at hv
  subst hu hv hs
  simp only [tetrahedronAngle, thirdColour, mul_neg, neg_div, sub_neg_eq_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    field_simp
    ring_nf
    simp only [I_sq]
    ring

/-- The strip is symmetric. -/
theorem neg_re_mem {z : ℂ} (h : z.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    (-z).re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by
  rw [neg_re]
  exact ⟨neg_lt_neg h.2, neg_lt.1 h.1⟩

/-- **The derivatives of the rate** along the three colours. -/
theorem lobDeriv_add (h₁ : z₁.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2))
    (h₂ : z₂.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) {L₁ L₂ L₃ L₄ : ℂ}
    (e₁ : L₁ = lobDeriv (π * tetrahedronAngle z₁ z₂))
    (e₂ : L₂ = lobDeriv (π * tetrahedronAngle z₂ z₁))
    (e₃ : L₃ = lobDeriv (π * tetrahedronAngle (-z₂) (-z₁)))
    (e₄ : L₄ = lobDeriv (π * tetrahedronAngle (-z₁) (-z₂))) :
    L₁ + L₂ - L₃ - L₄ = 2 * (innerSlope z₁ + innerSlope z₂) ∧
      L₁ - L₂ + L₃ - L₄ = 2 * π * I * (z₁ - z₂) ∧ L₁ - L₂ - L₃ + L₄ = 0 := by
  have hs : sin (π / 4 - π * -z₁ / 2 + (π / 4 - π * -z₂ / 2)) =
      sin (π / 4 - π * z₁ / 2 + (π / 4 - π * z₂ / 2)) := by
    rw [← sin_pi_sub]
    ring_nf
  rw [lobDeriv_tetrahedronAngle h₁ h₂] at e₁
  rw [lobDeriv_tetrahedronAngle h₂ h₁, add_comm (_ / _ - _)] at e₂
  rw [lobDeriv_tetrahedronAngle (neg_re_mem h₂) (neg_re_mem h₁), add_comm (_ / _ - _), hs] at e₃
  rw [lobDeriv_tetrahedronAngle (neg_re_mem h₁) (neg_re_mem h₂), hs] at e₄
  rw [innerSlope_eq h₁, innerSlope_eq h₂]
  simp only [mul_neg, neg_div, sub_neg_eq_add] at e₃ e₄
  subst e₁ e₂ e₃ e₄
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The derivatives of the angles. -/
theorem hasDerivAt_tetrahedronAngle {P : ℂ}
    (h : HasDerivAt (fun w : ℂ => log (2 * sin (π / 4 - π * w / 2))) P z₁) :
    HasDerivAt (fun w => tetrahedronAngle w z₂) (1 / 4 + I * P / (2 * π)) z₁ ∧
      HasDerivAt (fun w => tetrahedronAngle z₂ w) (1 / 4 - I * P / (2 * π)) z₁ := by
  constructor
  · refine (((((hasDerivAt_id z₁).add_const z₂).div_const 4).const_add (1 / 4)).sub
      (((h.const_sub _).const_mul I).div_const (2 * π : ℂ))).congr_deriv ?_
    ring
  · exact (((((hasDerivAt_id z₁).const_add z₂).div_const 4).const_add (1 / 4)).sub
      (((h.sub_const _).const_mul I).div_const (2 * π : ℂ)))

/-- **Two octahedra consist of four tetrahedra.** -/
theorem sum_lob (h₁ : z₁.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2))
    (h₂ : z₂.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    lob (π * tetrahedronAngle z₁ z₂) + lob (π * tetrahedronAngle z₂ z₁) +
        lob (π * tetrahedronAngle (-z₂) (-z₁)) + lob (π * tetrahedronAngle (-z₁) (-z₂)) =
      π * (innerRate z₁ + innerRate z₂ + (z₁ - z₂) * (innerSlope z₂ - innerSlope z₁) / 2) := by
  have hπ := Real.pi_pos
  set P : ℂ → ℂ := fun w => log (2 * sin (π / 4 - π * w / 2)) with hP
  have hg : ∀ {w : ℂ}, w.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) → innerSlope w = P w - P (-w) :=
    fun hw => by rw [innerSlope_eq hw, hP]; simp only [mul_neg, neg_div, sub_neg_eq_add]
  have hd : ∀ {w : ℂ}, w.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) → DifferentiableAt ℂ P w := fun hw => by
    obtain ⟨-, h⟩ := re_angle_mem hw
    exact (DifferentiableAt.const_mul (by fun_prop) 2).clog
      (Or.inl (WRT.FigureEightAsymptotics.re_two_mul_sin_pos h.1 (by linarith [h.2])))
  have hl : ∀ {a b : ℂ}, a.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) → b.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) →
      HasDerivAt lob (lobDeriv (π * tetrahedronAngle a b)) (π * tetrahedronAngle a b) :=
    fun ha hb => by
      have h := re_tetrahedronAngle_mem ha hb
      exact hasDerivAt_lob (by rw [re_ofReal_mul]; exact mul_pos hπ h.1)
        (by rw [re_ofReal_mul]; exact mul_lt_of_lt_one_right hπ h.2)
  obtain ⟨ho, hc⟩ := strip_isOpen_convex (-(1 / 2)) (1 / 2)
  have hF : ∀ w ∈ {w : ℂ | -(1 / 2) < w.re ∧ w.re < 1 / 2}, HasDerivAt (fun w =>
      lob (π * tetrahedronAngle w z₂) + lob (π * tetrahedronAngle z₂ w) +
        lob (π * tetrahedronAngle (-z₂) (-w)) + lob (π * tetrahedronAngle (-w) (-z₂)) -
      π * (innerRate w + innerRate z₂ + (w - z₂) * (innerSlope z₂ - (P w - P (-w))) / 2)) 0 w :=
    fun w hw => by
    have d₁ := (hd hw).hasDerivAt
    have d₂ := (hd (neg_re_mem hw)).hasDerivAt
    have n := hasDerivAt_neg w
    obtain ⟨a₁, a₂⟩ := hasDerivAt_tetrahedronAngle (z₂ := z₂) d₁
    obtain ⟨a₄, a₃⟩ := hasDerivAt_tetrahedronAngle (z₂ := -z₂) d₂
    obtain ⟨l₁, l₂, l₃⟩ := lobDeriv_add hw h₂ rfl rfl rfl rfl
    refine ((((((hl hw h₂).comp w (a₁.const_mul _)).add ((hl h₂ hw).comp w (a₂.const_mul _))).add
      ((hl (neg_re_mem h₂) (neg_re_mem hw)).comp w ((a₃.comp w n).const_mul _))).add
      ((hl (neg_re_mem hw) (neg_re_mem h₂)).comp w ((a₄.comp w n).const_mul _))).sub
      ((((hasDerivAt_innerRate hw).add_const _).add ((((hasDerivAt_id w).sub_const z₂).mul
        ((d₁.sub (d₂.comp w n)).const_sub _)).div_const 2)).const_mul _)).congr_deriv ?_
    have hπ' : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
    rw [hg hw] at l₁ ⊢
    generalize lobDeriv (π * tetrahedronAngle w z₂) = L₁ at *
    generalize lobDeriv (π * tetrahedronAngle z₂ w) = L₂ at *
    generalize lobDeriv (π * tetrahedronAngle (-z₂) (-w)) = L₃ at *
    generalize lobDeriv (π * tetrahedronAngle (-w) (-z₂)) = L₄ at *
    have e : ∀ x : ℂ, π * (1 / 4 + I * x / (2 * π)) = π / 4 + I * x / 2 := fun x => by field_simp
    have e' : ∀ x : ℂ, π * (1 / 4 - I * x / (2 * π)) = π / 4 - I * x / 2 := fun x => by field_simp
    rw [e, e', ← mul_assoc (π : ℂ), ← mul_assoc (π : ℂ), e, e']
    simp only [Pi.sub_apply, Function.comp_apply, id_eq]
    linear_combination π / 4 * l₁ + I * deriv P w / 4 * (l₂ + l₃) +
      I * deriv P (-w) / 4 * (l₂ - l₃) + π / 2 * (deriv P w + deriv P (-w)) * (w - z₂) * I_sq
  have h := ho.is_const_of_deriv_eq_zero hc.isPreconnected
    (fun α hα => (hF α hα).differentiableAt.differentiableWithinAt) (fun α hα => (hF α hα).deriv)
    (x := z₁) (y := z₂) h₁ h₂
  have e₁ : π * tetrahedronAngle z₂ z₂ = π / 4 + π * z₂ / 2 := by rw [tetrahedronAngle]; ring
  have e₂ : π * tetrahedronAngle (-z₂) (-z₂) = π / 4 - π * z₂ / 2 := by rw [tetrahedronAngle]; ring
  have e₃ : π * innerRate z₂ = lob (π / 4 + π * z₂ / 2) + lob (π / 4 - π * z₂ / 2) :=
    mul_div_cancel₀ _ (ofReal_ne_zero.2 hπ.ne')
  simp only [← hg h₁, ← hg h₂, e₁, e₂] at h
  linear_combination h - 2 * e₃

end KashaevVolumeConjecture.DoubleTwist

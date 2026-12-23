import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The heights of a zigzag

The height `2 - 2 * (τ + 3/4) ^ 2` of a maximum and `2 * (τ - 3/4) ^ 2 - 2` of a minimum are
joined across the vertical middle by a height with no other critical point.  It is mixed with
cubics with the same two critical points, and these move to the birth and beyond.

## Main definitions

* `TangleGeneral.DimensionOne.zigHeight`: the joined height.
* `TangleGeneral.DimensionOne.zigMix`: its mixture with a cubic.

## Main results

* `TangleGeneral.DimensionOne.zigHeight_of_le`, `zigHeight_of_ge`: it is exact off the middle.
* `TangleGeneral.DimensionOne.near_of_zigSlope_le`: small slopes lie near the critical points.
* `TangleGeneral.DimensionOne.abs_zigMix_lt`: up to two the height is below three.
-/

open Real Set
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.DimensionOne

/-- The weight of the minimum: a smooth step over the middle. -/
def zigStep (τ : ℝ) : ℝ :=
  smoothTransition (4 * τ + 1 / 2)

/-- **The joined height** of a maximum and a minimum. -/
def zigHeight (τ : ℝ) : ℝ :=
  (1 - zigStep τ) * (2 - 2 * (τ + 3 / 4) ^ 2) + zigStep τ * (2 * (τ - 3 / 4) ^ 2 - 2)

/-- **The height mixed with a cubic.** -/
def zigMix (μ c a τ : ℝ) : ℝ :=
  (1 - μ) * zigHeight τ + μ * (a * (τ ^ 3 - 3 * c * τ))

/-- It is smooth in everything. -/
theorem contDiff_zigMix : ContDiff ℝ ∞ fun q : (ℝ × ℝ × ℝ) × ℝ ↦
    zigMix q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  have h : ContDiff ℝ ∞ fun q : (ℝ × ℝ × ℝ) × ℝ ↦ smoothTransition (4 * q.2 + 1 / 2) :=
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_snd).add contDiff_const)
  unfold zigMix zigHeight zigStep
  fun_prop

/-- Before the middle it is the height of the maximum. -/
theorem zigHeight_of_le {τ : ℝ} (h : τ ≤ -(1 / 8)) :
    zigHeight τ = 2 - 2 * (τ + 3 / 4) ^ 2 := by
  rw [zigHeight, zigStep, smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- After the middle it is the height of the minimum. -/
theorem zigHeight_of_ge {τ : ℝ} (h : 1 / 8 ≤ τ) : zigHeight τ = 2 * (τ - 3 / 4) ^ 2 - 2 := by
  rw [zigHeight, zigStep, smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The slope of the joined height. -/
def zigHeightSlope (τ : ℝ) : ℝ :=
  (1 - zigStep τ) * (-4 * (τ + 3 / 4)) + zigStep τ * (4 * (τ - 3 / 4)) +
    deriv zigStep τ * (4 * τ ^ 2 - 7 / 4)

/-- The slope of the mixture. -/
def zigSlope (μ c a τ : ℝ) : ℝ :=
  (1 - μ) * zigHeightSlope τ + μ * (3 * a * (τ ^ 2 - c))

/-- The step is smooth. -/
theorem contDiff_zigStep : ContDiff ℝ ∞ zigStep :=
  smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)

/-- **The slopes are the derivatives.** -/
theorem hasDerivAt_zigMix (μ c a τ : ℝ) :
    HasDerivAt (zigMix μ c a) (zigSlope μ c a τ) τ := by
  have hs : HasDerivAt zigStep (deriv zigStep τ) τ :=
    (contDiff_zigStep.differentiable (by simp) τ).hasDerivAt
  have h₁ : HasDerivAt (fun x : ℝ ↦ 2 - 2 * (x + 3 / 4) ^ 2) (-4 * (τ + 3 / 4)) τ :=
    ((((hasDerivAt_id τ).add_const (3 / 4 : ℝ)).pow 2).const_mul (2 : ℝ)).const_sub 2
      |>.congr_deriv (by simp; ring)
  have h₂ : HasDerivAt (fun x : ℝ ↦ 2 * (x - 3 / 4) ^ 2 - 2) (4 * (τ - 3 / 4)) τ :=
    ((((hasDerivAt_id τ).sub_const (3 / 4 : ℝ)).pow 2).const_mul (2 : ℝ)).sub_const 2
      |>.congr_deriv (by simp; ring)
  have h₀ : HasDerivAt zigHeight (zigHeightSlope τ) τ :=
    (((hs.const_sub 1).mul h₁).add (hs.mul h₂)).congr_deriv
      (by unfold zigHeightSlope; ring)
  exact ((h₀.const_mul _).add ((((hasDerivAt_pow 3 τ).sub
    ((hasDerivAt_id τ).const_mul (3 * c))).const_mul a).const_mul μ)).congr_deriv
      (by unfold zigSlope; push_cast; ring)

/-- The step increases. -/
theorem monotone_zigStep : Monotone zigStep :=
  smoothTransition.monotone.comp fun _ _ h ↦ by linarith

/-- Off the middle the slope is exact. -/
theorem zigHeightSlope_of_abs {τ : ℝ} (h : 1 / 8 ≤ |τ|) :
    zigHeightSlope τ = 4 * (|τ| - 3 / 4) := by
  have hd := hasDerivAt_zigMix 0 0 0 τ
  have e : zigMix 0 0 0 = zigHeight := funext fun x ↦ by simp [zigMix]
  rw [e, show zigSlope 0 0 0 τ = zigHeightSlope τ by simp [zigSlope]] at hd
  -- the two closed half lines are covered by open ones and continuity
  have hc : Continuous zigHeightSlope := by
    have := contDiff_zigStep.continuous
    have := contDiff_zigStep.continuous_deriv (by simp)
    unfold zigHeightSlope
    fun_prop
  have hcl : IsClosed {x : ℝ | zigHeightSlope x = 4 * (|x| - 3 / 4)} :=
    isClosed_eq hc (continuous_const.mul (continuous_abs.sub continuous_const))
  have key : ∀ x : ℝ, HasDerivAt zigHeight (zigHeightSlope x) x := fun x ↦ by
    have := hasDerivAt_zigMix 0 0 0 x
    rwa [e, show zigSlope 0 0 0 x = zigHeightSlope x by simp [zigSlope]] at this
  rcases le_abs'.1 h with h | h
  · refine (closure_minimal (fun x (hx : x < -(1 / 8)) ↦ ?_) hcl :
      closure (Iio (-(1 / 8) : ℝ)) ⊆ _) (by rw [closure_Iio]; exact h)
    have h' : HasDerivAt zigHeight (-4 * (x + 3 / 4)) x := by
      refine HasDerivAt.congr_of_eventuallyEq ?_ (Filter.mem_of_superset (Iio_mem_nhds hx)
        fun y hy ↦ zigHeight_of_le (le_of_lt hy))
      exact ((((hasDerivAt_id x).add_const (3 / 4 : ℝ)).pow 2).const_mul (2 : ℝ)).const_sub 2
        |>.congr_deriv (by simp; ring)
    show zigHeightSlope x = _
    rw [(key x).unique h', abs_of_neg (by linarith)]
    ring
  · refine (closure_minimal (fun x (hx : 1 / 8 < x) ↦ ?_) hcl :
      closure (Ioi (1 / 8 : ℝ)) ⊆ _) (by rw [closure_Ioi]; exact h)
    have h' : HasDerivAt zigHeight (4 * (x - 3 / 4)) x := by
      refine HasDerivAt.congr_of_eventuallyEq ?_ (Filter.mem_of_superset (Ioi_mem_nhds hx)
        fun y hy ↦ zigHeight_of_ge (le_of_lt hy))
      exact ((((hasDerivAt_id x).sub_const (3 / 4 : ℝ)).pow 2).const_mul (2 : ℝ)).sub_const 2
        |>.congr_deriv (by simp; ring)
    show zigHeightSlope x = _
    rw [(key x).unique h', abs_of_pos (by linarith)]

/-- In the middle the slope is steep and downwards. -/
theorem zigHeightSlope_le {τ : ℝ} (h : |τ| ≤ 1 / 8) : zigHeightSlope τ ≤ -(5 / 2) := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  have h₃ : (0 : ℝ) ≤ zigStep τ := smoothTransition.nonneg _
  have h₄ : zigStep τ ≤ 1 := smoothTransition.le_one _
  have h₅ : 0 ≤ deriv zigStep τ := monotone_zigStep.deriv_nonneg
  have h₆ : deriv zigStep τ * (4 * τ ^ 2 - 7 / 4) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h₅ (by nlinarith)
  unfold zigHeightSlope
  nlinarith

/-- The conditions on the mixture: at a proper mixture the cubic has the critical points of the
height. -/
structure IsZigParams (μ c a : ℝ) : Prop where
  /-- The weight. -/
  mem : μ ∈ Icc (0 : ℝ) 1
  /-- The squared critical point. -/
  centre : c ∈ Icc (-1 : ℝ) 1
  /-- The factor. -/
  factor : a ∈ Icc (1 / 4 : ℝ) (1 / 2)
  /-- A proper mixture has common critical points. -/
  centre_eq : μ < 1 → c = 9 / 16

variable {μ c a τ : ℝ}

/-- **Small slopes lie near the critical points**: within an eighth for proper mixtures, and
before `5/4` in all cases. -/
theorem near_of_zigSlope_le (h : IsZigParams μ c a)
    (hτ : |zigSlope μ c a τ| ≤ (1 - μ) / 2 + μ / 64) :
    |τ| < 5 / 4 ∧ (μ < 1 → |(|τ| - 3 / 4)| ≤ 1 / 8) := by
  obtain ⟨h₀, h₁⟩ := h.mem
  obtain ⟨ha, ha'⟩ := h.factor
  obtain ⟨h₂, h₃⟩ := abs_le.1 hτ
  have hx : 0 ≤ |τ| := abs_nonneg τ
  have hsq : τ ^ 2 = |τ| ^ 2 := (sq_abs τ).symm
  rcases h₁.eq_or_lt with rfl | hμ
  · refine ⟨?_, fun h' ↦ absurd h' (lt_irrefl _)⟩
    rw [zigSlope, sub_self, zero_mul, zero_add, one_mul] at h₃
    by_contra hne
    have e₁ : 9 / 16 ≤ τ ^ 2 - c := by nlinarith [h.centre.2, not_lt.1 hne]
    nlinarith [mul_le_mul ha e₁ (by norm_num) (by linarith : (0 : ℝ) ≤ a)]
  · have hc := h.centre_eq hμ
    subst hc
    suffices key : |(|τ| - 3 / 4)| ≤ 1 / 8 from
      ⟨by linarith [(abs_le.1 key).2], fun _ ↦ key⟩
    rcases le_or_gt |τ| (1 / 8) with hm | hm
    · exfalso
      have := zigHeightSlope_le hm
      rw [zigSlope, hsq] at h₂
      have e₁ : |τ| ^ 2 - 9 / 16 ≤ -(1 / 2) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (sub_nonneg.2 h₁),
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e₁ (by linarith : (0 : ℝ) ≤ 3 * a)) h₀,
        mul_nonneg h₀ (sub_nonneg.2 ha)]
    · rw [zigSlope, zigHeightSlope_of_abs hm.le, hsq] at h₂ h₃
      rw [abs_le]
      constructor <;> by_contra hne
      · have e₁ : |τ| ^ 2 - 9 / 16 ≤ -(3 / 32) := by
          nlinarith [not_le.1 hne, mul_nonneg hx (show (0 : ℝ) ≤ 5 / 8 - |τ| by
            linarith [not_le.1 hne])]
        nlinarith [mul_nonneg h₀ (sub_nonneg.2 ha),
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e₁
            (by linarith : (0 : ℝ) ≤ 3 * a)) h₀,
          mul_lt_mul_of_pos_left (not_le.1 hne) (sub_pos.2 hμ)]
      · have e₁ : 3 / 32 ≤ |τ| ^ 2 - 9 / 16 := by nlinarith [not_le.1 hne]
        nlinarith [mul_nonneg h₀ (sub_nonneg.2 ha),
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e₁
            (by linarith : (0 : ℝ) ≤ 3 * a)) h₀,
          mul_lt_mul_of_pos_left (not_le.1 hne) (sub_pos.2 hμ)]

/-- **Up to two the height is below three** when the factor is a quarter and the squared critical
point at least `-1/16`. -/
theorem abs_zigMix_lt (hμ : μ ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (-(1 / 16) : ℝ) 1)
    (hτ : |τ| ≤ 2) : |zigMix μ c (1 / 4) τ| < 3 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hτ
  have hg : |zigHeight τ| < 3 := by
    have hs₀ : (0 : ℝ) ≤ zigStep τ := smoothTransition.nonneg _
    have hs₁ : zigStep τ ≤ 1 := smoothTransition.le_one _
    rcases le_or_gt τ (-(1 / 8)) with h | h
    · rw [zigHeight_of_le h, abs_lt]
      constructor <;> nlinarith
    rcases le_or_gt (1 / 8) τ with h' | h'
    · rw [zigHeight_of_ge h', abs_lt]
      constructor <;> nlinarith
    · rw [zigHeight, abs_lt]
      have e₁ : |2 - 2 * (τ + 3 / 4) ^ 2| < 3 := abs_lt.2 ⟨by nlinarith, by nlinarith⟩
      have e₂ : |2 * (τ - 3 / 4) ^ 2 - 2| < 3 := abs_lt.2 ⟨by nlinarith, by nlinarith⟩
      obtain ⟨e₃, e₄⟩ := abs_lt.1 e₁
      obtain ⟨e₅, e₆⟩ := abs_lt.1 e₂
      constructor <;> nlinarith
  have hP : |1 / 4 * (τ ^ 3 - 3 * c * τ)| < 3 := by
    rw [abs_lt]
    constructor <;> nlinarith [hc.1, hc.2, mul_nonneg (sub_nonneg.2 h₂) (sq_nonneg τ),
      mul_nonneg (sub_nonneg.2 h₁) (sq_nonneg τ), sq_nonneg (τ - 1), sq_nonneg (τ + 1)]
  calc |zigMix μ c (1 / 4) τ|
      ≤ (1 - μ) * |zigHeight τ| + μ * |1 / 4 * (τ ^ 3 - 3 * c * τ)| := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hμ.2), abs_of_nonneg hμ.1]
    _ < 3 := convex_Iio (3 : ℝ) (mem_Iio.2 hg) (mem_Iio.2 hP) (sub_nonneg.2 hμ.2) hμ.1
        (sub_add_cancel _ _)

end TangleGeneral.DimensionOne

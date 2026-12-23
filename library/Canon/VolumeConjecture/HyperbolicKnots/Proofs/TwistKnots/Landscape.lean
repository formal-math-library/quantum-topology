import Canon.Lemmas.Links2.Proofs.Hyperbolic.BlochWigner
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Volume.Value
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# The potential of the twist knots

The invariants of the hyperbolic twist knot with `c` crossings are a sum over one colour `x`.  In
the centred variable `u = (x + 1/2) / N - 1/2` its exponential rate is

`(lob (π/4 + π u/2) + lob (π/4 - π u/2)) / π + i π B u² / 2 - 2 π i u`, `B = 2 c - 3`,

up to complex conjugation.  For every real `B > 4` this potential has a saddle `u₀` with
`0 < Re u₀ < 1/2` and `Im u₀ < 0`.  On horizontal lines the real part is strictly concave and on
vertical lines it is convex.  So the path that goes from `-1/2` vertically to the height of the
saddle, then horizontally through it and back to `1/2` has the saddle as its only top.

## Main definitions

* `KashaevVolumeConjecture.TwistKnots.potential`: the potential, and
  `KashaevVolumeConjecture.TwistKnots.innerRate`: its part that does not depend on `c`.
* `KashaevVolumeConjecture.TwistKnots.level`: its real part, extended to the closed strip.
* `KashaevVolumeConjecture.TwistKnots.IsSaddle`: the saddle of the complete structure.

## Main results

* `KashaevVolumeConjecture.TwistKnots.exists_isSaddle`: existence, for every `B > 4`.
* `KashaevVolumeConjecture.TwistKnots.IsSaddle.level_lt`: the saddle is the only top of the path.
* `KashaevVolumeConjecture.TwistKnots.IsSaddle.re_potential_eq_blochWigner`: its value.
-/

noncomputable section

open Complex Set
open WRT.FigureEightAsymptotics (lob lobDeriv height)
open scoped Real

namespace KashaevVolumeConjecture.TwistKnots

variable {B x y X Y : ℝ} {u : ℂ}

/-- The part of the potential that all twist knots have in common. -/
def innerRate (u : ℂ) : ℂ := (lob (π / 4 + π * u / 2) + lob (π / 4 - π * u / 2)) / π

/-- The potential of the twist knots in the centred colour. -/
def potential (B : ℝ) (u : ℂ) : ℂ := innerRate u + I * π * B * u ^ 2 / 2 - 2 * π * I * u

/-- The derivative of the potential. -/
def potentialDeriv (B : ℝ) (u : ℂ) : ℂ :=
  (lobDeriv (π / 4 + π * u / 2) - lobDeriv (π / 4 - π * u / 2)) / 2 + I * π * B * u - 2 * π * I

/-- The real part of the potential at `x + i y`, extended by continuity to `x = ± 1/2`. -/
def level (B x y : ℝ) : ℝ :=
  (height (π / 4 + π * x / 2) (π * y / 2) + height (π / 4 - π * x / 2) (π * y / 2)) / π -
    π * B * x * y + 2 * π * y

/-- A critical point of the potential over `(0, 1/2)`, below the real axis. -/
structure IsSaddle (B : ℝ) (u : ℂ) : Prop where
  /-- The real part lies in `(0, 1/2)`. -/
  re_mem : u.re ∈ Ioo (0 : ℝ) (1 / 2)
  /-- The saddle lies below the real axis. -/
  im_neg : u.im < 0
  /-- The derivative vanishes. -/
  deriv_eq : potentialDeriv B u = 0

/-- The real part of the first angle. -/
theorem re_angle_add (u : ℂ) : ((π : ℂ) / 4 + π * u / 2).re = π / 4 + π * u.re / 2 := by
  simp

/-- The imaginary part of the first angle. -/
theorem im_angle_add (u : ℂ) : ((π : ℂ) / 4 + π * u / 2).im = π * u.im / 2 := by
  simp

/-- The real part of the second angle. -/
theorem re_angle_sub (u : ℂ) : ((π : ℂ) / 4 - π * u / 2).re = π / 4 - π * u.re / 2 := by
  simp

/-- The imaginary part of the second angle. -/
theorem im_angle_sub (u : ℂ) : ((π : ℂ) / 4 - π * u / 2).im = -(π * u.im / 2) := by
  simp

/-- Over the open strip both angles lie over `(0, π/2)`. -/
theorem re_angle_mem (hu : u.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    ((π : ℂ) / 4 + π * u / 2).re ∈ Ioo 0 (π / 2) ∧
      ((π : ℂ) / 4 - π * u / 2).re ∈ Ioo 0 (π / 2) := by
  rw [re_angle_add, re_angle_sub]
  have := Real.pi_pos
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [hu.1, hu.2]

/-- The potential is holomorphic over the open strip. -/
theorem hasDerivAt_potential (hu : u.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    HasDerivAt (potential B) (potentialDeriv B u) u := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := re_angle_mem hu
  have hl : HasDerivAt (fun u : ℂ => (π : ℂ) * u / 2) (π / 2) u := by
    simpa using ((hasDerivAt_id u).const_mul (π : ℂ)).div_const 2
  have ha := (WRT.FigureEightAsymptotics.hasDerivAt_lob h1.1 (by linarith [h1.2])).comp
    (h := fun u : ℂ => (π : ℂ) / 4 + π * u / 2) u (hl.const_add _)
  have hb := (WRT.FigureEightAsymptotics.hasDerivAt_lob h2.1 (by linarith [h2.2])).comp
    (h := fun u : ℂ => (π : ℂ) / 4 - π * u / 2) u (hl.const_sub _)
  refine ((((ha.add hb).div_const (π : ℂ)).add
    (((hasDerivAt_pow 2 u).const_mul (I * π * B)).div_const 2)).sub
    ((hasDerivAt_id u).const_mul (2 * π * I))).congr_deriv ?_
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
  rw [potentialDeriv]
  field_simp
  ring

/-- The second derivative of the potential. -/
theorem hasDerivAt_potentialDeriv (hu : u.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    HasDerivAt (potentialDeriv B) (I * π * B - π / Complex.cos (π * u)) u := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := re_angle_mem hu
  have hl : HasDerivAt (fun u : ℂ => (π : ℂ) * u / 2) (π / 2) u := by
    simpa using ((hasDerivAt_id u).const_mul (π : ℂ)).div_const 2
  have ha := (WRT.FigureEightAsymptotics.hasDerivAt_lobDeriv h1.1 (by linarith [h1.2])).comp
    (h := fun u : ℂ => (π : ℂ) / 4 + π * u / 2) u (hl.const_add _)
  have hb := (WRT.FigureEightAsymptotics.hasDerivAt_lobDeriv h2.1 (by linarith [h2.2])).comp
    (h := fun u : ℂ => (π : ℂ) / 4 - π * u / 2) u (hl.const_sub _)
  refine ((((ha.sub hb).div_const 2).add ((hasDerivAt_id u).const_mul (I * π * B))).sub_const
    (2 * π * I)).congr_deriv ?_
  have hs1 := WRT.FigureEightAsymptotics.re_two_mul_sin_pos h1.1 (by linarith [h1.2])
  have hs2 := WRT.FigureEightAsymptotics.re_two_mul_sin_pos h2.1 (by linarith [h2.2])
  have e1 : (π : ℂ) / 4 - π * u / 2 = π / 2 - (π / 4 + π * u / 2) := by ring
  have e2 : (π : ℂ) * u = 2 * (π / 4 + π * u / 2) - π / 2 := by ring
  rw [e1, Complex.sin_pi_div_two_sub] at hs2
  rw [e1, Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin, Complex.sin_pi_div_two_sub,
    Complex.cos_pi_div_two_sub, e2, Complex.cos_sub_pi_div_two, Complex.sin_two_mul, ← e2]
  have n1 : Complex.sin (π / 4 + π * u / 2) ≠ 0 := fun h => by simp [h] at hs1
  have n2 : Complex.cos (π / 4 + π * u / 2) ≠ 0 := fun h => by simp [h] at hs2
  have h := Complex.sin_sq_add_cos_sq (π / 4 + π * u / 2)
  generalize Complex.sin (π / 4 + π * u / 2) = a at *
  generalize Complex.cos (π / 4 + π * u / 2) = b at *
  field_simp
  linear_combination -h

/-- Over the open strip the real part of the potential is `level`. -/
theorem re_potential (hu : u.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    (potential B u).re = level B u.re u.im := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := re_angle_mem hu
  rw [potential, innerRate, sub_re, add_re, div_ofReal_re, add_re,
    WRT.FigureEightAsymptotics.re_lob h1.1 (by linarith [h1.2]),
    WRT.FigureEightAsymptotics.re_lob h2.1 (by linarith [h2.2]), im_angle_sub,
    WRT.FigureEightAsymptotics.height_neg ⟨h2.1.le, by linarith [h2.2]⟩, re_angle_add,
    re_angle_sub, im_angle_add, level]
  simp [sq]
  ring

/-- The Bloch–Wigner values of the shapes `i w` and `i / w`, `w = exp (π i u)`. -/
theorem blochWigner_add_blochWigner (B : ℝ) (hu : u.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    blochWigner (I * cexp (π * I * u)) + blochWigner (I * cexp (-(π * I * u))) =
      π * (potential B u).re + π * u.im * (potentialDeriv B u).im := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := re_angle_mem hu
  have e1 : cexp (2 * I * (π / 4 + π * u / 2)) = I * cexp (π * I * u) := by
    rw [show 2 * I * (π / 4 + π * u / 2) = π / 2 * I + π * I * u by ring, exp_add,
      exp_pi_div_two_mul_I]
  have e2 : cexp (2 * I * (π / 4 - π * u / 2)) = I * cexp (-(π * I * u)) := by
    rw [show 2 * I * (π / 4 - π * u / 2) = π / 2 * I + -(π * I * u) by ring, exp_add,
      exp_pi_div_two_mul_I]
  have ha := WRT.FigureEightAsymptotics.re_lob_eq_blochWigner h1
  have hb := WRT.FigureEightAsymptotics.re_lob_eq_blochWigner h2
  rw [e1, im_angle_add, Published2.Links.BlochWigner.blochWigner_eq] at ha
  rw [e2, im_angle_sub, Published2.Links.BlochWigner.blochWigner_eq] at hb
  rw [potential, innerRate, sub_re, add_re, div_ofReal_re, add_re, ha, hb]
  simp only [potentialDeriv, sq, sub_im, add_im, div_ofNat_re, div_ofNat_im, mul_im, mul_re, I_re,
    I_im, ofReal_re, ofReal_im, re_ofNat, im_ofNat, Published2.IdealTetrahedron.blochWigner]
  generalize (lobDeriv (π / 4 + π * u / 2)).im = a
  generalize (lobDeriv (π / 4 - π * u / 2)).im = b
  field_simp
  ring

/-- On the horizontal lines of the closed strip the level is strictly concave. -/
theorem strictConcaveOn_level (B y : ℝ) :
    StrictConcaveOn ℝ (Icc (-(1 / 2)) (1 / 2)) fun x => level B x y := by
  have hπ := Real.pi_pos
  refine ⟨convex_Icc _ _, fun a ha b hb hab μ ν hμ hν hμν => ?_⟩
  have hmem : ∀ a ∈ Icc (-(1 / 2) : ℝ) (1 / 2), π / 4 + π * a / 2 ∈ Icc 0 (π / 2) ∧
      π / 4 - π * a / 2 ∈ Icc 0 (π / 2) := fun a ha => by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [ha.1, ha.2]
  have h1 := (WRT.FigureEightAsymptotics.strictConcaveOn_height (π * y / 2)).2 (hmem a ha).1
    (hmem b hb).1 (fun h => hab (by nlinarith)) hμ hν hμν
  have h2 := (WRT.FigureEightAsymptotics.strictConcaveOn_height (π * y / 2)).2 (hmem a ha).2
    (hmem b hb).2 (fun h => hab (by nlinarith)) hμ hν hμν
  simp only [smul_eq_mul, level] at h1 h2 ⊢
  rw [show μ * (π / 4 + π * a / 2) + ν * (π / 4 + π * b / 2) = π / 4 + π * (μ * a + ν * b) / 2 by
    linear_combination π / 4 * hμν] at h1
  rw [show μ * (π / 4 - π * a / 2) + ν * (π / 4 - π * b / 2) = π / 4 - π * (μ * a + ν * b) / 2 by
    linear_combination π / 4 * hμν] at h2
  have h3 := div_lt_div_of_pos_right (add_lt_add h1 h2) hπ
  have e : (2 * π * y) = μ * (2 * π * y) + ν * (2 * π * y) := by
    linear_combination -(2 * π * y) * hμν
  calc _ = (μ * height (π / 4 + π * a / 2) (π * y / 2) +
          ν * height (π / 4 + π * b / 2) (π * y / 2) +
        (μ * height (π / 4 - π * a / 2) (π * y / 2) +
          ν * height (π / 4 - π * b / 2) (π * y / 2))) / π -
        π * B * (μ * a + ν * b) * y + (μ * (2 * π * y) + ν * (2 * π * y)) := by ring
    _ < _ := by rw [← e]; linarith

/-- On the vertical lines of the closed strip the level is convex. -/
theorem convexOn_level (B : ℝ) (hx : x ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    ConvexOn ℝ univ (level B x) := by
  have hπ := Real.pi_pos
  have h1 : π / 4 + π * x / 2 ∈ Icc 0 (π / 2) := by constructor <;> nlinarith [hx.1, hx.2]
  have h2 : π / 4 - π * x / 2 ∈ Icc 0 (π / 2) := by constructor <;> nlinarith [hx.1, hx.2]
  refine ⟨convex_univ, fun a _ b _ μ ν hμ hν hμν => ?_⟩
  have h1 := (WRT.FigureEightAsymptotics.convexOn_height h1).2 (mem_univ (π * a / 2))
    (mem_univ (π * b / 2)) hμ hν hμν
  have h2 := (WRT.FigureEightAsymptotics.convexOn_height h2).2 (mem_univ (π * a / 2))
    (mem_univ (π * b / 2)) hμ hν hμν
  simp only [smul_eq_mul, level] at h1 h2 ⊢
  rw [show μ * (π * a / 2) + ν * (π * b / 2) = π * (μ * a + ν * b) / 2 by ring] at h1 h2
  have h3 := div_le_div_of_nonneg_right (add_le_add h1 h2) hπ.le
  calc _ ≤ (μ * height (π / 4 + π * x / 2) (π * a / 2) +
          ν * height (π / 4 + π * x / 2) (π * b / 2) +
        (μ * height (π / 4 - π * x / 2) (π * a / 2) +
          ν * height (π / 4 - π * x / 2) (π * b / 2))) / π -
        π * B * x * (μ * a + ν * b) + 2 * π * (μ * a + ν * b) := by linarith
    _ = _ := by ring

/-- At the right end the level is linear above and below the real axis. -/
theorem level_half (B y : ℝ) : level B (1 / 2) y = π * |y| / 2 - π * (B - 4) * y / 2 := by
  have hπ := Real.pi_pos
  have h1 : height (π / 2) (π * y / 2) = 0 := by
    have h := WRT.FigureEightAsymptotics.abs_height_sub_le
      (x := π / 2) ⟨by positivity, le_rfl⟩ (π * y / 2) 0
    rw [show (π - 2 * (π / 2)) * |π * y / 2 - 0| = 0 by ring,
      WRT.FigureEightAsymptotics.height_zero_right, Hyperbolic.lobachevsky_pi_div_two] at h
    simpa using abs_eq_zero.1 (le_antisymm h (abs_nonneg _))
  rw [level, show π / 4 + π * (1 / 2) / 2 = π / 2 by ring,
    show π / 4 - π * (1 / 2) / 2 = 0 by ring, h1, WRT.FigureEightAsymptotics.height_zero_left,
    show |π * y / 2| = π * |y| / 2 by rw [abs_div, abs_mul, abs_of_pos hπ, abs_two]]
  field_simp
  ring

/-- The hyperbolic tangent is nonnegative on the nonnegative reals. -/
theorem tanh_nonneg (h : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.2 h) (Real.cosh_pos x).le

/-- The hyperbolic tangent is monotone. -/
theorem tanh_monotone : Monotone Real.tanh := fun x y h => by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_le_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _)]
  linarith [Real.sinh_sub y x, Real.sinh_nonneg_iff.2 (sub_nonneg.2 h)]

/-- The hyperbolic tangent is continuous. -/
theorem continuous_tanh : Continuous Real.tanh := by
  rw [funext Real.tanh_eq_sinh_div_cosh]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'

/-- The real form of the saddle equations has a solution. -/
theorem exists_real_saddle (hB : 4 < B) :
    ∃ X Y : ℝ, X ∈ Ioo 0 (π / 2) ∧ 0 < Y ∧ Real.sin X = Real.cosh Y * Real.tanh (B * Y) ∧
      Real.arctan (Real.sinh Y / Real.cos X) = 2 * π - B * X := by
  have hπ := Real.pi_pos
  have hB0 : 0 < B := by linarith
  set T := 2 * π / B with hT
  have hT0 : 0 < T := by positivity
  have hT1 : T < π / 2 := by rw [hT, div_lt_div_iff₀ hB0 two_pos]; nlinarith
  set S : ℝ → ℝ := fun Y => Real.cosh Y * Real.tanh (B * Y) with hS
  have hSc : Continuous S := Real.continuous_cosh.mul (continuous_tanh.comp (by fun_prop))
  have hS0 : S 0 = 0 := by simp [hS]
  have hSmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → S a ≤ S b := fun a b ha hab =>
    mul_le_mul (Real.cosh_le_cosh.2 (by rwa [abs_of_nonneg ha, abs_of_nonneg (ha.trans hab)]))
      (tanh_monotone (by nlinarith)) (tanh_nonneg (by positivity)) (Real.cosh_pos b).le
  have hS1 : 1 ≤ S 1 := by
    have h1 : Real.tanh 1 ≤ Real.tanh (B * 1) := tanh_monotone (by linarith)
    have h2 : Real.cosh 1 * Real.tanh 1 = Real.sinh 1 := by
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp
    have h3 : (1 : ℝ) ≤ Real.sinh 1 := Real.self_le_sinh_iff.2 zero_le_one
    calc (1 : ℝ) ≤ Real.cosh 1 * Real.tanh 1 := by rw [h2]; exact h3
      _ ≤ S 1 := mul_le_mul_of_nonneg_left h1 (Real.cosh_pos 1).le
  obtain ⟨b, hb, hbS⟩ := intermediate_value_Icc zero_le_one hSc.continuousOn
    (show Real.sin T ∈ Icc (S 0) (S 1) by
      rw [hS0]
      exact ⟨(Real.sin_pos_of_pos_of_lt_pi hT0 (by linarith)).le, (Real.sin_le_one T).trans hS1⟩)
  have hle : ∀ y ∈ Icc 0 b, S y ≤ Real.sin T := fun y hy => hbS ▸ hSmono y b hy.1 hy.2
  have hlt1 : Real.sin T < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl hT1
  have hnn : ∀ y ∈ Icc 0 b, 0 ≤ S y := fun y hy => hS0 ▸ hSmono 0 y le_rfl hy.1
  have hcos : ∀ y ∈ Icc 0 b, 0 < Real.cos (Real.arcsin (S y)) := fun y hy => by
    rw [Real.cos_arcsin]
    exact Real.sqrt_pos.2 (by nlinarith [hle y hy, hnn y hy])
  have hHc : ContinuousOn (fun y => Real.arctan (Real.sinh y / Real.cos (Real.arcsin (S y))) +
      B * Real.arcsin (S y)) (Icc 0 b) :=
    (Real.continuous_arctan.comp_continuousOn (Real.continuous_sinh.continuousOn.div
      (Real.continuous_cos.comp (Real.continuous_arcsin.comp hSc)).continuousOn
      fun y hy => (hcos y hy).ne')).add
      (continuous_const.mul (Real.continuous_arcsin.comp hSc)).continuousOn
  obtain ⟨Y, hY, hYe⟩ := intermediate_value_Icc hb.1 hHc (show 2 * π ∈ Icc _ _ by
    constructor
    · simp [hS0, hπ.le]
    · have h1 : B * Real.arcsin (S b) = 2 * π := by
        rw [hbS, Real.arcsin_sin (by linarith) hT1.le, hT]; field_simp
      have h2 : 0 ≤ Real.arctan (Real.sinh b / Real.cos (Real.arcsin (S b))) :=
        Real.arctan_nonneg.2 (div_nonneg (Real.sinh_nonneg_iff.2 hb.1) (hcos b ⟨hb.1, le_rfl⟩).le)
      linarith)
  simp only at hYe
  have hY0 : 0 < Y := hY.1.lt_of_ne fun h => by
    rw [← h] at hYe
    simp [hS0] at hYe
  have hSY : 0 < S Y := mul_pos (Real.cosh_pos Y) (by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 (by positivity)) (Real.cosh_pos _))
  exact ⟨Real.arcsin (S Y), Y, ⟨Real.arcsin_pos.2 hSY,
    Real.arcsin_lt_pi_div_two.2 ((hle Y hY).trans_lt hlt1)⟩, hY0,
    Real.sin_arcsin (by linarith) ((hle Y hY).trans hlt1.le), by linarith⟩

/-- The real part of the difference of the two derivatives. -/
theorem log_ratio (h : Real.sin X = Real.cosh Y * Real.tanh (B * Y)) :
    Real.log (4 * (Real.sin (π / 4 + X / 2) ^ 2 + Real.sinh (Y / 2) ^ 2)) -
      Real.log (4 * (Real.sin (π / 4 - X / 2) ^ 2 + Real.sinh (Y / 2) ^ 2)) = 2 * (B * Y) := by
  have h1 : 4 * (Real.sin (π / 4 + X / 2) ^ 2 + Real.sinh (Y / 2) ^ 2) =
      2 * Real.cosh Y * (1 + Real.tanh (B * Y)) := by
    have e1 := Real.cos_two_mul (π / 4 + X / 2)
    have e2 := Real.cosh_two_mul (Y / 2)
    rw [show 2 * (π / 4 + X / 2) = X + π / 2 by ring, Real.cos_add_pi_div_two] at e1
    rw [mul_div_cancel₀ Y two_ne_zero, Real.cosh_sq] at e2
    nlinarith [Real.sin_sq_add_cos_sq (π / 4 + X / 2)]
  have h2 : 4 * (Real.sin (π / 4 - X / 2) ^ 2 + Real.sinh (Y / 2) ^ 2) =
      2 * Real.cosh Y * (1 - Real.tanh (B * Y)) := by
    have e1 := Real.cos_two_mul (π / 4 - X / 2)
    have e2 := Real.cosh_two_mul (Y / 2)
    rw [show 2 * (π / 4 - X / 2) = π / 2 - X by ring, Real.cos_pi_div_two_sub] at e1
    rw [mul_div_cancel₀ Y two_ne_zero, Real.cosh_sq] at e2
    nlinarith [Real.sin_sq_add_cos_sq (π / 4 - X / 2)]
  have ht := abs_lt.1 (Real.abs_tanh_lt_one (B * Y))
  have hc := Real.cosh_pos Y
  rw [h1, h2, ← Real.log_div (by nlinarith) (by nlinarith), mul_div_mul_left _ _ (by positivity)]
  have e := Real.artanh_eq_half_log (x := Real.tanh (B * Y)) ⟨ht.1.le, ht.2.le⟩
  rw [Real.artanh_tanh] at e
  linarith

/-- The sum of the arguments of the two sines. -/
theorem arg_sub_arg (hX : X ∈ Ioo 0 (π / 2)) (Y : ℝ) :
    arg (Complex.sin ((π / 4 - X / 2 : ℝ) + (Y / 2 : ℝ) * I)) -
        arg (Complex.sin ((π / 4 + X / 2 : ℝ) + (-(Y / 2) : ℝ) * I)) =
      Real.arctan (Real.sinh Y / Real.cos X) := by
  have hπ := Real.pi_pos
  have hs1 := Real.sin_pos_of_pos_of_lt_pi (x := π / 4 - X / 2) (by linarith [hX.2])
    (by linarith [hX.1])
  have hs2 := Real.sin_pos_of_pos_of_lt_pi (x := π / 4 + X / 2) (by linarith [hX.1])
    (by linarith [hX.2])
  have hcX := Real.cos_pos_of_mem_Ioo ⟨by linarith [hX.1], hX.2⟩
  have hc1 : Real.cos (π / 4 - X / 2) = Real.sin (π / 4 + X / 2) := by
    rw [← Real.cos_pi_div_two_sub]; ring_nf
  have hc2 : Real.cos (π / 4 + X / 2) = Real.sin (π / 4 - X / 2) := by
    rw [← Real.cos_pi_div_two_sub]; ring_nf
  have hprod : 2 * Real.sin (π / 4 - X / 2) * Real.sin (π / 4 + X / 2) = Real.cos X := by
    have := Real.two_mul_sin_mul_sin (π / 4 - X / 2) (π / 4 + X / 2)
    rw [this, show π / 4 - X / 2 - (π / 4 + X / 2) = -X by ring,
      show π / 4 - X / 2 + (π / 4 + X / 2) = π / 2 by ring, Real.cos_neg, Real.cos_pi_div_two,
      sub_zero]
  have hsum : Real.sin (π / 4 - X / 2) ^ 2 + Real.sin (π / 4 + X / 2) ^ 2 = 1 := by
    rw [← hc1, Real.sin_sq_add_cos_sq]
  have ht2 : Real.tanh (Y / 2) ^ 2 < 1 := by
    have h := abs_lt.1 (Real.abs_tanh_lt_one (Y / 2))
    nlinarith [h.1, h.2]
  have hch := Real.cosh_pos (Y / 2)
  have hch2 := Real.cosh_sq (Y / 2)
  have hsh : Real.sinh Y = 2 * Real.sinh (Y / 2) * Real.cosh (Y / 2) := by
    rw [← Real.sinh_two_mul, mul_div_cancel₀ Y two_ne_zero]
  rw [WRT.FigureEightAsymptotics.arg_sin_eq_arctan (by linarith [hX.2]) (by linarith [hX.1]),
    WRT.FigureEightAsymptotics.arg_sin_eq_arctan (by linarith [hX.1]) (by linarith [hX.2]),
    Real.tanh_neg, mul_neg, Real.arctan_neg, sub_neg_eq_add, hc1, hc2]
  clear hc1 hc2
  generalize Real.sin (π / 4 - X / 2) = a at *
  generalize Real.sin (π / 4 + X / 2) = b at *
  have h3 : b / a * Real.tanh (Y / 2) * (a / b * Real.tanh (Y / 2)) = Real.tanh (Y / 2) ^ 2 := by
    field_simp
  rw [Real.arctan_add (by rwa [h3]), h3, hsh, ← hprod]
  congr 1
  rw [Real.tanh_eq_sinh_div_cosh] at ht2 ⊢
  generalize Real.sinh (Y / 2) = c at *
  generalize Real.cosh (Y / 2) = d at *
  have h4 : 1 - (c / d) ^ 2 = 1 / d ^ 2 := by
    field_simp
    linarith
  rw [h4]
  field_simp
  linear_combination c * hsum

/-- **Existence of the saddle**, for every `B > 4`. -/
theorem exists_isSaddle (hB : 4 < B) : ∃ u, IsSaddle B u := by
  have hπ := Real.pi_pos
  obtain ⟨X, Y, hX, hY, h1, h2⟩ := exists_real_saddle hB
  have hre : (((X - Y * I) / π : ℂ)).re = X / π := by simp [div_ofReal_re]
  have him : (((X - Y * I) / π : ℂ)).im = -Y / π := by simp [div_ofReal_im]
  refine ⟨(X - Y * I) / π, ?_, ?_, ?_⟩
  · rw [hre]
    exact ⟨div_pos hX.1 hπ, by rw [div_lt_div_iff₀ hπ two_pos]; linarith [hX.2]⟩
  · rw [him]
    exact div_neg_of_neg_of_pos (by linarith) hπ
  · have hπc : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
    have ea : (π : ℂ) / 4 + π * ((X - Y * I) / π) / 2 =
        ((π / 4 + X / 2 : ℝ) : ℂ) + ((-(Y / 2) : ℝ) : ℂ) * I := by
      push_cast; field_simp; ring
    have eb : (π : ℂ) / 4 - π * ((X - Y * I) / π) / 2 =
        ((π / 4 - X / 2 : ℝ) : ℂ) + ((Y / 2 : ℝ) : ℂ) * I := by
      push_cast; field_simp; ring
    have ra : (((π / 4 + X / 2 : ℝ) : ℂ) + ((-(Y / 2) : ℝ) : ℂ) * I).re = π / 4 + X / 2 := by simp
    have rb : (((π / 4 - X / 2 : ℝ) : ℂ) + ((Y / 2 : ℝ) : ℂ) * I).re = π / 4 - X / 2 := by simp
    have ia : (((π / 4 + X / 2 : ℝ) : ℂ) + ((-(Y / 2) : ℝ) : ℂ) * I).im = -(Y / 2) := by simp
    have ib : (((π / 4 - X / 2 : ℝ) : ℂ) + ((Y / 2 : ℝ) : ℂ) * I).im = Y / 2 := by simp
    have ha0 : 0 < (((π / 4 + X / 2 : ℝ) : ℂ) + ((-(Y / 2) : ℝ) : ℂ) * I).re := by
      rw [ra]; linarith [hX.1]
    have ha1 : (((π / 4 + X / 2 : ℝ) : ℂ) + ((-(Y / 2) : ℝ) : ℂ) * I).re < π := by
      rw [ra]; linarith [hX.2]
    have hb0 : 0 < (((π / 4 - X / 2 : ℝ) : ℂ) + ((Y / 2 : ℝ) : ℂ) * I).re := by
      rw [rb]; linarith [hX.2]
    have hb1 : (((π / 4 - X / 2 : ℝ) : ℂ) + ((Y / 2 : ℝ) : ℂ) * I).re < π := by
      rw [rb]; linarith [hX.1]
    have hl : I * π * B * ((X - Y * I) / π) = ((B * Y : ℝ) : ℂ) + ((B * X : ℝ) : ℂ) * I := by
      push_cast
      field_simp
      linear_combination (-(B * Y : ℂ)) * I_sq
    rw [potentialDeriv, ea, eb, hl]
    apply Complex.ext
    · have e1 := WRT.FigureEightAsymptotics.re_lobDeriv_eq ha0 ha1
      have e2 := WRT.FigureEightAsymptotics.re_lobDeriv_eq hb0 hb1
      rw [ra, ia, Real.sinh_neg, neg_sq] at e1
      rw [rb, ib] at e2
      have := log_ratio h1
      simp only [sub_re, add_re, div_ofNat_re, e1, e2, ofReal_re, mul_re, ofReal_im, I_re, I_im,
        re_ofNat, im_ofNat, mul_zero, zero_mul, sub_zero, mul_one, zero_re, mul_im, add_zero]
      linarith
    · have e1 := WRT.FigureEightAsymptotics.im_lobDeriv ha0 ha1
      have e2 := WRT.FigureEightAsymptotics.im_lobDeriv hb0 hb1
      have := arg_sub_arg hX Y
      simp only [sub_im, add_im, div_ofNat_im, e1, e2, ofReal_re, mul_re, ofReal_im, I_re, I_im,
        re_ofNat, im_ofNat, mul_zero, zero_mul, sub_zero, mul_one, zero_im, mul_im, add_zero,
        zero_add]
      linarith

namespace IsSaddle

/-- A saddle lies over the open strip. -/
theorem re_mem_strip (h : IsSaddle B u) : u.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) :=
  ⟨by linarith [h.re_mem.1], h.re_mem.2⟩

/-- The saddle is the strict top of the horizontal line through it, on the closed strip. -/
theorem level_lt (h : IsSaddle B u) (hx : x ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) (hne : x ≠ u.re) :
    level B x u.im < (potential B u).re := by
  have hs := h.re_mem_strip
  have hd : HasDerivAt (fun x => level B x u.im) 0 u.re := by
    have hl : HasDerivAt (fun z : ℂ => potential B (z + u.im * I)) (potentialDeriv B u)
        ((u.re : ℝ) : ℂ) := by
      have hu := hasDerivAt_potential (B := B) hs
      rw [← re_add_im u] at hu
      simpa using hu.comp_add_const ((u.re : ℝ) : ℂ) ((u.im : ℂ) * I)
    rw [h.deriv_eq] at hl
    refine (hl.real_of_complex.congr_of_eventuallyEq ?_).congr_deriv zero_re
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
    rw [re_potential (by simpa using hy)]
    simp
  rw [re_potential hs]
  have hc := strictConcaveOn_level B u.im
  have hu := Ioo_subset_Icc_self hs
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hc.lt_slope_of_hasDerivAt hx hu hlt hd
    rw [slope_def_field] at this
    linarith [(div_pos_iff_of_pos_right (sub_pos.2 hlt)).1 this]
  · have := hc.slope_lt_of_hasDerivAt hu hx hgt hd
    rw [slope_def_field] at this
    linarith [(div_lt_iff₀ (sub_pos.2 hgt)).1 this]

/-- **The value at the saddle** is `1 / π` times the sum of the Bloch–Wigner values of the shapes
`i w` and `i / w`, `w = exp (π i u)`. -/
theorem re_potential_eq_blochWigner (h : IsSaddle B u) :
    π * (potential B u).re =
      blochWigner (I * cexp (π * I * u)) + blochWigner (I * cexp (-(π * I * u))) := by
  rw [blochWigner_add_blochWigner B h.re_mem_strip, h.deriv_eq, zero_im, mul_zero, add_zero]

end IsSaddle

end KashaevVolumeConjecture.TwistKnots

end

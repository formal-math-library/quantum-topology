import Canon.Other.Proofs.Lemmas.Topology.Plane.SlitPush.Shear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Profiles for the opening of a slit

The cut-off on the line, the decreasing profile along a slit, and the function that is positive
between two rays from the origin.

## Main definitions

* `Canon.SlitPush.plateau`, `Canon.SlitPush.rayFunction`

## Main results

* `Canon.SlitPush.exists_profile`, `Canon.SlitPush.rayFunction_sign`
-/

noncomputable section

open Set Filter Topology Function Real
open scoped ContDiff

namespace Canon.SlitPush

/-- A bump equal to one on `[-1, 1]` and zero off `(-2, 2)`. -/
def plateau (x : ℝ) : ℝ := Real.smoothTransition (2 - x) * Real.smoothTransition (2 + x)

/-- The bump is smooth. -/
theorem contDiff_plateau : ContDiff ℝ ∞ plateau :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))

/-- The bump is one near zero. -/
theorem plateau_eq_one {x : ℝ} (h : |x| ≤ 1) : plateau x = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [plateau, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

/-- The bump is zero far out. -/
theorem plateau_eq_zero {x : ℝ} (h : 2 ≤ |x|) : plateau x = 0 := by
  rcases le_abs'.1 h with h' | h'
  · rw [plateau, Real.smoothTransition.zero_of_nonpos (show 2 + x ≤ 0 by linarith), mul_zero]
  · rw [plateau, Real.smoothTransition.zero_of_nonpos (show 2 - x ≤ 0 by linarith), zero_mul]

/-- The bump stays in the unit interval. -/
theorem plateau_mem_Icc (x : ℝ) : plateau x ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

/-- The derivative of the bump is bounded. -/
theorem exists_abs_deriv_plateau_le : ∃ M > 0, ∀ x, |deriv plateau x| ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (contDiff_plateau.continuous_deriv (by simp)).continuousOn
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun x => ?_⟩
  rcases le_or_gt |x| 2 with h | h
  · exact (hC x (abs_le.1 h)).trans (le_max_left _ _)
  · have e : plateau =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds h] with y hy
      exact plateau_eq_zero hy.le
    rw [e.deriv_eq, deriv_const, abs_zero]
    exact le_max_of_le_right zero_le_one

/-- A decreasing function from `1` at `0` to zero beyond `U`, of slope above `-1`, linear on
`[0, 1]`. -/
theorem exists_profile {U : ℝ} (hU : 1 < U) :
    ∃ (ψ : ℝ → ℝ) (d : ℝ), ContDiff ℝ ∞ ψ ∧ 0 < d ∧ d ≤ 1 ∧
      (∀ u ∈ Icc (0 : ℝ) 1, u + ψ u = 1 + d * u) ∧ (∀ u, U ≤ u → ψ u = 0) ∧
      (∀ u, 0 ≤ u → 0 ≤ ψ u) ∧ ∀ u, -1 < deriv ψ u ∧ deriv ψ u ≤ 0 := by
  set η := (U - 1) / 2 with hη
  set w : ℝ → ℝ := fun s => Real.smoothTransition ((U - s) / η)
  have hη0 : 0 < η := by rw [hη]; linarith
  have hw : ContDiff ℝ ∞ w :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const η)
  have hw1 : ∀ s, s ≤ 1 + η → w s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hη0]; linarith)
  have hw0 : ∀ s, U ≤ s → w s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη0.le)
  have hwn : ∀ s, 0 ≤ w s := fun s => Real.smoothTransition.nonneg _
  set I : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, w s
  have hI : ∀ u, HasDerivAt I (w u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right (hw.continuous.intervalIntegrable _ _)
      (hw.continuous.stronglyMeasurableAtFilter _ _) hw.continuous.continuousAt
  have hIm : Monotone I := monotone_of_deriv_nonneg (fun u => (hI u).differentiableAt)
    fun u => by rw [(hI u).deriv]; exact hwn u
  have hIc : ContDiff ℝ ∞ I := by
    refine contDiff_infty_iff_deriv.2 ⟨fun u => (hI u).differentiableAt, ?_⟩
    rwa [show deriv I = w from funext fun u => (hI u).deriv]
  have hlin : ∀ u ∈ Icc (0 : ℝ) (1 + η), I u = u := by
    intro u hu
    have : I u = ∫ _ in (0 : ℝ)..u, (1 : ℝ) := intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le hu.1] at hs
      exact hw1 s (hs.2.trans hu.2)
    simpa using this
  set L := I U with hL_def
  have hL : 1 < L := by
    have h := hIm (show 1 + η ≤ U by rw [hη]; linarith)
    rw [hlin (1 + η) ⟨by linarith, le_rfl⟩] at h
    linarith
  have hconst : ∀ u, U ≤ u → I u = L := by
    intro u hu
    have h1 := intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := U) (c := u)
      (hw.continuous.intervalIntegrable _ _) (hw.continuous.intervalIntegrable _ _)
      (μ := MeasureTheory.volume)
    have h2 : ∫ s in U..u, w s = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_,
        intervalIntegral.integral_zero]
      rw [uIcc_of_le hu] at hs
      exact hw0 s hs.1
    rw [h2, add_zero] at h1
    exact h1.symm
  refine ⟨fun u => 1 - I u / L, 1 - 1 / L, contDiff_const.sub (hIc.div_const _), ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [sub_pos, div_lt_one (by linarith)]; exact hL
  · linarith [show 0 ≤ 1 / L by positivity]
  · intro u hu
    simp only
    rw [hlin u ⟨hu.1, hu.2.trans (by linarith)⟩]
    ring
  · intro u hu
    simp only
    rw [hconst u hu, div_self (by linarith), sub_self]
  · intro u _
    rw [sub_nonneg, div_le_one (by linarith)]
    rcases le_total u U with h | h
    exacts [hIm h, (hconst u h).le]
  · intro u
    rw [((hI u).div_const L).const_sub 1 |>.deriv]
    refine ⟨?_, neg_nonpos.2 (div_nonneg (hwn u) (by linarith))⟩
    rw [neg_lt_neg_iff, div_lt_one (by linarith)]
    exact (Real.smoothTransition.le_one _).trans_lt hL

/-- Positive between the rays of slope `± m` in the right half plane, zero on them. -/
def rayFunction (m : ℝ) (ζ : ℂ) : ℝ := ζ.re / ‖ζ‖ - (√(1 + m ^ 2))⁻¹

variable {m : ℝ} {ζ : ℂ}

/-- The ray function is constant on rays. -/
theorem rayFunction_mul (m : ℝ) {t : ℝ} (ht : 0 < t) (ζ : ℂ) :
    rayFunction m ((t : ℂ) * ζ) = rayFunction m ζ := by
  simp only [rayFunction, Complex.re_ofReal_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ht.le]
  rw [mul_div_mul_left _ _ ht.ne']

/-- The ray function is smooth off the origin. -/
theorem contDiffAt_rayFunction (m : ℝ) (hζ : ζ ≠ 0) : ContDiffAt ℝ ∞ (rayFunction m) ζ :=
  (Complex.reCLM.contDiff.contDiffAt.div (contDiffAt_norm ℝ hζ) (norm_ne_zero_iff.2 hζ)).sub
    contDiffAt_const

/-- The ray function is negative on the left half plane. -/
theorem rayFunction_neg_of_re_nonpos (m : ℝ) (h : ζ.re ≤ 0) : rayFunction m ζ < 0 := by
  have : ζ.re / ‖ζ‖ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h (norm_nonneg _)
  have : 0 < (√(1 + m ^ 2))⁻¹ := by positivity
  simp only [rayFunction]
  linarith

/-- In the right half plane the sign of the ray function is that of `m re - |im|`. -/
theorem rayFunction_sign (hm : 0 < m) (h : 0 < ζ.re) :
    (0 < rayFunction m ζ ↔ |ζ.im| < m * ζ.re) ∧ (rayFunction m ζ = 0 ↔ |ζ.im| = m * ζ.re) := by
  have hs : 0 < √(1 + m ^ 2) := by positivity
  have hn : 0 < ‖ζ‖ := norm_pos_iff.2 fun h0 => by simp [h0] at h
  have hns : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have key : (ζ.re * √(1 + m ^ 2)) ^ 2 - ‖ζ‖ ^ 2 = (m * ζ.re) ^ 2 - |ζ.im| ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), hns, sq_abs]; ring
  have e : rayFunction m ζ = (ζ.re * √(1 + m ^ 2) - ‖ζ‖) / (‖ζ‖ * √(1 + m ^ 2)) := by
    simp only [rayFunction]; field_simp
  have hx : 0 ≤ ζ.re * √(1 + m ^ 2) := by positivity
  have hy : 0 ≤ m * ζ.re := by positivity
  refine ⟨?_, ?_⟩
  · rw [e, div_pos_iff_of_pos_right (by positivity), sub_pos,
      ← pow_lt_pow_iff_left₀ hn.le hx two_ne_zero,
      ← pow_lt_pow_iff_left₀ (abs_nonneg _) hy two_ne_zero]
    constructor <;> intro <;> linarith
  · rw [e, div_eq_zero_iff, or_iff_left (by positivity : ‖ζ‖ * √(1 + m ^ 2) ≠ 0), sub_eq_zero,
      ← pow_left_inj₀ hx hn.le two_ne_zero, ← pow_left_inj₀ (abs_nonneg _) hy two_ne_zero]
    constructor <;> intro <;> linarith

/-- Off the axis the ray function grows to the right. -/
theorem fderiv_rayFunction_one_pos (m : ℝ) (h : ζ.im ≠ 0) :
    0 < fderiv ℝ (rayFunction m) ζ 1 := by
  have hζ : ζ ≠ 0 := fun h0 => h (by simp [h0])
  have hd := hasDerivAt_line (u := ζ.re) (v := ζ.im)
    ((contDiffAt_rayFunction m hζ).differentiableAt (by simp))
  have hn : ∀ u : ℝ, ‖(⟨u, ζ.im⟩ : ℂ)‖ = √(u ^ 2 + ζ.im ^ 2) := fun u => by
    rw [← Real.sqrt_sq (norm_nonneg (⟨u, ζ.im⟩ : ℂ)), Complex.sq_norm, Complex.normSq_apply]
    ring_nf
  have hpos : 0 < ζ.re ^ 2 + ζ.im ^ 2 := by positivity
  have h2 : HasDerivAt (fun u : ℝ => rayFunction m ⟨u, ζ.im⟩)
      ((1 * √(ζ.re ^ 2 + ζ.im ^ 2) - ζ.re * (2 * ζ.re / (2 * √(ζ.re ^ 2 + ζ.im ^ 2)))) /
        √(ζ.re ^ 2 + ζ.im ^ 2) ^ 2) ζ.re := by
    simp only [rayFunction, hn]
    have hs : HasDerivAt (fun u : ℝ => u ^ 2 + ζ.im ^ 2) (2 * ζ.re) ζ.re := by
      simpa using ((hasDerivAt_id' ζ.re).fun_pow 2).add_const (ζ.im ^ 2)
    exact ((hasDerivAt_id' ζ.re).div (hs.sqrt hpos.ne') (by positivity)).sub_const _
  have e : fderiv ℝ (rayFunction m) ζ 1 = _ := hd.unique h2
  rw [e]
  refine div_pos ?_ (by positivity)
  have hs2 := Real.sq_sqrt hpos.le
  field_simp
  nlinarith [sq_pos_of_ne_zero h]

end Canon.SlitPush

end

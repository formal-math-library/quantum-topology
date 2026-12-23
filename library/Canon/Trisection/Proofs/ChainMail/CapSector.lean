/-
The angles at which a perturbed circle runs in a quadrant of two forms.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The sector of two forms

Two linear forms on the plane with positive determinant are both positive on a sector.  For a
small perturbation of the unit circle an interval of angles runs from a zero of the second form
to a zero of the first, both forms being nonnegative between.

## Main results

* `HandleCalculus.ChainMail.exists_sector`.
-/

open Set Filter Topology

noncomputable section

namespace HandleCalculus.ChainMail

/-- A form on the plane at an angle. -/
theorem apply_circle_exp_add (f : ℂ →L[ℝ] ℝ) (t u : ℝ) :
    f (Circle.exp (t + u) : ℂ) =
      Real.cos u * f (Circle.exp t : ℂ) + Real.sin u * f (Complex.I * Circle.exp t) := by
  have h : (Circle.exp (t + u) : ℂ) =
      Real.cos u • (Circle.exp t : ℂ) + Real.sin u • (Complex.I * Circle.exp t) := by
    rw [Circle.exp_add, Circle.coe_mul, Circle.coe_exp u, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    simp only [Complex.real_smul]
    ring
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- **The sector.** -/
theorem exists_sector (fa fb : ℂ →L[ℝ] ℝ)
    (hdet : 0 < fa 1 * fb Complex.I - fa Complex.I * fb 1) :
    ∃ t : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ z : ℂ, ‖z‖ ≤ ε →
      0 ≤ fa ((Circle.exp t : ℂ) - z) ∧ 0 ≤ fb ((Circle.exp t : ℂ) - z)) ∧
      ∀ y : ℝ → ℂ, Continuous y → (∀ u, ‖y u‖ ≤ ε) → ∃ t₀ t₁, t₀ < t ∧ t < t₁ ∧
        t₁ < t₀ + 2 * Real.pi ∧
        (∀ u ∈ Icc t₀ t₁, 0 ≤ fa ((Circle.exp u : ℂ) - y u) ∧
          0 ≤ fb ((Circle.exp u : ℂ) - y u)) ∧
        fb ((Circle.exp t₀ : ℂ) - y t₀) = 0 ∧ fa ((Circle.exp t₁ : ℂ) - y t₁) = 0 := by
  have hπ := Real.pi_pos
  -- the side where the second form vanishes and the first is positive
  set v : ℂ := ⟨fb Complex.I, -fb 1⟩
  have hf : ∀ (f : ℂ →L[ℝ] ℝ) (z : ℂ), f z = z.re * f 1 + z.im * f Complex.I := fun f z => by
    conv_lhs => rw [show z = z.re • (1 : ℂ) + z.im • Complex.I by simp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hva : 0 < fa v := by
    rw [hf fa v]
    simp only [v]
    linarith
  have hv : v ≠ 0 := fun h => hva.ne' (by rw [h, map_zero])
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  set ta := v.arg
  have hve : (Circle.exp ta : ℂ) = ‖v‖⁻¹ • v := by
    rw [Circle.coe_exp, Complex.real_smul, Complex.ofReal_inv,
      eq_inv_mul_iff_mul_eq₀ (by simpa using hv)]
    exact Complex.norm_mul_exp_arg_mul_I v
  set pa := fa (Circle.exp ta : ℂ)
  have hpa : 0 < pa := by
    simp only [pa, hve, map_smul, smul_eq_mul]
    positivity
  have hb0 : fb (Circle.exp ta : ℂ) = 0 := by
    rw [hve, map_smul, hf fb v]
    simp only [v, smul_eq_mul]
    ring
  set P := fb (Complex.I * Circle.exp ta)
  have hP : 0 < P := by
    have hsq : 0 < fb 1 ^ 2 + fb Complex.I ^ 2 := by
      by_contra h
      have h1 : fb 1 = 0 := by nlinarith [sq_nonneg (fb 1), sq_nonneg (fb Complex.I)]
      have h2 : fb Complex.I = 0 := by nlinarith [sq_nonneg (fb 1), sq_nonneg (fb Complex.I)]
      rw [h1, h2] at hdet
      simp at hdet
    simp only [P, hve, mul_smul_comm, map_smul, smul_eq_mul]
    refine mul_pos (inv_pos.2 hn) ?_
    rw [hf fb (Complex.I * v)]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, v]
    linarith
  -- the angle at which the first form vanishes
  have hc : Continuous fun u => fa (Circle.exp (ta + u) : ℂ) := by fun_prop
  obtain ⟨D, hD, hDz⟩ : (0 : ℝ) ∈ (fun u => fa (Circle.exp (ta + u) : ℂ)) '' Ioo 0 Real.pi := by
    refine intermediate_value_Ioo' hπ.le hc.continuousOn ⟨?_, ?_⟩
    · rw [apply_circle_exp_add, Real.cos_pi, Real.sin_pi]
      show -1 * pa + 0 * _ < 0
      linarith
    · rw [add_zero]
      exact hpa
  replace hDz : fa (Circle.exp (ta + D) : ℂ) = 0 := hDz
  have hsD : 0 < Real.sin D := Real.sin_pos_of_pos_of_lt_pi hD.1 hD.2
  set Q := pa / Real.sin D
  have hQ : 0 < Q := div_pos hpa hsD
  have ha : ∀ u, fa (Circle.exp (ta + u) : ℂ) = Q * Real.sin (D - u) := fun u => by
    rw [apply_circle_exp_add] at hDz ⊢
    simp only [Q, Real.sin_sub]
    field_simp
    linear_combination Real.sin u * hDz
  have hb : ∀ u, fb (Circle.exp (ta + u) : ℂ) = P * Real.sin u := fun u => by
    rw [apply_circle_exp_add, hb0, mul_zero, zero_add, mul_comm]
  -- the margins
  set δ := min D (Real.pi - D) / 4
  have hδ : 0 < δ := div_pos (lt_min hD.1 (by linarith [hD.2])) (by norm_num)
  have hδD : 4 * δ ≤ D := by simp only [δ]; linarith [min_le_left D (Real.pi - D)]
  have hδπ : 4 * δ ≤ Real.pi - D := by simp only [δ]; linarith [min_le_right D (Real.pi - D)]
  have hsin : ∀ w, δ ≤ w → w ≤ D + δ → Real.sin δ ≤ Real.sin w := fun w h1 h2 => by
    rcases le_total w (Real.pi / 2) with h | h
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h h1
    · rw [← Real.sin_pi_sub w]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith)
  set μ := min P Q * Real.sin δ
  have hμ : 0 < μ := mul_pos (lt_min hP hQ) hs
  have hμP : μ ≤ P * Real.sin δ := mul_le_mul_of_nonneg_right (min_le_left _ _) hs.le
  have hμQ : μ ≤ Q * Real.sin δ := mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le
  refine ⟨ta + D / 2, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < μ / (‖fa‖ + ‖fb‖ + 1) by positivity)]
    with ε ⟨hε, hεμ⟩
  have herr : ∀ z : ℂ, ‖z‖ ≤ ε → |fa z| < μ ∧ |fb z| < μ := fun z hz => by
    rw [lt_div_iff₀ (by positivity)] at hεμ
    have h1 := (fa.le_opNorm z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg fa))
    have h2 := (fb.le_opNorm z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg fb))
    rw [Real.norm_eq_abs] at h1 h2
    have := norm_nonneg fa
    have := norm_nonneg fb
    constructor <;> nlinarith
  -- the margins of the perturbed forms
  have posa : ∀ u z, ‖z‖ ≤ ε → -δ ≤ u → u ≤ D - δ →
      0 < fa ((Circle.exp (ta + u) : ℂ) - z) := fun u z hz h1 h2 => by
    rw [map_sub, ha]
    have := mul_le_mul_of_nonneg_left (hsin (D - u) (by linarith) (by linarith)) hQ.le
    linarith [(abs_lt.1 (herr z hz).1).2]
  have posb : ∀ u z, ‖z‖ ≤ ε → δ ≤ u → u ≤ D + δ →
      0 < fb ((Circle.exp (ta + u) : ℂ) - z) := fun u z hz h1 h2 => by
    rw [map_sub, hb]
    have := mul_le_mul_of_nonneg_left (hsin u h1 h2) hP.le
    linarith [(abs_lt.1 (herr z hz).2).2]
  refine ⟨fun z hz => ⟨(posa _ z hz (by linarith) (by linarith)).le,
    (posb _ z hz (by linarith) (by linarith)).le⟩, fun y hy hyε => ?_⟩
  set ka := fun u => fa ((Circle.exp (ta + u) : ℂ) - y (ta + u))
  set kb := fun u => fb ((Circle.exp (ta + u) : ℂ) - y (ta + u))
  have hka : Continuous ka := by fun_prop
  have hkb : Continuous kb := by fun_prop
  -- the last zero of the second form
  obtain ⟨u₀, ⟨hu₀, hu₀b⟩, hu₀max⟩ := (isCompact_Icc.inter_right
    (isClosed_le hkb continuous_const : IsClosed {u | kb u ≤ 0})).exists_isGreatest
      ⟨-δ, (⟨le_rfl, by linarith⟩ : -δ ∈ Icc (-δ) δ), show kb (-δ) ≤ 0 by
        simp only [kb, map_sub, hb, Real.sin_neg]
        linarith [(abs_lt.1 (herr _ (hyε (ta + -δ))).2).1]⟩
  have hu₀δ : u₀ < δ := hu₀.2.lt_of_ne fun h =>
    (posb u₀ _ (hyε _) h.ge (by linarith)).not_ge hu₀b
  have hbpos : ∀ u ∈ Ioc u₀ (D + δ), 0 < kb u := fun u hu => by
    rcases le_total δ u with h | h
    · exact posb u _ (hyε _) h hu.2
    · by_contra hle
      exact (hu₀max ⟨⟨hu₀.1.trans hu.1.le, h⟩, (not_lt.1 hle : kb u ≤ 0)⟩).not_gt hu.1
  have hb₀ : kb u₀ = 0 := le_antisymm hu₀b (ge_of_tendsto
    (hkb.continuousWithinAt (s := Ioi u₀))
    (mem_of_superset (Ioo_mem_nhdsGT hu₀δ) fun u hu =>
      (hbpos u ⟨hu.1, hu.2.le.trans (by linarith)⟩).le))
  -- the first zero of the first form
  obtain ⟨u₁, ⟨hu₁, hu₁a⟩, hu₁min⟩ := (isCompact_Icc.inter_right
    (isClosed_le hka continuous_const : IsClosed {u | ka u ≤ 0})).exists_isLeast
      ⟨D + δ, (⟨by linarith, le_rfl⟩ : D + δ ∈ Icc (D - δ) (D + δ)), show ka (D + δ) ≤ 0 by
        simp only [ka, map_sub, ha, show D - (D + δ) = -δ by ring, Real.sin_neg]
        linarith [(abs_lt.1 (herr _ (hyε (ta + (D + δ)))).1).1]⟩
  have hu₁δ : D - δ < u₁ := hu₁.1.lt_of_ne fun h =>
    (posa u₁ _ (hyε _) (by linarith) h.ge).not_ge hu₁a
  have hapos : ∀ u ∈ Ico (-δ) u₁, 0 < ka u := fun u hu => by
    rcases le_total u (D - δ) with h | h
    · exact posa u _ (hyε _) hu.1 h
    · by_contra hle
      exact (hu₁min ⟨⟨h, hu.2.le.trans hu₁.2⟩, (not_lt.1 hle : ka u ≤ 0)⟩).not_gt hu.2
  have ha₁ : ka u₁ = 0 := le_antisymm hu₁a (ge_of_tendsto
    (hka.continuousWithinAt (s := Iio u₁))
    (mem_of_superset (Ioo_mem_nhdsLT hu₁δ) fun u hu =>
      (hapos u ⟨by linarith [hu.1], hu.2⟩).le))
  refine ⟨ta + u₀, ta + u₁, by linarith, by linarith, by linarith [hu₀.1, hu₁.2],
    fun u hu => ?_, hb₀, ha₁⟩
  obtain ⟨w, rfl⟩ : ∃ w, ta + w = u := ⟨u - ta, by ring⟩
  have hw0 : u₀ ≤ w := by linarith [hu.1]
  have hw1 : w ≤ u₁ := by linarith [hu.2]
  constructor
  · rcases hw1.eq_or_lt with h | h
    · exact (h ▸ ha₁.ge : 0 ≤ ka w)
    · exact (hapos w ⟨hu₀.1.trans hw0, h⟩).le
  · rcases hw0.eq_or_lt with h | h
    · exact (h ▸ hb₀.ge : 0 ≤ kb w)
    · exact (hbpos w ⟨h, hw1.trans hu₁.2⟩).le

end HandleCalculus.ChainMail

end

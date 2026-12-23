import Canon.Other.Proofs.Lemmas.Braid.Braiding.Periodize
import Canon.Other.Proofs.Lemmas.Skein.CurveIsotopy
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Parameter changes of the circle with a prescribed germ

An increasing germ fixing `0` is the germ of a change of parameter of the circle of degree one.
-/

noncomputable section

open Set Filter MeasureTheory Function
open scoped ContDiff Topology

namespace Canon.Skein

/-- A smooth function vanishing at `0` with positive slope there agrees near `0` with a parameter
change of degree one with positive slope. -/
theorem exists_isParameterChange_eventuallyEq {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0)
    (h1 : 0 < deriv f 0) :
    ∃ u : ℝ → ℝ, SimpleClosedCurve.IsParameterChange u ∧ (∀ t, u (t + 1) = u t + 1) ∧
      (∀ t, 0 < deriv u t) ∧ u =ᶠ[𝓝 0] f := by
  set g := deriv f with hgdef
  have hg : ContDiff ℝ ∞ g := (contDiff_infty_iff_deriv.1 hf).2
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  obtain ⟨r, hr, hgpos⟩ : ∃ r > 0, ∀ t, |t| ≤ r → 0 < g t := by
    obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (hg.continuous.continuousAt.eventually (Ioi_mem_nhds h1))
    exact ⟨r, hr, fun t ht => hball (by simpa using ht)⟩
  -- the bump, in a short enough interval
  set δ := min (min r (1 / 8)) (1 / (4 * (|K| + 1))) with hδdef
  have hδ : 0 < δ := by positivity
  have hδr : δ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hδ8 : δ ≤ 1 / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hδK : δ * (4 * (|K| + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  let B : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, by linarith, by linarith⟩
  have hBout : ∀ t, δ ≤ |t| → B t = 0 := fun t ht => B.zero_of_le_dist (by simpa using ht)
  have hBs : ContDiff ℝ ∞ (⇑B) := B.contDiff
  set IB := ∫ t in (-δ)..δ, B t with hIB
  set IG := ∫ t in (-δ)..δ, g t * B t with hIG
  have hIB' : |IB| ≤ 2 * δ := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -δ) (b := δ) (C := 1)
      (f := B) fun t _ => by simpa [abs_of_nonneg B.nonneg] using B.le_one
    rw [Real.norm_eq_abs, one_mul, abs_of_pos (by linarith : (0 : ℝ) < δ - -δ)] at h
    linarith
  have hIG' : |IG| ≤ 2 * δ * (|K| + 1) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -δ) (b := δ) (C := |K| + 1)
      (f := fun t => g t * B t) fun t ht => by
      rw [uIoc_of_le (by linarith)] at ht
      rw [norm_mul, Real.norm_of_nonneg B.nonneg]
      calc ‖g t‖ * B t ≤ ‖g t‖ * 1 := mul_le_mul_of_nonneg_left B.le_one (norm_nonneg _)
        _ ≤ |K| + 1 := by
          linarith [hK t ⟨by linarith [ht.1], by linarith [ht.2]⟩, le_abs_self K]
    rw [Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < δ - -δ)] at h
    linarith
  set c := (1 - IG) / (1 - IB) with hc
  have hc0 : 0 < c := div_pos
    (by nlinarith [le_abs_self IG, hδK, hIG']) (by linarith [le_abs_self IB, hIB'])
  let φ : ℝ → ℝ := fun t => (g t - c) * B t
  have hφ : ContDiff ℝ ∞ φ := (hg.sub contDiff_const).mul hBs
  have hφ0 : ∀ t, δ ≤ |t| → φ t = 0 := fun t ht => by simp [φ, hBout t ht]
  let ρ : ℝ → ℝ := fun t => c + Braiding.periodize (-(1 / 2)) φ t
  have hρ : ContDiff ℝ ∞ ρ := contDiff_const.add (Braiding.contDiff_periodize (d := 1 / 4)
    (by norm_num) (fun x hx => hφ0 x (le_trans (by linarith) (neg_le_abs x)))
    (fun x hx => hφ0 x (le_trans (by linarith) (le_abs_self x))) hφ)
  have hρper : Periodic ρ 1 := fun t =>
    congrArg (c + ·) (Braiding.periodic_periodize (-(1 / 2)) φ t)
  have hρeq : ∀ t ∈ Ico (-(1 / 2) : ℝ) (1 / 2), ρ t = g t * B t + c * (1 - B t) := fun t ht => by
    simp only [ρ, φ, Braiding.periodize_eq (m := 0)
      (by norm_num at ht ⊢; exact ht : t - ((0 : ℤ) : ℝ) ∈ Ico (-(1 / 2)) (-(1 / 2) + 1)),
      Int.cast_zero, sub_zero]
    ring
  have hρpos : ∀ t, 0 < ρ t := by
    intro t
    obtain ⟨v, hv, e⟩ := hρper.exists_mem_Ico one_pos t (-(1 / 2))
    norm_num at hv
    rw [e, hρeq v (by norm_num; exact hv)]
    rcases lt_or_ge |v| δ with h | h
    · have h1 := hgpos v (h.le.trans hδr)
      rcases (B.nonneg : 0 ≤ B v).eq_or_lt with h2 | h2
      · rw [← h2]; linarith
      · nlinarith [mul_pos h1 h2, mul_nonneg hc0.le (sub_nonneg.2 (B.le_one : B v ≤ 1))]
    · rw [hBout v h]; linarith
  let u : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, ρ x
  have hu : ∀ t, HasDerivAt u (ρ t) t := fun t =>
    (hρ.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hu' : deriv u = ρ := funext fun t => (hu t).deriv
  have hint : ∀ {h : ℝ → ℝ}, Continuous h → ∀ a b, IntervalIntegrable h volume a b :=
    fun hh a b => hh.intervalIntegrable a b
  have hfull : ∫ x in (0 : ℝ)..0 + 1, ρ x = 1 := by
    rw [hρper.intervalIntegral_add_eq 0 (-(1 / 2))]
    have hout : ∀ a b : ℝ, a ≤ b → (∀ x ∈ Icc a b, x ∈ Icc (-(1 / 2)) (1 / 2) ∧ δ ≤ |x|) →
        ∫ x in a..b, ρ x = c * (b - a) := by
      intro a b hab h
      rw [intervalIntegral.integral_congr (g := fun _ => c) fun x hx => ?_]
      · simp [mul_comm]
      · rw [uIcc_of_le hab] at hx
        obtain ⟨hx1, hx2⟩ := h x hx
        rcases hx1.2.eq_or_lt with rfl | hlt
        · rw [← hρper.sub_eq, hρeq _ (by norm_num), hBout _ (by norm_num; linarith)]
          ring
        · rw [hρeq x ⟨hx1.1, hlt⟩, hBout x hx2]
          ring
    have hin : ∫ x in (-δ)..δ, ρ x = IG + c * (2 * δ - IB) := by
      rw [intervalIntegral.integral_congr (g := fun x => g x * B x + (c - c * B x)) fun x hx => ?_,
        intervalIntegral.integral_add (f := fun x => g x * B x) (g := fun x => c - c * B x)
          (hint (hg.continuous.mul hBs.continuous) _ _)
          (hint (continuous_const.sub (hBs.continuous.const_mul c)) _ _),
        intervalIntegral.integral_sub (hint continuous_const _ _)
          (hint (hBs.continuous.const_mul c) _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
      · ring
      · rw [uIcc_of_le (by linarith)] at hx
        rw [hρeq x ⟨by linarith [hx.1], by linarith [hx.2]⟩]
        ring
    rw [show -(1 / 2) + 1 = (1 / 2 : ℝ) by norm_num,
      ← intervalIntegral.integral_add_adjacent_intervals (hint hρ.continuous _ δ)
        (hint hρ.continuous δ _),
      ← intervalIntegral.integral_add_adjacent_intervals (hint hρ.continuous _ (-δ))
        (hint hρ.continuous (-δ) δ),
      hout _ _ (by linarith) fun x hx => ⟨⟨hx.1, by linarith [hx.2]⟩,
        le_trans (by linarith [hx.2]) (neg_le_abs x)⟩,
      hout _ _ (by linarith) fun x hx => ⟨⟨by linarith [hx.1], hx.2⟩,
        le_trans hx.1 (le_abs_self x)⟩, hin]
    have hIB1 : c * (1 - IB) = 1 - IG := by
      rw [hc]; exact div_mul_cancel₀ _ (by linarith [le_abs_self IB])
    linarith
  have hshift : ∀ t, u (t + 1) = u t + 1 := fun t => by
    simp only [u]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint hρ.continuous 0 t)
      (hint hρ.continuous t (t + 1)), hρper.intervalIntegral_add_eq t 0, hfull]
  have husm : ContDiff ℝ ∞ u :=
    contDiff_infty_iff_deriv.2 ⟨fun t => (hu t).differentiableAt, hu' ▸ hρ⟩
  refine ⟨u, ⟨husm, fun t => by rw [hu']; exact (hρpos t).ne', 1, .inl rfl,
    fun t => by simpa using hshift t⟩, hshift, fun t => by rw [hu']; exact hρpos t, ?_⟩
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 (half_pos hδ)) (half_pos hδ)] with t ht
  simp only [u]
  have heq : ∀ x ∈ uIcc 0 t, ρ x = g x := fun x hx => by
    have hx' : |x| ≤ δ / 2 := by
      rw [mem_uIcc] at hx
      exact abs_le.2 (by rcases hx with h | h <;> constructor <;> linarith [ht.1, ht.2])
    have hB1 : B x = 1 := B.one_of_mem_closedBall (by simpa using hx')
    rw [hρeq x ⟨by linarith [neg_le_abs x], by linarith [le_abs_self x]⟩, hB1]
    ring
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_deriv_eq_sub
    (fun x _ => hf.differentiable (by simp) x) (hint hg.continuous _ _), h0, sub_zero]

end Canon.Skein

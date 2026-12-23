import Canon.Other.Proofs.Lemmas.Skein.Slide.AngleDescent
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Profiles for squashing the punctured torus into a thin cross

`squeeze ρ` is an increasing map of the circle of angles, linear of slope `ρ` on `[-3/2, 3/2]` and
the identity beyond `2`. `push` is an increasing function on the distances from the puncture, the
identity from `13/5` on, with all values above `12/5`.
-/

noncomputable section

open scoped ContDiff Topology
open Real Set Filter

namespace Canon.Skein.Torus

/-- The weight of the linear part in `squeeze`. -/
def squeezeWeight (s : ℝ) : ℝ := smoothTransition ((4 - s ^ 2) / (7 / 4))

lemma contDiff_squeezeWeight : ContDiff ℝ ∞ squeezeWeight :=
  smoothTransition.contDiff.comp (by fun_prop)

lemma squeezeWeight_eq_one {s : ℝ} (h : |s| ≤ 3 / 2) : squeezeWeight s = 1 := by
  refine smoothTransition.one_of_one_le ((le_div_iff₀ (by norm_num)).2 ?_)
  nlinarith [sq_abs s, abs_nonneg s]

lemma squeezeWeight_eq_zero {s : ℝ} (h : 2 ≤ |s|) : squeezeWeight s = 0 := by
  refine smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num))
  nlinarith [sq_abs s]

/-- The displacement of `squeeze` at slope zero, on wrapped angles. -/
def squeezeHump (s : ℝ) : ℝ := s * squeezeWeight s

lemma deriv_squeezeHump_le (s : ℝ) : deriv squeezeHump s ≤ 1 := by
  have hw : HasDerivAt squeezeWeight
      (deriv smoothTransition ((4 - s ^ 2) / (7 / 4)) * (-(2 * s) / (7 / 4))) s :=
    ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp s
      (by simpa using (((hasDerivAt_id s).pow 2).const_sub 4).div_const (7 / 4))
  have hh : HasDerivAt squeezeHump (1 * squeezeWeight s +
      s * (deriv smoothTransition ((4 - s ^ 2) / (7 / 4)) * (-(2 * s) / (7 / 4)))) s :=
    (hasDerivAt_id s).mul hw
  rw [hh.deriv]
  have h0 : 0 ≤ deriv smoothTransition ((4 - s ^ 2) / (7 / 4)) * s ^ 2 :=
    mul_nonneg smoothTransition.monotone.deriv_nonneg (sq_nonneg s)
  have h1 : squeezeWeight s ≤ 1 := smoothTransition.le_one _
  have : s * (deriv smoothTransition ((4 - s ^ 2) / (7 / 4)) * (-(2 * s) / (7 / 4))) =
      -(8 / 7) * (deriv smoothTransition ((4 - s ^ 2) / (7 / 4)) * s ^ 2) := by ring
  linarith

/-- The squeeze of the circle of angles with slope `ρ` near zero. -/
def squeeze (ρ θ : ℝ) : ℝ := θ - (1 - ρ) * squeezeHump (wrap θ)

variable {ρ : ℝ}

lemma squeeze_add_int (ρ θ : ℝ) (n : ℤ) :
    squeeze ρ (θ + n * (2 * π)) = squeeze ρ θ + n * (2 * π) := by
  simp only [squeeze, wrap_add_int]
  ring

lemma squeeze_of_abs_le {θ : ℝ} (h : |θ| ≤ 3 / 2) : squeeze ρ θ = ρ * θ := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  rw [squeeze, wrap_eq_self ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩, squeezeHump,
    squeezeWeight_eq_one h]
  ring

lemma squeeze_of_two_le {θ : ℝ} (h : 2 ≤ |wrap θ|) : squeeze ρ θ = θ := by
  simp [squeeze, squeezeHump, squeezeWeight_eq_zero h]

lemma squeeze_zero : squeeze ρ 0 = 0 := by
  rw [squeeze_of_abs_le (by norm_num), mul_zero]

lemma contDiffAt_squeeze (ρ θ : ℝ) : ContDiffAt ℝ ∞ (squeeze ρ) θ := by
  by_cases h : wrap θ = π
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_abs_wrap h (show (2 : ℝ) < π by linarith [pi_gt_three])] with x hx
    exact squeeze_of_two_le hx.le
  · refine (ContDiff.contDiffAt
      (f := fun x => x - (1 - ρ) * squeezeHump (x - (θ - wrap θ))) ?_).congr_of_eventuallyEq ?_
    · exact contDiff_id.sub (contDiff_const.mul
        ((contDiff_id.mul contDiff_squeezeWeight).comp (contDiff_id.sub contDiff_const)))
    · filter_upwards [wrap_eventuallyEq h] with x hx
      simp [squeeze, hx]

lemma contDiff_squeeze (ρ : ℝ) : ContDiff ℝ ∞ (squeeze ρ) :=
  contDiff_iff_contDiffAt.2 (contDiffAt_squeeze ρ)

lemma deriv_squeeze_pos (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (θ : ℝ) : 0 < deriv (squeeze ρ) θ := by
  by_cases h : wrap θ = π
  · have he : squeeze ρ =ᶠ[𝓝 θ] id := by
      filter_upwards [eventually_lt_abs_wrap h (show (2 : ℝ) < π by linarith [pi_gt_three])]
        with x hx
      exact squeeze_of_two_le hx.le
    simp [he.deriv_eq]
  · have he : squeeze ρ =ᶠ[𝓝 θ] fun x => x - (1 - ρ) * squeezeHump (x - (θ - wrap θ)) := by
      filter_upwards [wrap_eventuallyEq h] with x hx
      simp [squeeze, hx]
    have hh : HasDerivAt squeezeHump (deriv squeezeHump (wrap θ)) (θ - (θ - wrap θ)) := by
      rw [sub_sub_cancel]
      exact ((contDiff_id.mul contDiff_squeezeWeight).differentiable (by simp) _).hasDerivAt
    have hd : HasDerivAt (fun x => x - (1 - ρ) * squeezeHump (x - (θ - wrap θ)))
        (1 - (1 - ρ) * deriv squeezeHump (wrap θ)) θ :=
      (hasDerivAt_id θ).sub ((hh.comp_sub_const θ (θ - wrap θ)).const_mul (1 - ρ))
    rw [he.deriv_eq, hd.deriv]
    nlinarith [mul_nonneg (sub_nonneg.2 hρ') (sub_nonneg.2 (deriv_squeezeHump_le (wrap θ)))]

lemma strictMono_squeeze (hρ : 0 < ρ) (hρ' : ρ ≤ 1) : StrictMono (squeeze ρ) :=
  strictMono_of_deriv_pos (deriv_squeeze_pos hρ hρ')

lemma squeeze_eq_add_int_iff (hρ : 0 < ρ) (hρ' : ρ ≤ 1) {x y : ℝ} {n : ℤ} :
    squeeze ρ x = squeeze ρ y + n * (2 * π) ↔ x = y + n * (2 * π) := by
  rw [← squeeze_add_int]
  exact (strictMono_squeeze hρ hρ').injective.eq_iff

/-- The weight of the identity in `push`. -/
def pushWeight (s : ℝ) : ℝ := smoothTransition ((s - 5 / 2) * 10)

/-- The radial profile: above `12/5` everywhere, the identity from `13/5` on. -/
def push (s : ℝ) : ℝ := pushWeight s * s + (1 - pushWeight s) * (12 / 5 + s / 50)

lemma contDiff_push : ContDiff ℝ ∞ push := by
  have h : ContDiff ℝ ∞ pushWeight := smoothTransition.contDiff.comp (by fun_prop)
  exact (h.mul contDiff_id).add ((contDiff_const.sub h).mul (by fun_prop))

lemma push_of_le {s : ℝ} (h : 13 / 5 ≤ s) : push s = s := by
  have : pushWeight s = 1 := smoothTransition.one_of_one_le (by linarith)
  simp [push, this]

lemma lt_push {s : ℝ} (h : 0 < s) : 12 / 5 < push s := by
  have h0 : 0 ≤ pushWeight s := smoothTransition.nonneg _
  have h1 : pushWeight s ≤ 1 := smoothTransition.le_one _
  by_cases hs : s ≤ 5 / 2
  · have : pushWeight s = 0 := smoothTransition.zero_of_nonpos (by linarith)
    simp only [push, this]; linarith
  · rw [push]
    nlinarith [mul_nonneg h0 (show (0 : ℝ) ≤ s - 5 / 2 by linarith)]

lemma push_lt {s : ℝ} (h : s < 13 / 5) : push s < 13 / 5 := by
  have h0 : 0 ≤ pushWeight s := smoothTransition.nonneg _
  have h1 : pushWeight s ≤ 1 := smoothTransition.le_one _
  rw [push]
  nlinarith [mul_nonneg h0 (show (0 : ℝ) ≤ 13 / 5 - s by linarith),
    mul_nonneg (sub_nonneg.2 h1) (show (0 : ℝ) ≤ 13 / 5 - (12 / 5 + s / 50) by linarith)]

lemma deriv_push_pos (s : ℝ) : 0 < deriv push s := by
  set T := deriv smoothTransition ((s - 5 / 2) * 10) with hT
  have hw : HasDerivAt pushWeight (T * 10) s :=
    ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp s
      (by simpa using ((hasDerivAt_id s).sub_const (5 / 2)).mul_const 10)
  have hd : HasDerivAt push (T * 10 * (s - (12 / 5 + s / 50)) +
      (pushWeight s + (1 - pushWeight s) * (1 / 50))) s :=
    ((hw.mul (hasDerivAt_id s)).add ((hw.const_sub 1).mul
      (((hasDerivAt_id s).div_const 50).const_add (12 / 5)))).congr_deriv (by
      simp only [id]; ring)
  rw [hd.deriv]
  have h0 : 0 ≤ pushWeight s := smoothTransition.nonneg _
  have h1 : pushWeight s ≤ 1 := smoothTransition.le_one _
  by_cases hs : s < 5 / 2
  · have he : smoothTransition =ᶠ[𝓝 ((s - 5 / 2) * 10)] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds (show (s - 5 / 2) * 10 < 0 by linarith)] with x hx
      exact smoothTransition.zero_of_nonpos (le_of_lt hx)
    have : T = 0 := by rw [hT, he.deriv_eq]; simp
    rw [this]; nlinarith
  · have : 0 ≤ T * 10 * (s - (12 / 5 + s / 50)) :=
      mul_nonneg (mul_nonneg smoothTransition.monotone.deriv_nonneg (by norm_num)) (by linarith)
    nlinarith

lemma strictMono_push : StrictMono push := strictMono_of_deriv_pos deriv_push_pos

end Canon.Skein.Torus

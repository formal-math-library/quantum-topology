import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Star.Module
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Bounds from the moments of a positive trace

For a positive trace on a ⋆-algebra the norm of left multiplication by `a` is controlled by the
moments of `a⋆ a`: if the trace of `((a⋆ a) ^ 2 ^ j)⋆ (a⋆ a) ^ 2 ^ j` grows at most like
`r ^ 2 ^ (j + 1)`, then `φ ((a z)⋆ (a z)) ≤ r φ (z⋆ z)`. So the bound does not depend on the
algebra in which it is computed.

## Main results

* `Canon.PositiveTrace.re_star_mul_le_of_moments`
* `Canon.PositiveTrace.exists_moment_bound`
-/

open scoped ComplexOrder ComplexConjugate
open Filter Topology

universe u

namespace Canon

/-- A positive tracial functional on a ⋆-algebra. -/
structure PositiveTrace (A : Type u) [Ring A] [Algebra ℂ A] [StarRing A] where
  /-- The functional. -/
  toLinearMap : A →ₗ[ℂ] ℂ
  tracial : ∀ a b, toLinearMap (a * b) = toLinearMap (b * a)
  nonneg : ∀ a, 0 ≤ toLinearMap (star a * a)

namespace PositiveTrace

variable {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A] (φ : PositiveTrace A)

/-- A positive functional intertwines the star with conjugation. -/
theorem map_star (a : A) : φ.toLinearMap (star a) = conj (φ.toLinearMap a) := by
  have h0 : (φ.toLinearMap 1).im = 0 := by
    have := φ.nonneg 1
    rw [star_one, one_mul] at this
    exact (Complex.nonneg_iff.1 this).2.symm
  have ha := (Complex.nonneg_iff.1 (φ.nonneg a)).2
  have h1 := (Complex.nonneg_iff.1 (φ.nonneg (1 + a))).2
  have h2 := (Complex.nonneg_iff.1 (φ.nonneg (1 + Complex.I • a))).2
  simp only [star_add, star_one, star_smul, Complex.star_def, Complex.conj_I, add_mul, mul_add,
    one_mul, mul_one, smul_mul_assoc, mul_smul_comm, map_add, map_smul, smul_eq_mul,
    Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im] at h1 h2
  refine Complex.ext ?_ ?_
  · rw [Complex.conj_re]
    nlinarith
  · rw [Complex.conj_im]
    linarith

/-- The Cauchy–Schwarz inequality for the real part. -/
theorem re_sq_le (x y : A) :
    (φ.toLinearMap (star x * y)).re ^ 2 ≤
      (φ.toLinearMap (star x * x)).re * (φ.toLinearMap (star y * y)).re := by
  have hsym : (φ.toLinearMap (star y * x)).re = (φ.toLinearMap (star x * y)).re := by
    rw [← Complex.conj_re (φ.toLinearMap (star x * y)), ← φ.map_star, star_mul, star_star]
  have h : ∀ t : ℝ, 0 ≤ (φ.toLinearMap (star y * y)).re * (t * t) +
      2 * (φ.toLinearMap (star x * y)).re * t + (φ.toLinearMap (star x * x)).re := fun t => by
    have h := (Complex.nonneg_iff.1 (φ.nonneg (x + (t : ℂ) • y))).1
    simp only [star_add, star_smul, Complex.star_def, Complex.conj_ofReal, add_mul, mul_add,
      smul_mul_assoc, mul_smul_comm, map_add, map_smul, smul_eq_mul, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hsym] at h
    nlinarith
  have := discrim_le_zero h
  rw [discrim] at this
  nlinarith

omit [StarModule ℂ A] in
theorem re_nonneg (a : A) : 0 ≤ (φ.toLinearMap (star a * a)).re :=
  (Complex.nonneg_iff.1 (φ.nonneg a)).1

/-- The norm of left multiplication from the moments of `a⋆ a`. -/
theorem re_star_mul_le_of_moments {a : A} {r c : ℝ} (hr : 0 ≤ r)
    (h : ∀ j : ℕ, (φ.toLinearMap
      (star ((star a * a) ^ 2 ^ j) * (star a * a) ^ 2 ^ j)).re ≤ c * r ^ 2 ^ (j + 1)) (z : A) :
    (φ.toLinearMap (star (a * z) * (a * z))).re ≤ r * (φ.toLinearMap (star z * z)).re := by
  set H := star a * a with hH
  have hHs : ∀ n : ℕ, star (H ^ n) = H ^ n := fun n => by
    rw [star_pow, hH, star_mul, star_star]
  set q : ℕ → ℝ := fun j => (φ.toLinearMap (star z * H ^ 2 ^ j * z)).re with hq
  set q₀ := (φ.toLinearMap (star z * z)).re with hq₀
  have hstep : ∀ j, q j ^ 2 ≤ q₀ * q (j + 1) := fun j => by
    have h := φ.re_sq_le z (H ^ 2 ^ j * z)
    rw [star_mul, hHs, mul_assoc (star z) (H ^ 2 ^ j), ← mul_assoc (H ^ 2 ^ j) (H ^ 2 ^ j) z,
      ← pow_add] at h
    simpa only [hq, hq₀, pow_succ, mul_two, mul_assoc] using h
  have hq0 : q 0 = (φ.toLinearMap (star (a * z) * (a * z))).re := by
    simp only [hq, pow_zero, pow_one, hH, star_mul, mul_assoc]
  have hq0nn : 0 ≤ q 0 := hq0 ▸ φ.re_nonneg _
  rw [← hq0]
  rcases (φ.re_nonneg z).eq_or_lt with h0 | h0
  · have := hstep 0
    rw [hq₀, ← h0, zero_mul] at this
    have : q 0 = 0 := by nlinarith
    rw [this, hq₀, ← h0, mul_zero]
  by_contra hlt
  rw [not_le] at hlt
  set w := (φ.toLinearMap (star (z * star z) * (z * star z))).re
  have hbound : ∀ j, q j ^ 2 ≤ c * r ^ 2 ^ (j + 1) * w := fun j => by
    have h1 := φ.re_sq_le (H ^ 2 ^ j) (z * star z)
    rw [hHs, ← mul_assoc (H ^ 2 ^ j) z, φ.tracial (H ^ 2 ^ j * z)] at h1
    have hc := h j
    rw [hHs] at hc
    calc q j ^ 2 ≤ _ * w := by simpa only [hq, mul_assoc] using h1
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (φ.re_nonneg _)
  have hgrow : ∀ j, q 0 ^ 2 ^ j * q₀ ≤ q j * q₀ ^ 2 ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h2 : (q 0 ^ 2 ^ j * q₀) ^ 2 ≤ (q j * q₀ ^ 2 ^ j) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg hq0nn _) h0.le) ih 2
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_succ] at h2
      have h3 : (q 0 ^ 2 ^ (j + 1)) * q₀ ^ 2 ≤ q₀ * q (j + 1) * q₀ ^ 2 ^ (j + 1) :=
        h2.trans (mul_le_mul_of_nonneg_right (hstep j) (pow_nonneg h0.le _))
      nlinarith
  have hconst : ∀ j, (q 0 ^ 2) ^ 2 ^ j * q₀ ^ 2 ≤ c * w * ((r * q₀) ^ 2) ^ 2 ^ j := fun j => by
    calc (q 0 ^ 2) ^ 2 ^ j * q₀ ^ 2 = (q 0 ^ 2 ^ j * q₀) ^ 2 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2]
      _ ≤ (q j * q₀ ^ 2 ^ j) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (pow_nonneg hq0nn _) h0.le) (hgrow j) 2
      _ ≤ (c * r ^ 2 ^ (j + 1) * w) * (q₀ ^ 2 ^ j) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (hbound j) (sq_nonneg _)
      _ = _ := by
          rw [mul_pow r q₀, mul_pow, ← pow_mul r, ← pow_mul q₀ 2, ← pow_mul q₀, mul_comm 2,
            ← pow_succ]
          ring
  have hrq : 0 ≤ r * q₀ := mul_nonneg hr h0.le
  have hpos : 0 < q 0 := hrq.trans_lt hlt
  have hlim : Tendsto (fun j : ℕ => c * w * (((r * q₀) / q 0) ^ 2) ^ 2 ^ j) atTop (𝓝 0) := by
    have h1 : ((r * q₀) / q 0) ^ 2 < 1 := by
      rw [div_pow, div_lt_one (by positivity)]
      exact pow_lt_pow_left₀ hlt hrq two_ne_zero
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) h1).comp
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℕ) < 2))).const_mul (c * w)
  have hge : q₀ ^ 2 ≤ 0 := ge_of_tendsto' hlim fun j => by
    rw [div_pow, div_pow, mul_div_assoc', le_div_iff₀ (by positivity), mul_comm (q₀ ^ 2)]
    exact hconst j
  exact (pow_pos h0 2).not_ge hge

/-- In finite dimensions the moments of every element have such a bound. -/
theorem exists_moment_bound [FiniteDimensional ℂ A] (a : A) :
    ∃ r c : ℝ, 0 ≤ r ∧ ∀ j : ℕ, (φ.toLinearMap
      (star ((star a * a) ^ 2 ^ j) * (star a * a) ^ 2 ^ j)).re ≤ c * r ^ 2 ^ (j + 1) := by
  obtain ⟨d, b⟩ : ∃ d, Nonempty (Module.Basis (Fin d) ℂ A) :=
    ⟨_, ⟨Module.finBasis ℂ A⟩⟩
  obtain ⟨b⟩ := b
  set f := b.equivFun with hf
  let L : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
    LinearMap.toContinuousLinearMap
      (f.toLinearMap ∘ₗ (LinearMap.mulLeft ℂ (star a * a)) ∘ₗ f.symm.toLinearMap)
  have hL : ∀ n : ℕ, f ((star a * a) ^ n) = (L ^ n) (f 1) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' L, mul_apply_eq_comp, ← ih]
      simp [L, pow_succ', mul_assoc]
  set c₀ := ∑ i, ∑ k, ‖φ.toLinearMap (star (b i) * b k)‖ with hc₀
  have hquad : ∀ x : A, (φ.toLinearMap (star x * x)).re ≤ c₀ * ‖f x‖ ^ 2 := fun x => by
    conv_lhs => rw [← b.sum_equivFun x]
    simp only [star_sum, star_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
      mul_smul_comm, map_sum, map_smul, smul_eq_mul, Complex.re_sum]
    rw [hc₀, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, Complex.star_def, Complex.norm_conj,
      mul_comm ‖φ.toLinearMap _‖, ← mul_assoc, sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (norm_le_pi_norm _ _) (norm_le_pi_norm _ _) (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _)
  refine ⟨‖L‖, c₀ * ‖f 1‖ ^ 2, norm_nonneg L, fun j => (hquad _).trans ?_⟩
  rw [hL, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun k _ => norm_nonneg _)
  rw [pow_succ 2 j, pow_mul, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  refine ((L ^ 2 ^ j).le_opNorm _).trans ?_
  rw [mul_comm ‖f 1‖]
  exact mul_le_mul_of_nonneg_right (norm_pow_le' L (by positivity)) (norm_nonneg _)

end PositiveTrace

end Canon

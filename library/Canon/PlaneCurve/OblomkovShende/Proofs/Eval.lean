/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.Germ
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The function of a convergent series

A series in `ℂ{x, y}` gives a function on a ball about the origin of `ℂ × ℂ`, with the sup norm.
On the ball of convergence it is smooth over `ℂ`, its derivative comes from the partial
derivatives of the series, sums and products of series go to those of functions, and it differs
from the homogeneous part of lowest degree by a term of higher order.

## Main declarations

* `SkeinStructure.PlaneCurve.germFun`, `ConvergesOn`, `form`, `slopePoly`.
* `SkeinStructure.PlaneCurve.hasFDerivAt_germFun`, `contDiffOn_germFun`.
* `SkeinStructure.PlaneCurve.germFun_add`, `germFun_mul`, `germFun_X`.
* `SkeinStructure.PlaneCurve.exists_bound_sub_form`.
-/

open MvPowerSeries Finset Metric
open scoped ContDiff

noncomputable section

namespace SkeinStructure.PlaneCurve

open _root_.PlaneCurve

/-- The function on `ℂ × ℂ` of a convergent series. -/
def germFun (g : convergentSeries) (p : ℂ × ℂ) : ℂ := eval g p.1 p.2

/-- The series converges on the open ball of radius `R` about the origin: for every smaller
radius its terms are bounded. -/
def ConvergesOn (g : convergentSeries) (R : ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s → s < R → ∃ C : ℝ, ∀ d : Fin 2 →₀ ℕ, ‖coeff d g.1‖ * s ^ (d 0 + d 1) ≤ C

variable {g h : convergentSeries} {R s : ℝ} {p : ℂ × ℂ} {n : ℕ}

/-- Every germ converges on some ball about the origin. -/
theorem exists_convergesOn (g : convergentSeries) : ∃ R : ℝ, 0 < R ∧ ConvergesOn g R :=
  let ⟨r, hr, C, hC⟩ := g.2
  ⟨r, hr, fun _ hs hsr => ⟨C, IsConvergent.mono hs hsr.le hC⟩⟩

/-- Convergence on a ball passes to the smaller balls. -/
theorem ConvergesOn.mono (hg : ConvergesOn g R) {R' : ℝ} (h : R' ≤ R) : ConvergesOn g R' :=
  fun s hs hs' => hg s hs (hs'.trans_le h)

/-- The double series `(i + 1) (j + 1) q^(i + j)` converges for `0 ≤ q < 1`. -/
theorem summable_geometric_weight {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    Summable fun d : Fin 2 →₀ ℕ => ((d 0 : ℝ) + 1) * ((d 1 : ℝ) + 1) * q ^ (d 0 + d 1) := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg h0]
  have h : Summable fun i : ℕ => ((i : ℝ) + 1) * q ^ i := by
    simp only [add_mul, one_mul]
    exact ((summable_pow_mul_geometric_of_norm_lt_one 1 hq).congr fun i => by simp).add
      (summable_geometric_of_lt_one h0 h1)
  have h2 := (h.mul_of_nonneg h (fun i => by positivity) fun i => by positivity).comp_injective
    ((Finsupp.equivFunOnFinite.trans (finTwoArrowEquiv ℕ)).injective :
      Function.Injective fun d : Fin 2 →₀ ℕ =>
        (Finsupp.equivFunOnFinite.trans (finTwoArrowEquiv ℕ)) d)
  refine h2.congr fun d => ?_
  simp [finTwoArrowEquiv, pow_add]
  ring

/-- The double series `q ^ (i + j)` converges for `0 ≤ q < 1`. -/
theorem summable_geometric_two {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    Summable fun d : Fin 2 →₀ ℕ => q ^ (d 0 + d 1) :=
  (summable_geometric_weight h0 h1).of_nonneg_of_le (fun _ => pow_nonneg h0 _) fun d =>
    le_mul_of_one_le_left (pow_nonneg h0 _) (one_le_mul_of_one_le_of_one_le (by simp) (by simp))

/-- On a smaller closed ball the terms are dominated by a geometric series. -/
theorem exists_coeff_bound (hg : ConvergesOn g R) (hs : 0 ≤ s) (hsR : s < R) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ d : Fin 2 →₀ ℕ, ‖coeff d g.1‖ * s ^ (d 0 + d 1) ≤ C * q ^ (d 0 + d 1) := by
  obtain ⟨t, hst, htR⟩ := exists_between hsR
  have ht : 0 < t := hs.trans_lt hst
  obtain ⟨C, hC⟩ := hg t ht.le htR
  refine ⟨C, s / t, (mul_nonneg (norm_nonneg _) (pow_nonneg ht.le _)).trans (hC 0), by positivity,
    (div_lt_one ht).2 hst, fun d => ?_⟩
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos ht _), mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hC d) (pow_nonneg hs _)

/-- The size of one term at a point of the ball of radius `s`. -/
theorem norm_term_le (hp : ‖p‖ ≤ s) (c : ℂ) (i j : ℕ) :
    ‖c * p.1 ^ i * p.2 ^ j‖ ≤ ‖c‖ * s ^ (i + j) := by
  have hs : 0 ≤ s := (norm_nonneg p).trans hp
  rw [norm_mul, norm_mul, norm_pow, norm_pow, pow_add, mul_assoc]
  gcongr
  · exact (norm_fst_le p).trans hp
  · exact (norm_snd_le p).trans hp

/-- Inside the ball of convergence the series converges absolutely. -/
theorem summable_norm_term (hg : ConvergesOn g R) (hp : ‖p‖ < R) :
    Summable fun d : Fin 2 →₀ ℕ => ‖coeff d g.1 * p.1 ^ d 0 * p.2 ^ d 1‖ := by
  obtain ⟨C, q, -, hq0, hq1, hC⟩ := exists_coeff_bound hg (norm_nonneg p) hp
  exact ((summable_geometric_two hq0 hq1).mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _)
    fun d => (norm_term_le le_rfl _ _ _).trans (hC d)

/-- Inside the ball of convergence the series sums to the value of the germ. -/
theorem hasSum_germFun (hg : ConvergesOn g R) (hp : ‖p‖ < R) :
    HasSum (fun d : Fin 2 →₀ ℕ => coeff d g.1 * p.1 ^ d 0 * p.2 ^ d 1) (germFun g p) :=
  (summable_norm_term hg hp).of_norm.hasSum

/-- The partial derivatives converge on the same ball. -/
theorem ConvergesOn.partialDeriv (hg : ConvergesOn g R) (i : Fin 2) :
    ConvergesOn (partialDeriv i g) R := by
  intro s hs hsR
  obtain ⟨t, hst, htR⟩ := exists_between hsR
  have ht : 0 < t := hs.trans_lt hst
  obtain ⟨C, hC⟩ := hg t ht.le htR
  have hC0 : 0 ≤ C := (mul_nonneg (norm_nonneg _) (pow_nonneg ht.le _)).trans (hC 0)
  have hsum := summable_geometric_weight (q := s / t) (by positivity) ((div_lt_one ht).2 hst)
  refine ⟨C / t * ∑' d : Fin 2 →₀ ℕ, ((d 0 : ℝ) + 1) * ((d 1 : ℝ) + 1) * (s / t) ^ (d 0 + d 1),
    fun d => ?_⟩
  have hd : (d + Finsupp.single i 1 : Fin 2 →₀ ℕ) 0 + (d + Finsupp.single i 1 : Fin 2 →₀ ℕ) 1 =
      d 0 + d 1 + 1 := by
    fin_cases i <;> simp <;> omega
  have h := hC (d + Finsupp.single i 1)
  rw [hd, pow_succ, ← mul_assoc, ← le_div_iff₀ ht] at h
  have hi : (d i : ℝ) + 1 ≤ ((d 0 : ℝ) + 1) * ((d 1 : ℝ) + 1) := by
    fin_cases i
    · exact le_mul_of_one_le_right (by positivity) (by simp)
    · exact le_mul_of_one_le_left (by positivity) (by simp)
  show ‖coeff d (MvPowerSeries.pderiv ℂ i g.1)‖ * _ ≤ _
  rw [coeff_pderiv, norm_mul, show ‖((d i : ℕ) : ℂ) + 1‖ = (d i : ℝ) + 1 by
    rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]]
  calc ‖coeff (d + Finsupp.single i 1) g.1‖ * ((d i : ℝ) + 1) * s ^ (d 0 + d 1)
      = ‖coeff (d + Finsupp.single i 1) g.1‖ * t ^ (d 0 + d 1) *
          (((d i : ℝ) + 1) * (s / t) ^ (d 0 + d 1)) := by
        rw [div_pow]; field_simp
    _ ≤ C / t * (((d 0 : ℝ) + 1) * ((d 1 : ℝ) + 1) * (s / t) ^ (d 0 + d 1)) := by
        gcongr
    _ ≤ _ := by
        gcongr
        exact hsum.le_tsum d fun e _ => by positivity

/-- The series of `i a^(i-1) b^j`, re-indexed, is that of the derivative. -/
theorem tsum_shift (i : Fin 2) (F : (Fin 2 →₀ ℕ) → ℂ) :
    ∑' d : Fin 2 →₀ ℕ, (d i : ℂ) * F d =
      ∑' d : Fin 2 →₀ ℕ, ((d i : ℂ) + 1) * F (d + Finsupp.single i 1) := by
  rw [← Function.Injective.tsum_eq (add_left_injective (Finsupp.single i 1))]
  · exact tsum_congr fun d => by simp
  · intro d hd
    have hdi : d i ≠ 0 := fun h0 => hd (by simp [h0])
    exact ⟨d - Finsupp.single i 1, tsub_add_cancel_of_le
      (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hdi))⟩

/-- The derivative of a monomial in two variables. -/
theorem hasFDerivAt_monomial (c : ℂ) (i j : ℕ) (x : ℂ × ℂ) :
    HasFDerivAt (fun y : ℂ × ℂ => c * y.1 ^ i * y.2 ^ j)
      (((i : ℂ) * (c * x.1 ^ (i - 1) * x.2 ^ j)) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        ((j : ℂ) * (c * x.1 ^ i * x.2 ^ (j - 1))) • ContinuousLinearMap.snd ℂ ℂ ℂ) x := by
  have h1 : HasFDerivAt (fun y : ℂ × ℂ => c * y.1 ^ i)
      (c • (i • x.1 ^ (i - 1)) • ContinuousLinearMap.fst ℂ ℂ ℂ) x :=
    (hasFDerivAt_fst.pow i).const_mul c
  have h2 : HasFDerivAt (fun y : ℂ × ℂ => y.2 ^ j)
      ((j • x.2 ^ (j - 1)) • ContinuousLinearMap.snd ℂ ℂ ℂ) x :=
    hasFDerivAt_snd.pow j
  refine (h1.mul h2).congr_fderiv ?_
  rw [smul_smul, smul_smul, smul_smul, nsmul_eq_mul, nsmul_eq_mul, add_comm]
  congr 1 <;> congr 1 <;> ring

/-- The norm of a functional on `ℂ × ℂ` is at most the sum of those of its two coefficients. -/
theorem norm_smul_fst_add_smul_snd_le (a b : ℂ) :
    ‖a • ContinuousLinearMap.fst ℂ ℂ ℂ + b • ContinuousLinearMap.snd ℂ ℂ ℂ‖ ≤ ‖a‖ + ‖b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  calc ‖(a • ContinuousLinearMap.fst ℂ ℂ ℂ + b • ContinuousLinearMap.snd ℂ ℂ ℂ) x‖
      = ‖a * x.1 + b * x.2‖ := by simp
    _ ≤ ‖a‖ * ‖x‖ + ‖b‖ * ‖x‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul] <;> gcongr
        exacts [norm_fst_le x, norm_snd_le x]
    _ = (‖a‖ + ‖b‖) * ‖x‖ := by ring

/-- **The derivative of the function of a series** comes from its partial derivatives. -/
theorem hasFDerivAt_germFun (hg : ConvergesOn g R) (hp : ‖p‖ < R) :
    HasFDerivAt (germFun g)
      (germFun (partialDeriv 0 g) p • ContinuousLinearMap.fst ℂ ℂ ℂ +
        germFun (partialDeriv 1 g) p • ContinuousLinearMap.snd ℂ ℂ ℂ) p := by
  obtain ⟨s, hps, hsR⟩ := exists_between hp
  have hs : 0 < s := (norm_nonneg p).trans_lt hps
  obtain ⟨C, q, hC0, hq0, hq1, hC⟩ := exists_coeff_bound hg hs.le hsR
  set c := fun d : Fin 2 →₀ ℕ => coeff d g.1
  set A := fun (x : ℂ × ℂ) (d : Fin 2 →₀ ℕ) =>
    (d 0 : ℂ) * (c d * x.1 ^ (d 0 - 1) * x.2 ^ d 1)
  set B := fun (x : ℂ × ℂ) (d : Fin 2 →₀ ℕ) =>
    (d 1 : ℂ) * (c d * x.1 ^ d 0 * x.2 ^ (d 1 - 1))
  set u := fun d : Fin 2 →₀ ℕ =>
    C / s * (((d 0 : ℝ) + 1) * ((d 1 : ℝ) + 1) * q ^ (d 0 + d 1))
  have hu : Summable u := (summable_geometric_weight hq0 hq1).mul_left _
  have key : ∀ (x : ℂ × ℂ) (d : Fin 2 →₀ ℕ) (k i j : ℕ), ‖x‖ ≤ s → (k ≠ 0 → i + j + 1 = d 0 + d 1) →
      ‖(k : ℂ) * (c d * x.1 ^ i * x.2 ^ j)‖ ≤ k * (C / s * q ^ (d 0 + d 1)) := by
    intro x d k i j hx hij
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    rw [norm_mul, Complex.norm_natCast]
    gcongr
    refine (norm_term_le hx _ _ _).trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hs, mul_assoc, ← pow_succ, hij hk]
    exact hC d
  have hA : ∀ (x : ℂ × ℂ) d, ‖x‖ ≤ s → ‖A x d‖ ≤ u d := by
    intro x d hx
    refine (key x d (d 0) (d 0 - 1) (d 1) hx fun h => by omega).trans ?_
    rw [show u d = ((d 0 : ℝ) + 1) * ((d 1 : ℝ) + 1) * (C / s * q ^ (d 0 + d 1)) by
      simp only [u]; ring]
    gcongr
    nlinarith [Nat.cast_nonneg (α := ℝ) (d 0), Nat.cast_nonneg (α := ℝ) (d 1)]
  have hB : ∀ (x : ℂ × ℂ) d, ‖x‖ ≤ s → ‖B x d‖ ≤ u d := by
    intro x d hx
    refine (key x d (d 1) (d 0) (d 1 - 1) hx fun h => by omega).trans ?_
    rw [show u d = ((d 0 : ℝ) + 1) * ((d 1 : ℝ) + 1) * (C / s * q ^ (d 0 + d 1)) by
      simp only [u]; ring]
    gcongr
    nlinarith [Nat.cast_nonneg (α := ℝ) (d 0), Nat.cast_nonneg (α := ℝ) (d 1)]
  have hterm : ∀ (d : Fin 2 →₀ ℕ) (x : ℂ × ℂ),
      HasFDerivAt (fun y : ℂ × ℂ => c d * y.1 ^ d 0 * y.2 ^ d 1)
        (A x d • ContinuousLinearMap.fst ℂ ℂ ℂ + B x d • ContinuousLinearMap.snd ℂ ℂ ℂ) x :=
    fun d x => hasFDerivAt_monomial (c d) (d 0) (d 1) x
  have hmain := hasFDerivAt_tsum_of_isPreconnected (hu.add hu)
    (Metric.isOpen_ball (x := (0 : ℂ × ℂ)) (ε := s))
    (convex_ball _ _).isPreconnected (fun d x _ => hterm d x)
    (fun d x hx => (norm_smul_fst_add_smul_snd_le _ _).trans (add_le_add
      (hA x d (mem_ball_zero_iff.1 hx).le) (hB x d (mem_ball_zero_iff.1 hx).le)))
    (mem_ball_self hs) (summable_norm_term hg (p := 0) (by simpa using hs.trans hsR)).of_norm
    (mem_ball_zero_iff.2 hps)
  have sA : Summable (A p) := Summable.of_norm_bounded hu fun d => hA p d hps.le
  have sB : Summable (B p) := Summable.of_norm_bounded hu fun d => hB p d hps.le
  have eA : ∑' d, A p d = germFun (partialDeriv 0 g) p := by
    rw [tsum_shift]
    exact tsum_congr fun d => by
      show _ = coeff d (MvPowerSeries.pderiv ℂ 0 g.1) * _ * _
      rw [coeff_pderiv]
      simp [c]
      ring
  have eB : ∑' d, B p d = germFun (partialDeriv 1 g) p := by
    rw [tsum_shift]
    exact tsum_congr fun d => by
      show _ = coeff d (MvPowerSeries.pderiv ℂ 1 g.1) * _ * _
      rw [coeff_pderiv]
      simp [c]
      ring
  rwa [Summable.tsum_add (sA.smul_const _) (sB.smul_const _), sA.tsum_smul_const,
    sB.tsum_smul_const, eA, eB] at hmain

/-- **The function of a series is smooth over `ℂ`** on its ball of convergence. -/
theorem contDiffOn_germFun (hg : ConvergesOn g R) :
    ContDiffOn ℂ ∞ (germFun g) (ball 0 R) := by
  refine contDiffOn_infty.2 fun n => ?_
  induction n generalizing g with
  | zero =>
    refine contDiffOn_zero.2 fun p hp => ?_
    exact (hasFDerivAt_germFun hg (mem_ball_zero_iff.1 hp)).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun p hp => (hasFDerivAt_germFun hg (mem_ball_zero_iff.1 hp)).differentiableAt
      |>.differentiableWithinAt, fun h => absurd h (by simp), ?_⟩
    exact (((ih (hg.partialDeriv 0)).smul contDiffOn_const).add
      ((ih (hg.partialDeriv 1)).smul contDiffOn_const)).congr
      fun p hp => (hasFDerivAt_germFun hg (mem_ball_zero_iff.1 hp)).fderiv

/-- The germ of a coordinate takes the value of the coordinate. -/
theorem germFun_X (i : Fin 2) (p : ℂ × ℂ) :
    germFun (_root_.PlaneCurve.X i) p = ![p.1, p.2] i := by
  classical
  rw [germFun, eval, tsum_eq_single (Finsupp.single i 1)]
  · fin_cases i <;> simp [_root_.PlaneCurve.X, MvPowerSeries.coeff_X]
  · intro d hd
    simp [_root_.PlaneCurve.X, MvPowerSeries.coeff_X, hd]

/-- The value of a sum of germs is the sum of the values. -/
theorem germFun_add (hg : ConvergesOn g R) (hh : ConvergesOn h R) (hp : ‖p‖ < R) :
    germFun (g + h) p = germFun g p + germFun h p := by
  rw [germFun, eval, ← ((hasSum_germFun hg hp).add (hasSum_germFun hh hp)).tsum_eq]
  exact tsum_congr fun d => by simp [add_mul]

/-- The Cauchy product of two absolutely convergent double series. -/
theorem tsum_mul_tsum_antidiagonal (u v : (Fin 2 →₀ ℕ) → ℂ) (hu : Summable fun d => ‖u d‖)
    (hv : Summable fun d => ‖v d‖) :
    (∑' d, u d) * ∑' d, v d = ∑' d, ∑ e ∈ antidiagonal d, u e.1 * v e.2 :=
  hu.of_norm.tsum_mul_tsum_eq_tsum_sum_antidiagonal hv.of_norm
    (summable_mul_of_summable_norm (f := u) (g := v) hu hv)

/-- The value of a product of germs is the product of the values. -/
theorem germFun_mul (hg : ConvergesOn g R) (hh : ConvergesOn h R) (hp : ‖p‖ < R) :
    germFun (g * h) p = germFun g p * germFun h p := by
  show eval (g * h) p.1 p.2 = eval g p.1 p.2 * eval h p.1 p.2
  simp only [eval]
  rw [tsum_mul_tsum_antidiagonal
    (fun d : Fin 2 →₀ ℕ => coeff d g.1 * p.1 ^ d 0 * p.2 ^ d 1)
    (fun d : Fin 2 →₀ ℕ => coeff d h.1 * p.1 ^ d 0 * p.2 ^ d 1)
    (summable_norm_term hg hp) (summable_norm_term hh hp)]
  refine tsum_congr fun d => ?_
  rw [Subalgebra.coe_mul, coeff_mul, sum_mul, sum_mul]
  refine sum_congr rfl fun e he => ?_
  rw [mem_antidiagonal] at he
  rw [← he, Finsupp.add_apply, Finsupp.add_apply, pow_add, pow_add]
  ring

/-- The common zeros of the generators of an ideal are zeros of its elements, near the origin. -/
theorem exists_germFun_eq_zero_of_mem_span_pair {a b c : convergentSeries}
    (hc : c ∈ Ideal.span ({a, b} : Set convergentSeries)) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ p : ℂ × ℂ, ‖p‖ < δ → germFun a p = 0 → germFun b p = 0 → germFun c p = 0 := by
  obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.1 hc
  obtain ⟨r₁, h₁, k₁⟩ := exists_convergesOn u
  obtain ⟨r₂, h₂, k₂⟩ := exists_convergesOn v
  obtain ⟨r₃, h₃, k₃⟩ := exists_convergesOn a
  obtain ⟨r₄, h₄, k₄⟩ := exists_convergesOn b
  obtain ⟨r₅, h₅, k₅⟩ := exists_convergesOn (u * a)
  obtain ⟨r₆, h₆, k₆⟩ := exists_convergesOn (v * b)
  refine ⟨min (min (min r₁ r₂) (min r₃ r₄)) (min r₅ r₆), by positivity, fun p hp ha hb => ?_⟩
  simp only [lt_min_iff] at hp
  rw [germFun_add (k₅.mono (min_le_left r₅ r₆)) (k₆.mono (min_le_right r₅ r₆))
      (lt_min hp.2.1 hp.2.2),
    germFun_mul (k₁.mono (min_le_left r₁ r₃)) (k₃.mono (min_le_right r₁ r₃))
      (lt_min hp.1.1.1 hp.1.2.1),
    germFun_mul (k₂.mono (min_le_left r₂ r₄)) (k₄.mono (min_le_right r₂ r₄))
      (lt_min hp.1.1.2 hp.1.2.2), ha, hb, mul_zero, mul_zero, add_zero]

/-! ### The lowest form -/

/-- The exponent `(i, j)`. -/
def pairIndex (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

/-- The first entry of the index of a pair. -/
theorem pairIndex_apply_zero (i j : ℕ) : pairIndex i j 0 = i := by simp [pairIndex]

/-- The second entry of the index of a pair. -/
theorem pairIndex_apply_one (i j : ℕ) : pairIndex i j 1 = j := by simp [pairIndex]

/-- An index is the index of the pair of its entries. -/
theorem pairIndex_eta (d : Fin 2 →₀ ℕ) : pairIndex (d 0) (d 1) = d := by
  ext i
  fin_cases i <;> simp [pairIndex]

/-- The homogeneous part of degree `n`, as a function. -/
def form (g : convergentSeries) (n : ℕ) (p : ℂ × ℂ) : ℂ :=
  ∑ i ∈ range (n + 1), coeff (pairIndex i (n - i)) g.1 * p.1 ^ i * p.2 ^ (n - i)

/-- The homogeneous part of degree `n` at `(1, t)`, a polynomial in the slope `t`. -/
def slopePoly (g : convergentSeries) (n : ℕ) : Polynomial ℂ :=
  ∑ i ∈ range (n + 1), Polynomial.monomial (n - i) (coeff (pairIndex i (n - i)) g.1)

/-- The slope polynomial is the homogeneous part on the points `(1, t)`. -/
theorem eval_slopePoly (g : convergentSeries) (n : ℕ) (t : ℂ) :
    (slopePoly g n).eval t = form g n (1, t) := by
  simp [slopePoly, form, Polynomial.eval_finsetSum]

/-- The part of degree `n` is homogeneous of degree `n`. -/
theorem form_mul (g : convergentSeries) (n : ℕ) (c a b : ℂ) :
    form g n (c * a, c * b) = c ^ n * form g n (a, b) := by
  simp only [form, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hsplit : c ^ n = c ^ i * c ^ (n - i) := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ (mem_range.1 hi))]
  rw [hsplit, mul_pow, mul_pow]
  ring

/-- The degree `n` is the order of the series: the smaller parts vanish and that of degree `n`
does not. -/
def IsOrder (g : convergentSeries) (n : ℕ) : Prop :=
  (∀ d : Fin 2 →₀ ℕ, d 0 + d 1 < n → coeff d g.1 = 0) ∧
    ∃ d : Fin 2 →₀ ℕ, d 0 + d 1 = n ∧ coeff d g.1 ≠ 0

/-- A non-zero germ has an order. -/
theorem exists_isOrder (hg : g ≠ 0) : ∃ n, IsOrder g n := by
  classical
  have h : ∃ n, ∃ d : Fin 2 →₀ ℕ, d 0 + d 1 = n ∧ coeff d g.1 ≠ 0 := by
    by_contra hne
    refine hg (Subtype.ext (MvPowerSeries.ext fun d => ?_))
    by_contra hd
    exact hne ⟨_, d, rfl, hd⟩
  refine ⟨Nat.find h, fun d hd => ?_, Nat.find_spec h⟩
  by_contra hne
  exact Nat.find_min h hd ⟨d, rfl, hne⟩

/-- A germ vanishing at the origin has a positive order. -/
theorem IsOrder.pos (hn : IsOrder g n) (h0 : constantCoeff g.1 = 0) : 0 < n := by
  obtain ⟨d, hd, hne⟩ := hn.2
  refine Nat.pos_of_ne_zero fun hn0 => hne ?_
  obtain rfl : d = 0 := Finsupp.ext fun i => by fin_cases i <;> simp <;> omega
  rw [coeff_zero_eq_constantCoeff_apply, h0]

/-- The leading form is non-zero at some point `(1, t)`. -/
theorem IsOrder.exists_form_ne_zero (hn : IsOrder g n) : ∃ t : ℂ, form g n (1, t) ≠ 0 := by
  obtain ⟨d, hd, hne⟩ := hn.2
  have hp : slopePoly g n ≠ 0 := by
    intro h
    refine hne ?_
    have hc := congrArg (fun P : Polynomial ℂ => P.coeff (d 1)) h
    simp only [slopePoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Polynomial.coeff_zero] at hc
    rw [sum_eq_single (d 0)] at hc
    · rwa [if_pos (by omega), show n - d 0 = d 1 by omega, pairIndex_eta] at hc
    · intro i hi hid
      rw [mem_range] at hi
      exact if_neg (by omega)
    · intro hd0
      exact absurd (mem_range.2 (by omega)) hd0
  obtain ⟨t, ht⟩ := Polynomial.exists_eval_ne_zero_of_natDegree_lt_card (R := ℂ) (slopePoly g n) hp
    (lt_of_lt_of_le Cardinal.natCast_lt_aleph0 (Cardinal.aleph0_le_mk ℂ))
  exact ⟨t, by rwa [← eval_slopePoly]⟩

/-- **The function of a series is its lowest form up to higher order.** -/
theorem exists_bound_sub_form (hg : ConvergesOn g R) (hn : IsOrder g n) (hs : 0 < s)
    (hsR : s < R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p : ℂ × ℂ, ‖p‖ ≤ s → ‖germFun g p - form g n p‖ ≤ K * ‖p‖ ^ (n + 1) := by
  classical
  obtain ⟨C, q, hC0, hq0, hq1, hC⟩ := exists_coeff_bound hg hs.le hsR
  have hgeo := summable_geometric_two hq0 hq1
  refine ⟨C / s ^ (n + 1) * ∑' d : Fin 2 →₀ ℕ, q ^ (d 0 + d 1),
    mul_nonneg (by positivity) (tsum_nonneg fun d => pow_nonneg hq0 _), fun p hp => ?_⟩
  have hfin : HasSum (fun d : Fin 2 →₀ ℕ =>
      if d 0 + d 1 = n then coeff d g.1 * p.1 ^ d 0 * p.2 ^ d 1 else 0) (form g n p) := by
    have hinj : Set.InjOn (fun i => pairIndex i (n - i)) (range (n + 1) : Set ℕ) :=
      fun i _ j _ h => by simpa [pairIndex_apply_zero] using DFunLike.congr_fun h 0
    have : HasSum _ (∑ d ∈ (range (n + 1)).image fun i => pairIndex i (n - i),
        if d 0 + d 1 = n then coeff d g.1 * p.1 ^ d 0 * p.2 ^ d 1 else 0) :=
      hasSum_sum_of_ne_finset_zero (f := fun d : Fin 2 →₀ ℕ =>
        if d 0 + d 1 = n then coeff d g.1 * p.1 ^ d 0 * p.2 ^ d 1 else 0) fun d hd => by
        rw [if_neg]
        intro h
        refine hd (mem_image.2 ⟨d 0, mem_range.2 (by omega), ?_⟩)
        rw [show n - d 0 = d 1 by omega, pairIndex_eta]
    rw [sum_image hinj] at this
    convert this using 1
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [pairIndex_apply_zero, pairIndex_apply_one, if_pos (by omega)]
  have hrest := (hasSum_germFun hg (hp.trans_lt hsR)).sub hfin
  rw [← hrest.tsum_eq]
  refine (tsum_of_norm_bounded ((hgeo.mul_left
    (C / s ^ (n + 1) * ‖p‖ ^ (n + 1))).hasSum) fun d => ?_).trans_eq ?_
  · rcases lt_trichotomy (d 0 + d 1) n with h | h | h
    · rw [hn.1 d h, if_neg h.ne]
      simpa using mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (norm_nonneg p) _))
        (pow_nonneg hq0 (d 0 + d 1))
    · rw [if_pos h, sub_self, norm_zero]
      positivity
    · rw [if_neg h.ne', sub_zero]
      refine (norm_term_le le_rfl _ _ _).trans ?_
      have hle : (‖p‖ / s) ^ (d 0 + d 1) ≤ (‖p‖ / s) ^ (n + 1) :=
        pow_le_pow_of_le_one (by positivity) ((div_le_one hs).2 hp) h
      calc ‖coeff d g.1‖ * ‖p‖ ^ (d 0 + d 1)
          = ‖coeff d g.1‖ * s ^ (d 0 + d 1) * (‖p‖ / s) ^ (d 0 + d 1) := by
            rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hs.ne']
        _ ≤ C * q ^ (d 0 + d 1) * (‖p‖ / s) ^ (n + 1) :=
            mul_le_mul (hC d) hle (by positivity) (mul_nonneg hC0 (pow_nonneg hq0 _))
        _ = C / s ^ (n + 1) * ‖p‖ ^ (n + 1) * q ^ (d 0 + d 1) := by
            rw [div_pow]; ring
  · rw [tsum_mul_left]
    ring

end SkeinStructure.PlaneCurve

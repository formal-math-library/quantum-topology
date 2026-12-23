/-
Moments of the Gaussian in finitely many variables.
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Moments of a Gaussian in finitely many variables

The integrals against `exp (-N |y|²/2)` of the powers of the length, of monomials, of powers of
linear forms and of the square of a cubic form, with all constants explicit.  The weights of the
monomials are computable, so that an effective estimate can be tested with rational numbers.

## Main definitions

* `VolumeConjecture.ModularityAux.sqSum`: the square of the Euclidean length.
* `VolumeConjecture.ModularityAux.momentFactor`: the moments of the length.
* `VolumeConjecture.ModularityAux.gaussianMoment`, `gaussianWeight`: the moments of monomials.

## Main results

* `VolumeConjecture.ModularityAux.integral_sqSum_pow_mul_exp`
* `VolumeConjecture.ModularityAux.integral_monomial_mul_exp`
* `VolumeConjecture.ModularityAux.integral_linearForm_pow`, `integral_norm_complexForm_pow_le`
* `VolumeConjecture.ModularityAux.integral_cubic_sq`
-/

noncomputable section

open MeasureTheory Finset
open scoped Real RealInnerProductSpace

namespace VolumeConjecture.ModularityAux

variable {n : ℕ}

/-- The square of the Euclidean length. -/
def sqSum (y : Fin n → ℝ) : ℝ := ∑ i, y i ^ 2

/-- The `2k`-th moment of the length of a standard Gaussian vector. -/
def momentFactor (n k : ℕ) : ℝ := ∏ i ∈ range k, ((n : ℝ) + 2 * i)

theorem sqSum_nonneg (y : Fin n → ℝ) : 0 ≤ sqSum y := sum_nonneg fun _ _ => sq_nonneg _

@[fun_prop]
theorem continuous_sqSum : Continuous (sqSum (n := n)) := by unfold sqSum; fun_prop

theorem sqSum_neg (y : Fin n → ℝ) : sqSum (-y) = sqSum y := by simp [sqSum]

theorem momentFactor_pos (hn : 0 < n) (k : ℕ) : 0 < momentFactor n k :=
  prod_pos fun i _ => by positivity

/-- The whole Gaussian integral. -/
theorem integral_exp_neg_sqSum (η : ℝ) :
    ∫ y : Fin n → ℝ, Real.exp (-(η / 2) * sqSum y) = Real.sqrt (2 * π / η) ^ n := by
  simp only [sqSum, mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_volume_eq_pow fun t : ℝ => Real.exp (-(η / 2) * t ^ 2),
    integral_gaussian, Fintype.card_fin]
  congr 2
  ring

/-- A radial integral by the Euclidean length. -/
theorem integral_radial (hn : 0 < n) (f : ℝ → ℝ) :
    ∫ y : Fin n → ℝ, f (Real.sqrt (sqSum y)) =
      n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (n - 1) * f t := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp',
    show (fun x : EuclideanSpace ℝ (Fin n) =>
      f (Real.sqrt (sqSum ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm x)))) = fun x => f ‖x‖ by
      funext x
      simp [EuclideanSpace.norm_eq, sqSum]]
  rw [integral_fun_norm_addHaar, finrank_euclideanSpace_fin]
  simp [mul_assoc]

/-- The Gaussian moments of the length. -/
theorem integral_sqSum_pow_mul_exp (hn : 0 < n) {η : ℝ} (hη : 0 < η) (k : ℕ) :
    ∫ y : Fin n → ℝ, sqSum y ^ k * Real.exp (-(η / 2) * sqSum y) =
      Real.sqrt (2 * π / η) ^ n * (momentFactor n k / η ^ k) := by
  induction k with
  | zero => simpa [momentFactor] using integral_exp_neg_sqSum (n := n) η
  | succ k ih =>
    have hrad : ∀ m : ℕ, ∫ y : Fin n → ℝ, sqSum y ^ m * Real.exp (-(η / 2) * sqSum y) =
        n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          ((η / 2) ^ (-((n + 2 * m : ℕ) : ℝ) / 2) * (1 / 2) *
            Real.Gamma (((n + 2 * m : ℕ) : ℝ) / 2)) := fun m => by
      have h := integral_radial hn fun t => (t ^ 2) ^ m * Real.exp (-(η / 2) * t ^ 2)
      simp only [Real.sq_sqrt (sqSum_nonneg _)] at h
      have hcast : ((n - 1 + 2 * m : ℕ) : ℝ) + 1 = ((n + 2 * m : ℕ) : ℝ) := by
        rw [← Nat.cast_add_one]
        congr 1
        omega
      rw [h, setIntegral_congr_fun measurableSet_Ioi
          (g := fun t => t ^ ((n - 1 + 2 * m : ℕ) : ℝ) * Real.exp (-(η / 2) * t ^ (2 : ℝ)))
          fun t _ => by
            simp only [Real.rpow_natCast, Real.rpow_two]
            ring,
        integral_rpow_mul_exp_neg_mul_rpow two_pos
          ((show (-1 : ℝ) < 0 by norm_num).trans_le (Nat.cast_nonneg _)) (half_pos hη), hcast]
    have hpos : (0 : ℝ) < ((n + 2 * k : ℕ) : ℝ) / 2 := by
      have : 0 < n + 2 * k := by omega
      positivity
    have hstep : ∫ y : Fin n → ℝ, sqSum y ^ (k + 1) * Real.exp (-(η / 2) * sqSum y) =
        ((n + 2 * k : ℕ) : ℝ) / η *
          ∫ y : Fin n → ℝ, sqSum y ^ k * Real.exp (-(η / 2) * sqSum y) := by
      rw [hrad, hrad, show ((n + 2 * (k + 1) : ℕ) : ℝ) / 2 = ((n + 2 * k : ℕ) : ℝ) / 2 + 1 by
        push_cast; ring, Real.Gamma_add_one hpos.ne',
        show -((n + 2 * (k + 1) : ℕ) : ℝ) / 2 = -((n + 2 * k : ℕ) : ℝ) / 2 + -1 by
          push_cast; ring, Real.rpow_add (half_pos hη), Real.rpow_neg_one]
      field_simp
    rw [hstep, ih, show momentFactor n (k + 1) = momentFactor n k * ((n : ℝ) + 2 * k) from
      prod_range_succ _ _, pow_succ]
    push_cast
    field_simp

theorem integrable_sqSum_pow_mul_exp (hn : 0 < n) {η : ℝ} (hη : 0 < η) (k : ℕ) :
    Integrable fun y : Fin n → ℝ => sqSum y ^ k * Real.exp (-(η / 2) * sqSum y) := by
  by_contra h
  have h' := (integral_sqSum_pow_mul_exp hn hη k).symm.trans (integral_undef h)
  have := momentFactor_pos hn k
  have : (0 : ℝ) < Real.sqrt (2 * π / η) := Real.sqrt_pos.2 (by positivity)
  exact (ne_of_gt (by positivity)) h'

/-- The moments of a standard Gaussian variable: `(k - 1)!!` for even `k`, `0` for odd `k`. -/
def gaussianMoment : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | k + 2 => (k + 1) * gaussianMoment k

/-- The moment of the monomial with the list `l` of indices. -/
def gaussianWeight (l : List (Fin n)) : ℕ := ∏ i, gaussianMoment (l.count i)

theorem gaussianMoment_two_mul (m : ℕ) : (gaussianMoment (2 * m) : ℝ) = momentFactor 1 m := by
  induction m with
  | zero => simp [gaussianMoment, momentFactor]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, gaussianMoment,
      show momentFactor 1 (m + 1) = momentFactor 1 m * ((1 : ℕ) + 2 * (m : ℝ)) from
        prod_range_succ _ _, ← ih]
    push_cast
    ring

theorem gaussianMoment_two_mul_add_one (m : ℕ) : gaussianMoment (2 * m + 1) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, gaussianMoment, ih, mul_zero]

variable {N : ℝ}

/-- The moments in one variable. -/
theorem integral_pow_mul_exp (hN : 0 < N) (k : ℕ) :
    ∫ t : ℝ, t ^ k * Real.exp (-(N / 2) * t ^ 2) =
      gaussianMoment k * Real.sqrt (1 / N) ^ k * Real.sqrt (2 * π / N) := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have h := integral_sqSum_pow_mul_exp (n := 1) one_pos hN m
    have e := (volume_preserving_funUnique (Fin 1) ℝ).symm.integral_comp'
      fun y : Fin 1 → ℝ => sqSum y ^ m * Real.exp (-(N / 2) * sqSum y)
    replace h := e.trans h
    simp only [sqSum, Fin.sum_univ_one, MeasurableEquiv.funUnique_symm_apply, ← pow_mul,
      show ∀ x : ℝ, (uniqueElim x : Fin 1 → ℝ) 0 = x from fun x => uniqueElim_default _,
      ← pow_mul, pow_one] at h
    rw [h]
    rw [gaussianMoment_two_mul, pow_mul (Real.sqrt (1 / N)), Real.sq_sqrt (by positivity),
      div_pow, one_pow]
    ring
  · have h := integral_neg_eq_self (μ := (volume : Measure ℝ))
      (f := fun t : ℝ => t ^ (2 * m + 1) * Real.exp (-(N / 2) * t ^ 2))
    simp only [Odd.neg_pow (odd_two_mul_add_one m), neg_sq, neg_mul, integral_neg] at h
    rw [gaussianMoment_two_mul_add_one]
    simp only [Nat.cast_zero, zero_mul, neg_mul]
    linarith

theorem integrable_pow_mul_exp (hN : 0 < N) (k : ℕ) :
    Integrable fun t : ℝ => t ^ k * Real.exp (-(N / 2) * t ^ 2) := by
  simpa using integrable_rpow_mul_exp_neg_mul_sq (half_pos hN) (s := (k : ℝ))
    ((show (-1 : ℝ) < 0 by norm_num).trans_le k.cast_nonneg)

theorem list_prod_map_eq (l : List (Fin n)) (y : Fin n → ℝ) :
    (l.map y).prod = ∏ i, y i ^ l.count i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, show y a = ∏ i, y i ^ (if a = i then 1 else 0) by simp,
      ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← pow_add, List.count_cons, add_comm]
    simp

theorem exp_neg_mul_sqSum (N : ℝ) (y : Fin n → ℝ) :
    Real.exp (-(N / 2) * sqSum y) = ∏ i, Real.exp (-(N / 2) * y i ^ 2) := by
  rw [sqSum, mul_sum, Real.exp_sum]

theorem integrable_monomial_mul_exp (hN : 0 < N) (l : List (Fin n)) :
    Integrable fun y : Fin n → ℝ => (l.map y).prod * Real.exp (-(N / 2) * sqSum y) := by
  simp only [list_prod_map_eq, exp_neg_mul_sqSum, ← prod_mul_distrib]
  exact Integrable.fintype_prod fun i => integrable_pow_mul_exp hN (l.count i)

/-- **The moments of monomials.** -/
theorem integral_monomial_mul_exp (hN : 0 < N) (l : List (Fin n)) :
    ∫ y : Fin n → ℝ, (l.map y).prod * Real.exp (-(N / 2) * sqSum y) =
      gaussianWeight l * Real.sqrt (1 / N) ^ l.length * Real.sqrt (2 * π / N) ^ n := by
  simp only [list_prod_map_eq, exp_neg_mul_sqSum, ← prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod
    fun i (t : ℝ) => t ^ l.count i * Real.exp (-(N / 2) * t ^ 2)]
  simp only [integral_pow_mul_exp hN, prod_mul_distrib, prod_pow_eq_pow_sum, gaussianWeight]
  rw [prod_const, card_univ, Fintype.card_fin,
    show ∑ i, l.count i = l.length from
      (sum_subset (subset_univ _) fun i _ hi => List.count_eq_zero.2 (by simpa using hi)).symm.trans
        (List.sum_toFinset_count_eq_length l)]
  push_cast
  rfl

theorem integrable_linearForm_pow (hN : 0 < N) (lam : Fin n → ℝ) (k : ℕ) :
    Integrable fun y : Fin n → ℝ => (∑ a, lam a * y a) ^ k * Real.exp (-(N / 2) * sqSum y) := by
  simp only [sum_pow', sum_mul]
  refine integrable_finsetSum _ fun f _ => ?_
  simp only [prod_mul_distrib, mul_assoc]
  refine Integrable.const_mul ?_ _
  simpa [← List.prod_ofFn, List.map_ofFn, Function.comp_def] using
    integrable_monomial_mul_exp hN (List.ofFn f)

/-- **The moments of a linear form.** -/
theorem integral_linearForm_pow (hN : 0 < N) (lam : Fin n → ℝ) (m : ℕ) :
    ∫ y : Fin n → ℝ, (∑ a, lam a * y a) ^ (2 * m) * Real.exp (-(N / 2) * sqSum y) =
      gaussianMoment (2 * m) * sqSum lam ^ m / N ^ m * Real.sqrt (2 * π / N) ^ n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rcases m with - | m
    · simpa [gaussianWeight, gaussianMoment, sqSum] using
        integral_monomial_mul_exp hN ([] : List (Fin 0))
    · simp [sqSum]
  set i₀ : Fin n := ⟨0, hn⟩
  set v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 lam
  set w : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ ‖v‖
  set Rf : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := (ℝ ∙ (v - w))ᗮ.reflection
  have hvw : Rf v = w := Submodule.reflection_sub (by simp [w])
  have hform : ∀ x : EuclideanSpace ℝ (Fin n), ∑ a, lam a * Rf x a = ‖v‖ * x i₀ := fun x => by
    have h : ∑ a, lam a * Rf x a = ⟪v, Rf x⟫ := by
      simp [v, PiLp.inner_apply, mul_comm]
    rw [h, ← Rf.inner_map_map, hvw, Submodule.reflection_reflection]
    simp [w, EuclideanSpace.inner_single_left]
  have key : ∫ y : Fin n → ℝ, (∑ a, lam a * y a) ^ (2 * m) * Real.exp (-(N / 2) * sqSum y) =
      ∫ y : Fin n → ℝ, ‖v‖ ^ (2 * m) *
        (((List.replicate (2 * m) i₀).map y).prod * Real.exp (-(N / 2) * sqSum y)) := by
    have hto := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
    rw [← hto.integral_comp', ← hto.integral_comp', ← Rf.measurePreserving.integral_comp
      Rf.toMeasurableEquiv.measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hsq : sqSum (Rf x).ofLp = sqSum x.ofLp := by
      have h := Rf.norm_map x
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Real.sqrt_inj (by positivity)
        (by positivity)] at h
      simpa [sqSum] using h
    simp only [MeasurableEquiv.coe_toLp_symm]
    rw [hsq, hform x, mul_pow, List.map_replicate, List.prod_replicate]
    ring
  rw [key, integral_const_mul, integral_monomial_mul_exp hN, List.length_replicate, gaussianWeight,
    prod_eq_single i₀ (fun i _ hi => by simp [List.count_replicate, hi.symm, gaussianMoment])
      (by simp), List.count_replicate_self, pow_mul ‖v‖, pow_mul (Real.sqrt (1 / N)),
    Real.sq_sqrt (by positivity), EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [v, sqSum]
  ring

theorem norm_complexForm_sq (p : Fin n → ℂ) (y : Fin n → ℝ) :
    ‖∑ a, p a * y a‖ ^ 2 = (∑ a, (p a).re * y a) ^ 2 + (∑ a, (p a).im * y a) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

theorem integrable_norm_complexForm_pow (hN : 0 < N) (p : Fin n → ℂ) (m : ℕ) :
    Integrable fun y : Fin n → ℝ =>
      ‖∑ a, p a * y a‖ ^ (2 * m) * Real.exp (-(N / 2) * sqSum y) := by
  simp only [pow_mul, norm_complexForm_sq]
  rcases m with - | m
  · simpa using integrable_linearForm_pow hN (0 : Fin n → ℝ) 0
  refine (((integrable_linearForm_pow hN (fun a => (p a).re) (2 * (m + 1))).add
    (integrable_linearForm_pow hN (fun a => (p a).im) (2 * (m + 1)))).const_mul
      (2 ^ m)).mono' (by fun_prop) (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, ← add_mul, ← mul_assoc, pow_mul, pow_mul]
  exact mul_le_mul_of_nonneg_right (add_pow_le (sq_nonneg _) (sq_nonneg _) (m + 1))
    (Real.exp_pos _).le

/-- **The moments of a complex linear form.** -/
theorem integral_norm_complexForm_pow_le (hN : 0 < N) (p : Fin n → ℂ) (m : ℕ) :
    ∫ y : Fin n → ℝ, ‖∑ a, p a * y a‖ ^ (2 * m) * Real.exp (-(N / 2) * sqSum y) ≤
      gaussianMoment (2 * m) * (∑ a, ‖p a‖ ^ 2) ^ m / N ^ m * Real.sqrt (2 * π / N) ^ n := by
  rcases m with - | m
  · have h := integral_linearForm_pow hN (0 : Fin n → ℝ) 0
    simp only [mul_zero, pow_zero] at h ⊢
    exact h.le
  set A := sqSum fun a => (p a).re
  set B := sqSum fun a => (p a).im
  have hA : 0 ≤ A := sqSum_nonneg _
  have hB : 0 ≤ B := sqSum_nonneg _
  have hsum : ∑ a, ‖p a‖ ^ 2 = A + B := by
    simp only [A, B, sqSum, Complex.sq_norm, Complex.normSq_apply, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by ring
  have hzero : ∀ q : Fin n → ℝ, ∀ y : Fin n → ℝ, sqSum q = 0 → ∑ a, q a * y a = 0 := fun q y h =>
    sum_eq_zero fun a _ => by
      have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (q i)).1 h a (mem_univ a)
      simp [pow_eq_zero_iff (two_ne_zero) |>.1 this]
  rw [hsum]
  rcases (add_nonneg hA hB).eq_or_lt with h | h
  · have hA0 : A = 0 := by linarith
    have hB0 : B = 0 := by linarith
    simp [pow_mul, norm_complexForm_sq, hzero _ _ hA0, hzero _ _ hB0, ← h]
  set iA := fun y : Fin n → ℝ =>
    (∑ a, (p a).re * y a) ^ (2 * (m + 1)) * Real.exp (-(N / 2) * sqSum y)
  set iB := fun y : Fin n → ℝ =>
    (∑ a, (p a).im * y a) ^ (2 * (m + 1)) * Real.exp (-(N / 2) * sqSum y)
  have hiA := (integrable_linearForm_pow hN (fun a => (p a).re) (2 * (m + 1))).const_mul
    ((A + B) ^ m * (A / A ^ (m + 1)))
  have hiB := (integrable_linearForm_pow hN (fun a => (p a).im) (2 * (m + 1))).const_mul
    ((A + B) ^ m * (B / B ^ (m + 1)))
  refine (integral_mono (integrable_norm_complexForm_pow hN p (m + 1)) (hiA.add hiB)
    fun y => ?_).trans ?_
  · simp only [Pi.add_apply, ← mul_assoc, ← add_mul, pow_mul, norm_complexForm_sq]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    set X := (∑ a, (p a).re * y a) ^ 2 with hX
    set Y := (∑ a, (p a).im * y a) ^ 2 with hY
    have hXA : A * (X / A) = X := by
      rcases eq_or_ne A 0 with hA0 | hA0
      · simp [hX, hzero _ y hA0, hA0]
      · field_simp
    have hYB : B * (Y / B) = Y := by
      rcases eq_or_ne B 0 with hB0 | hB0
      · simp [hY, hzero _ y hB0, hB0]
      · field_simp
    have hj := Real.pow_arith_mean_le_arith_mean_pow univ ![A / (A + B), B / (A + B)]
      ![X / A, Y / B] (by simp [Fin.forall_fin_two]; constructor <;> positivity)
      (by simp [Fin.sum_univ_two]; field_simp) (by simp [Fin.forall_fin_two]; constructor <;>
        positivity) (m + 1)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      div_mul_eq_mul_div, hXA, hYB, ← add_div] at hj
    rw [div_pow, div_le_div_iff₀ (by positivity) h] at hj
    refine le_of_mul_le_mul_right ?_ h
    refine hj.trans (le_of_eq ?_)
    rw [pow_succ (A + B), div_pow, div_pow]
    ring
  · rw [integral_add' hiA hiB, integral_const_mul, integral_const_mul,
      integral_linearForm_pow hN, integral_linearForm_pow hN]
    have e : ∀ C : ℝ, C / C ^ (m + 1) * C ^ (m + 1) = C := fun C => by
      rcases eq_or_ne C 0 with rfl | hC
      · simp
      · field_simp
    refine le_of_eq ?_
    linear_combination ((A + B) ^ m * ((gaussianMoment (2 * (m + 1)) : ℝ) / N ^ (m + 1) *
      Real.sqrt (2 * π / N) ^ n)) * (e A + e B)

/-- The integrand of the square of a cubic form. -/
theorem cubic_sq_eq (t : Fin n → Fin n → Fin n → ℝ) (y : Fin n → ℝ) :
    (∑ a, ∑ b, ∑ c, t a b c * y a * y b * y c) ^ 2 =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, t a b c * t d e f * ([a, b, c, d, e, f].map y).prod := by
  simp only [sq, sum_mul, mul_sum, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun d _ => sum_congr rfl fun e _ => sum_congr rfl fun f _ => by ring

theorem integrable_cubic_sq (hN : 0 < N) (t : Fin n → Fin n → Fin n → ℝ) :
    Integrable fun y : Fin n → ℝ =>
      (∑ a, ∑ b, ∑ c, t a b c * y a * y b * y c) ^ 2 * Real.exp (-(N / 2) * sqSum y) := by
  simp only [cubic_sq_eq, sum_mul, mul_assoc _ (List.prod _)]
  repeat' refine integrable_finsetSum _ fun _ _ => ?_
  exact (integrable_monomial_mul_exp hN _).const_mul _

/-- **The second moment of a cubic form.** -/
theorem integral_cubic_sq (hN : 0 < N) (t : Fin n → Fin n → Fin n → ℝ) :
    ∫ y : Fin n → ℝ,
        (∑ a, ∑ b, ∑ c, t a b c * y a * y b * y c) ^ 2 * Real.exp (-(N / 2) * sqSum y) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
        t a b c * t d e f * gaussianWeight [a, b, c, d, e, f]) / N ^ 3 *
          Real.sqrt (2 * π / N) ^ n := by
  have hpow : Real.sqrt (1 / N) ^ 6 = 1 / N ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt (by positivity), div_pow, one_pow]
  simp only [cubic_sq_eq, sum_mul, mul_assoc _ (List.prod _), sum_div]
  repeat' first
    | (rw [integral_finsetSum _ fun i _ => ?_]; refine sum_congr rfl fun i _ => ?_)
    | exact (integrable_monomial_mul_exp hN _).const_mul _
    | refine integrable_finsetSum _ fun _ _ => ?_
  rw [integral_const_mul, integral_monomial_mul_exp hN]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, hpow]
  ring

end VolumeConjecture.ModularityAux

end

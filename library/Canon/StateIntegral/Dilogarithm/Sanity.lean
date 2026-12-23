import Canon.StateIntegral.Dilogarithm
import Canon.Analysis.SpecialFunctions.Dilogarithm
import Canon.Analysis.SpecialFunctions.Dilogarithm.Core.Sanity
import Canon.Lemmas.KZAssociator.Values
import Canon.Lemmas.StateIntegral.Growth
import Canon.Lemmas.StateIntegral.PhiMeromorphic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests of Faddeev's, the cyclic and the Rogers dilogarithm

Symmetries, bounds and values: `Φ_b = Φ_{1/b}`, `|Φ_b| = 1` on the real line, the inversion
formula and the value at the origin, independence of the line of integration, the
continuation to a meromorphic function with its functional equation, the
functional equation of the `n`-th power of the cyclic dilogarithm and the reflection formula of
the Rogers dilogarithm.
-/

namespace StateIntegral.DilogarithmSanity

open Complex MeasureTheory Filter Topology ComplexConjugate

/-- For `b = 0`, outside the domain, the value is the default `1`. -/
theorem faddeevPhi_zero_left (z : ℂ) : faddeevPhi 0 z = 1 := by
  simp [faddeevPhi]

/-- The quantum dilogarithm depends only on `|b|`, as the integrand is even in `b`. -/
theorem faddeevPhi_abs (b : ℝ) (z : ℂ) : faddeevPhi |b| z = faddeevPhi b z := by
  simp only [faddeevPhi, abs_abs]

/-- So `Φ_{-b} = Φ_b`. -/
theorem faddeevPhi_neg (b : ℝ) (z : ℂ) : faddeevPhi (-b) z = faddeevPhi b z := by
  rw [← faddeevPhi_abs, abs_neg, faddeevPhi_abs]

/-- The quantum dilogarithm is symmetric in `b` and `1/b`. -/
theorem faddeevPhi_inv (b : ℝ) (z : ℂ) : faddeevPhi b⁻¹ z = faddeevPhi b z := by
  rcases eq_or_ne b 0 with rfl | hb
  · rw [inv_zero]
  · have h : 0 < |b| := abs_pos.2 hb
    rw [← faddeevPhi_abs b⁻¹, ← faddeevPhi_abs b, abs_inv]
    simp only [faddeevPhi_cases h, faddeevPhi_cases (inv_pos.2 h), phiUpper, phiLower, phiStep,
      phiLog_inv, inv_inv, min_comm |b|⁻¹ |b|, add_comm |b|⁻¹ |b|]

/-- For `b > 0` the quantum dilogarithm is meromorphic on the whole plane. With its values on the
strip this determines it, up to the values at poles. -/
theorem faddeevPhi_meromorphicAt {b : ℝ} (hb : 0 < b) (z : ℂ) :
    MeromorphicAt (faddeevPhi b) z :=
  StateIntegral.meromorphicAt_faddeevPhi hb z

/-- The functional equation holds on the whole plane. -/
theorem faddeevPhi_functional_equation {b : ℝ} (hb : 0 < b) {z : ℂ}
    (hz : 1 + exp (2 * Real.pi * (min b b⁻¹ : ℝ) * z) ≠ 0) :
    faddeevPhi b (z - (min b b⁻¹ : ℝ) / 2 * I) =
      (1 + exp (2 * Real.pi * (min b b⁻¹ : ℝ) * z)) *
        faddeevPhi b (z + (min b b⁻¹ : ℝ) / 2 * I) :=
  StateIntegral.faddeevPhi_sub_half hb hz

/-- On the line `Im z = 1`, outside the strip for `b = 1`, the function is the continuation. -/
theorem faddeevPhi_one_add_I (x : ℝ) :
    faddeevPhi 1 (x + I) = faddeevPhi 1 x / (1 - exp (2 * Real.pi * x)) := by
  rw [faddeevPhi_eq_phiUpper one_pos (n := 1) (by norm_num [phiStep]),
    faddeevPhi_eq_phiUpper one_pos (z := (x : ℂ)) (n := 0) (by norm_num [phiStep])]
  simp only [phiUpper, phiStep, inv_one, min_self, Finset.prod_range_one, Finset.prod_range_zero,
    Nat.cast_zero, Nat.cast_one, ofReal_one, mul_one, one_mul, zero_mul, sub_zero, zero_add,
    div_one, add_sub_cancel_right]
  rw [show 2 * (Real.pi : ℂ) * ((x : ℂ) + I - 1 / 2 * I) =
    2 * Real.pi * x + Real.pi * I by ring, exp_add, exp_pi_mul_I, mul_neg_one, ← sub_eq_add_neg]

/-- On the line `Im z = -1`, outside the strip for `b = 1`, the function is the continuation. -/
theorem faddeevPhi_one_sub_I (x : ℝ) :
    faddeevPhi 1 (x - I) = faddeevPhi 1 x * (1 - exp (2 * Real.pi * x)) := by
  rw [faddeevPhi_eq_phiLower one_pos (n := 1) (by norm_num [phiStep]),
    faddeevPhi_eq_phiLower one_pos (z := (x : ℂ)) (n := 0) (by norm_num [phiStep])]
  simp only [phiLower, phiStep, inv_one, min_self, Finset.prod_range_one, Finset.prod_range_zero,
    Nat.cast_zero, Nat.cast_one, ofReal_one, mul_one, one_mul, zero_mul, add_zero, zero_add,
    sub_add_cancel]
  rw [show 2 * (Real.pi : ℂ) * ((x : ℂ) - I + 1 / 2 * I) =
    2 * Real.pi * x + -(Real.pi * I) by ring, exp_add, exp_neg, exp_pi_mul_I, inv_neg, inv_one,
    mul_neg_one, ← sub_eq_add_neg]

/-- At the first zero `-i` the value is `0`, and so is the default at the first pole `i`. -/
theorem faddeevPhi_one_neg_I : faddeevPhi 1 (-I) = 0 ∧ faddeevPhi 1 I = 0 := by
  refine ⟨?_, ?_⟩
  · simpa using faddeevPhi_one_sub_I 0
  · simpa using faddeevPhi_one_add_I 0

/-- The point `23i/12` above the strip for `b = 2/3` is neither a zero nor a pole. -/
theorem faddeevPhi_two_thirds_ne_zero : faddeevPhi (2 / 3) (((23 / 12 : ℝ) : ℂ) * I) ≠ 0 := by
  have hs : phiStep (2 / 3) = 2 / 3 := by norm_num [phiStep]
  rw [faddeevPhi_eq_phiUpper (by norm_num) (n := 2) (by rw [hs]; norm_num [abs_lt]), phiUpper, hs]
  refine div_ne_zero (exp_ne_zero _) (Finset.prod_ne_zero_iff.2 fun j hj h => ?_)
  have h1 : exp (2 * (Real.pi : ℂ) * ((2 / 3 : ℝ) : ℂ) *
      (((23 / 12 : ℝ) : ℂ) * I - ((j : ℂ) + 1 / 2) * ((2 / 3 : ℝ) : ℂ) * I)) =
      exp (Real.pi * I) := by
    rw [exp_pi_mul_I]; linear_combination h
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 h1
  have hk' := congrArg Complex.im hk
  norm_num at hk'
  have e : (19 / 9 - 8 / 9 * j : ℝ) = 1 + 2 * k :=
    mul_left_cancel₀ Real.pi_ne_zero (by linear_combination hk')
  have e' : (10 : ℝ) = 8 * j + 18 * k := by linarith
  have e'' : (10 : ℤ) = 8 * j + 18 * k := by exact_mod_cast e'
  rw [Finset.mem_range] at hj
  omega

/-- The integrand of the quantum dilogarithm on its line, for `b = 1` at a real point. -/
theorem integrand_one (x t : ℝ) :
    exp (-2 * I * x * (t + (Real.pi * min (1 : ℝ) (1 : ℝ)⁻¹ / 2 : ℝ) * I)) /
        (4 * sinh ((1 : ℝ) * (t + (Real.pi * min (1 : ℝ) (1 : ℝ)⁻¹ / 2 : ℝ) * I)) *
          sinh ((t + (Real.pi * min (1 : ℝ) (1 : ℝ)⁻¹ / 2 : ℝ) * I) / (1 : ℝ)) *
          (t + (Real.pi * min (1 : ℝ) (1 : ℝ)⁻¹ / 2 : ℝ) * I)) =
      exp (-2 * I * x * (t + (Real.pi / 2 : ℝ) * I)) /
        (-4 * (Real.cosh t : ℂ) ^ 2 * (t + (Real.pi / 2 : ℝ) * I)) := by
  have hs : sinh ((t : ℂ) + (Real.pi / 2 : ℝ) * I) = I * (Real.cosh t : ℂ) := by
    rw [sinh_add, sinh_mul_I, cosh_mul_I, ofReal_div, ofReal_ofNat, cos_pi_div_two,
      sin_pi_div_two, ofReal_cosh]
    ring
  simp only [inv_one, min_self, mul_one, ofReal_one, one_mul, div_one]
  rw [hs]
  congr 1
  linear_combination 4 * (Real.cosh t : ℂ) ^ 2 * (t + (Real.pi / 2 : ℝ) * I) * I_sq

/-- The integrand for `b = 1` at a real point is bounded by `exp (π x) / (2π (1 + t²))`. -/
theorem norm_integrand_one_le (x t : ℝ) :
    ‖exp (-2 * I * x * (t + (Real.pi / 2 : ℝ) * I)) /
        (-4 * (Real.cosh t : ℂ) ^ 2 * (t + (Real.pi / 2 : ℝ) * I))‖ ≤
      Real.exp (Real.pi * x) / (2 * Real.pi) * (1 + t ^ 2)⁻¹ := by
  have hw : Real.pi / 2 ≤ ‖(t : ℂ) + (Real.pi / 2 : ℝ) * I‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simpa using le_abs_self (Real.pi / 2)
  have hc : 1 + t ^ 2 ≤ Real.cosh t ^ 2 := by
    rw [Real.cosh_sq]
    have : |t| ≤ |Real.sinh t| := by
      rw [Real.abs_sinh]
      exact Real.self_le_sinh_iff.2 (abs_nonneg t)
    nlinarith [sq_abs t, sq_abs (Real.sinh t), abs_nonneg t]
  have h1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rw [norm_div, norm_exp, norm_mul, norm_mul, norm_pow, norm_real, norm_neg]
  simp only [RCLike.norm_ofNat, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos t)]
  have hre : (-2 * I * (x : ℂ) * (t + (Real.pi / 2 : ℝ) * I)).re = Real.pi * x := by
    simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [hre]
  calc Real.exp (Real.pi * x) / (4 * Real.cosh t ^ 2 * ‖(t : ℂ) + (Real.pi / 2 : ℝ) * I‖)
      ≤ Real.exp (Real.pi * x) / (2 * Real.pi * (1 + t ^ 2)) := by
        refine div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) ?_
        nlinarith [Real.pi_pos, mul_le_mul hc hw (by positivity) (sq_nonneg _)]
    _ = Real.exp (Real.pi * x) / (2 * Real.pi) * (1 + t ^ 2)⁻¹ := by field_simp

/-- `Φ_b(0) = exp (π i (b² + b⁻²) / 24)`; at `b = 1` this is `exp (π i / 12)`. -/
theorem faddeevPhi_origin {b : ℝ} (hb : 0 < b) :
    faddeevPhi b 0 = exp (Real.pi * I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 24) ∧
      faddeevPhi 1 0 = exp (((Real.pi / 12 : ℝ) : ℂ) * I) := by
  refine ⟨StateIntegral.faddeevPhi_zero hb, ?_⟩
  rw [StateIntegral.faddeevPhi_zero one_pos]
  push_cast
  ring_nf

/-- The inversion formula `Φ_b(z) Φ_b(-z) = Φ_b(0)² exp (π i z²)` on the strip. -/
theorem faddeevPhi_inversion {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : |z.im| < (b + b⁻¹) / 2) :
    faddeevPhi b z * faddeevPhi b (-z) = faddeevPhi b 0 ^ 2 * exp (Real.pi * I * z ^ 2) :=
  StateIntegral.faddeevPhi_mul_neg' hb hz

/-- The value of `Φ_b` does not depend on the line between the origin and the next pole. -/
theorem faddeevPhi_eq_line {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : |z.im| < (b + b⁻¹) / 2) {c : ℝ}
    (hc : 0 < c) (hc' : c < Real.pi * min b b⁻¹) :
    faddeevPhi b z = exp (∫ t : ℝ, exp (-2 * I * z * (t + c * I)) /
      (4 * sinh (b * (t + c * I)) * sinh ((t + c * I) / b) * (t + c * I))) := by
  refine StateIntegral.faddeevPhi_eq_of_height hb ⟨hc.ne', ?_, ?_⟩ hc hz <;> rw [abs_of_pos hc]
  · calc c * b < Real.pi * b⁻¹ * b :=
          mul_lt_mul_of_pos_right (hc'.trans_le
            (mul_le_mul_of_nonneg_left (min_le_right _ _) Real.pi_pos.le)) hb
      _ = Real.pi := by field_simp
  · rw [div_lt_iff₀ hb]
    exact hc'.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) Real.pi_pos.le)

/-- Complex conjugation inverts `Φ_b`. -/
theorem faddeevPhi_conj (b : ℝ) (z : ℂ) :
    faddeevPhi b (conj z) = (conj (faddeevPhi b z))⁻¹ := by
  rcases eq_or_ne b 0 with rfl | hb
  · rw [faddeevPhi_zero_left, faddeevPhi_zero_left, map_one, inv_one]
  rw [← faddeevPhi_abs b, ← faddeevPhi_abs b z]
  replace hb : 0 < |b| := abs_pos.2 hb
  generalize |b| = b at hb
  have hs : ∀ u : ℂ, exp (phiLog b (conj u)) = (conj (exp (phiLog b u)))⁻¹ := fun u => by
    rw [← exp_conj, ← exp_neg]
    congr 1
    simp only [phiLog, phiKernel]
    rw [← integral_conj, ← integral_neg]
    refine Eq.trans ?_ (integral_neg_eq_self _ volume)
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [map_div₀, map_mul, ← exp_conj, ← sinh_conj, map_add, conj_I, conj_ofReal,
      map_neg, map_ofNat, ofReal_neg, ← neg_div]
    set c : ℝ := Real.pi * min b b⁻¹ / 2
    rw [show (-(t : ℂ)) + c * -I = -((t : ℂ) + c * I) by ring]
    simp only [mul_neg, neg_mul, neg_div, sinh_neg, div_neg, neg_neg]
  have hu : ∀ n u, phiLower b n (conj u) = (conj (phiUpper b n u))⁻¹ := fun n u => by
    rw [phiLower, phiUpper, map_div₀, inv_div,
      show conj u + (n : ℂ) * phiStep b * I = conj (u - n * phiStep b * I) by simp, hs,
      ← div_eq_inv_mul, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [map_sub, map_mul, ← exp_conj, map_ofNat]
  rcases le_total 0 z.im with h | h
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, |z.im - n * phiStep b| < (b + b⁻¹) / 2 :=
      ⟨_, by simpa [abs_of_nonneg h] using abs_sub_floor_mul_lt hb z.im⟩
    rw [faddeevPhi_eq_phiUpper hb hn, faddeevPhi_eq_phiLower hb (n := n)
      (by rwa [conj_im, ← abs_neg, neg_add, neg_neg, ← sub_eq_add_neg]), hu]
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, |z.im + n * phiStep b| < (b + b⁻¹) / 2 :=
      ⟨_, by simpa [abs_of_nonpos h, ← abs_neg (z.im + _), add_comm, sub_eq_add_neg] using
        abs_sub_floor_mul_lt hb z.im⟩
    have h' : |(conj z).im - n * phiStep b| < (b + b⁻¹) / 2 := by
      rwa [conj_im, ← abs_neg, neg_sub, sub_neg_eq_add, add_comm]
    rw [faddeevPhi_eq_phiUpper hb h', faddeevPhi_eq_phiLower hb hn]
    have e := hu n (conj z)
    rw [conj_conj] at e
    rw [e, map_inv₀, conj_conj, inv_inv]

/-- The integrand for `b = 1` at the point `iy`. -/
theorem integrand_one_mul_I (y t : ℝ) :
    exp (-2 * I * (y * I) * (t + (Real.pi / 2 : ℝ) * I)) /
        (4 * sinh ((1 : ℝ) * (t + (Real.pi / 2 : ℝ) * I)) *
          sinh ((t + (Real.pi / 2 : ℝ) * I) / (1 : ℝ)) * (t + (Real.pi / 2 : ℝ) * I)) =
      ((-Real.exp (2 * y * t) / (4 * Real.cosh t ^ 2 * (t ^ 2 + (Real.pi / 2) ^ 2)) : ℝ) : ℂ) *
        (exp ((Real.pi * y : ℝ) * I) * (t - (Real.pi / 2 : ℝ) * I)) := by
  have hs : sinh ((t : ℂ) + (Real.pi / 2 : ℝ) * I) = I * (Real.cosh t : ℂ) := by
    rw [sinh_add, sinh_mul_I, cosh_mul_I, ofReal_div, ofReal_ofNat, cos_pi_div_two,
      sin_pi_div_two, ofReal_cosh]
    ring
  have hw : (t : ℂ) + (Real.pi / 2 : ℝ) * I ≠ 0 := fun h => by
    simpa [Real.pi_ne_zero] using congrArg Complex.im h
  have hc : (Real.cosh t : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.cosh_pos t).ne'
  have hd : ((t : ℂ) ^ 2 + ((Real.pi / 2 : ℝ) : ℂ) ^ 2) ≠ 0 := by
    rw [← ofReal_pow, ← ofReal_pow, ← ofReal_add]
    exact ofReal_ne_zero.2 (by positivity)
  simp only [ofReal_one, one_mul, div_one]
  rw [hs, show -2 * I * (y * I) * (t + (Real.pi / 2 : ℝ) * I) =
      ((2 * y * t : ℝ) : ℂ) + (Real.pi * y : ℝ) * I by push_cast; ring_nf; simp [I_sq]; ring,
    exp_add, ← ofReal_exp]
  push_cast at *
  set q : ℂ := (Real.pi : ℂ) / 2
  have hwi : ((t : ℂ) + q * I)⁻¹ = (t - q * I) / ((t : ℂ) ^ 2 + q ^ 2) := by
    rw [eq_div_iff hd, inv_mul_eq_iff_eq_mul₀ hw]
    linear_combination q ^ 2 * I_sq
  rw [← div_div, div_eq_mul_inv _ ((t : ℂ) + q * I), hwi]
  field_simp
  ring_nf
  simp [I_sq]
  ring

/-- The bound of the integrand for `b = 1` at `iy` with `0 ≤ y`. -/
theorem norm_integrand_one_mul_I_le {y : ℝ} (hy : 0 ≤ y) (t : ℝ) :
    ‖((-Real.exp (2 * y * t) / (4 * Real.cosh t ^ 2 * (t ^ 2 + (Real.pi / 2) ^ 2)) : ℝ) : ℂ) *
        (exp ((Real.pi * y : ℝ) * I) * (t - (Real.pi / 2 : ℝ) * I))‖ ≤
      2 / Real.pi * Real.exp (-((2 - 2 * y) * |t|)) := by
  have hq : ‖(t : ℂ) - (Real.pi / 2 : ℝ) * I‖ ^ 2 = t ^ 2 + (Real.pi / 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hp : Real.pi / 2 ≤ ‖(t : ℂ) - (Real.pi / 2 : ℝ) * I‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simpa using le_abs_self (Real.pi / 2)
  have hc : Real.exp (2 * |t|) ≤ 4 * Real.cosh t ^ 2 := by
    rw [← Real.cosh_abs t, Real.cosh_eq, two_mul |t|, Real.exp_add]
    nlinarith [Real.exp_pos |t|, Real.exp_pos (-|t|)]
  rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_real, Real.norm_eq_abs, neg_div,
    abs_neg, abs_div, Real.abs_exp, abs_of_pos (by positivity), ← hq]
  calc Real.exp (2 * y * t) / (4 * Real.cosh t ^ 2 * ‖(t : ℂ) - (Real.pi / 2 : ℝ) * I‖ ^ 2) *
        ‖(t : ℂ) - (Real.pi / 2 : ℝ) * I‖
      = Real.exp (2 * y * t) / (4 * Real.cosh t ^ 2 * ‖(t : ℂ) - (Real.pi / 2 : ℝ) * I‖) := by
        have : 0 < ‖(t : ℂ) - (Real.pi / 2 : ℝ) * I‖ := lt_of_lt_of_le (by positivity) hp
        field_simp
    _ ≤ Real.exp (2 * y * |t|) / (Real.exp (2 * |t|) * (Real.pi / 2)) := by
        gcongr
        exact le_abs_self t
    _ = _ := by
        rw [show -((2 - 2 * y) * |t|) = 2 * y * |t| - 2 * |t| by ring, Real.exp_sub]
        field_simp

/-- `Φ_1(i/2)` lies inside the unit circle. -/
theorem norm_faddeevPhi_one_half : ‖faddeevPhi 1 (((1 / 2 : ℝ) : ℂ) * I)‖ < 1 := by
  have hint : Integrable fun t : ℝ =>
      ((-Real.exp (2 * (1 / 2) * t) /
         (4 * Real.cosh t ^ 2 * (t ^ 2 + (Real.pi / 2) ^ 2)) : ℝ) : ℂ) *
        (exp ((Real.pi * (1 / 2) : ℝ) * I) * (t - (Real.pi / 2 : ℝ) * I)) := by
    refine ((StateIntegral.integrable_exp_neg_mul_abs one_pos).const_mul (2 / Real.pi)).mono'
      (Continuous.aestronglyMeasurable (Continuous.mul (continuous_ofReal.comp
        (Continuous.div (by fun_prop) (by fun_prop) fun t => by positivity)) (by fun_prop)))
      (.of_forall fun t => ?_)
    rw [show -(1 : ℝ) * |t| = -((2 - 2 * (1 / 2)) * |t|) by ring]
    exact norm_integrand_one_mul_I_le (by norm_num) t
  rw [faddeevPhi, if_pos ⟨by norm_num, by norm_num⟩, norm_exp, Real.exp_lt_one_iff]
  simp only [abs_one, inv_one, min_self, mul_one, integrand_one_mul_I]
  rw [show ∀ F : ℝ → ℂ, (∫ t, F t).re = RCLike.re (∫ t, F t) from fun _ => rfl,
    ← integral_re hint, ← neg_pos, ← integral_neg]
  have hpos : ∀ t : ℝ, 0 < -RCLike.re
      (((-Real.exp (2 * (1 / 2) * t) /
          (4 * Real.cosh t ^ 2 * (t ^ 2 + (Real.pi / 2) ^ 2)) : ℝ) : ℂ) *
        (exp ((Real.pi * (1 / 2) : ℝ) * I) * (t - (Real.pi / 2 : ℝ) * I))) := fun t => by
    rw [RCLike.re_to_complex, Complex.re_ofReal_mul, neg_div, neg_mul, neg_neg]
    refine mul_pos (by positivity) ?_
    rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, ofReal_div, ofReal_ofNat,
      exp_pi_div_two_mul_I]
    simp [Real.pi_pos]
  rw [integral_pos_iff_support_of_nonneg (fun t => (hpos t).le) hint.re.neg]
  rw [show Function.support (fun t => _) = Set.univ from
    Set.eq_univ_of_forall fun t => (hpos t).ne']
  simp

/-- `Φ_1(3i/4)` is not `1`: the point lies in the strip, beyond two thirds of its half width. -/
theorem faddeevPhi_one_three_quarters : faddeevPhi 1 (((3 / 4 : ℝ) : ℂ) * I) ≠ 1 := by
  set g : ℝ → ℂ := fun t =>
    ((-Real.exp (2 * (3 / 4) * t) / (4 * Real.cosh t ^ 2 * (t ^ 2 + (Real.pi / 2) ^ 2)) : ℝ) : ℂ) *
      (exp ((Real.pi * (3 / 4) : ℝ) * I) * (t - (Real.pi / 2 : ℝ) * I)) with hg
  have hbd : ∀ t, ‖g t‖ ≤ 2 / Real.pi * Real.exp (-(1 / 2 * |t|)) := fun t => by
    refine (norm_integrand_one_mul_I_le (by norm_num) t).trans_eq ?_
    norm_num
  have hbi : Integrable fun t : ℝ => 2 / Real.pi * Real.exp (-(1 / 2 * |t|)) := by
    refine Integrable.const_mul ?_ _
    simpa only [neg_mul] using StateIntegral.integrable_exp_neg_mul_abs
      (show (0 : ℝ) < 1 / 2 by norm_num)
  have hint : Integrable g := hbi.mono'
    (Continuous.aestronglyMeasurable (Continuous.mul (continuous_ofReal.comp
      (Continuous.div (by fun_prop) (by fun_prop) fun t => by positivity)) (by fun_prop)))
    (.of_forall hbd)
  have him : (∫ t, g t).im = ∫ t, (g t).im := (integral_im hint).symm
  have hlow : -(2 * Real.pi) < (∫ t, g t).im := by
    have hexp : ∫ t : ℝ, Real.exp (-(1 / 2 * |t|)) = 4 := by
      rw [integral_comp_abs (f := fun x : ℝ => Real.exp (-(1 / 2 * x)))]
      simp only [← neg_mul]
      rw [integral_exp_mul_Ioi (by norm_num) 0]
      norm_num
    have h := norm_integral_le_of_norm_le hbi (.of_forall hbd)
    rw [integral_const_mul, hexp] at h
    have h8 : 2 / Real.pi * 4 < 2 * Real.pi := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ Real.pi_pos]
      nlinarith [Real.pi_gt_three]
    linarith [(abs_le.1 (Complex.abs_im_le_norm (∫ t, g t))).1]
  have hneg : (∫ t, g t).im < 0 := by
    have hi : Integrable fun t => (g t).im := hint.im
    have hi' : Integrable fun t => (g (-t)).im := hi.comp_neg
    have hpos : ∀ t, 0 < -((g t).im + (g (-t)).im) := fun t => by
      have hs : 0 < Real.sin (Real.pi * (3 / 4)) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
      have hc : Real.cos (Real.pi * (3 / 4)) < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      simp only [hg, Complex.mul_im, exp_ofReal_mul_I_re,
        exp_ofReal_mul_I_im, sub_re, sub_im, ofReal_re, ofReal_im, Complex.mul_re, I_re, I_im,
        Real.cosh_neg, even_two.neg_pow, mul_neg]
      have hst : 0 ≤ t * (Real.exp (2 * (3 / 4) * t) - Real.exp (-(2 * (3 / 4) * t))) := by
        rcases le_total 0 t with h | h
        · exact mul_nonneg h (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith)))
        · exact mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.2 (Real.exp_le_exp.2 (by linarith)))
      have hD : (0 : ℝ) < 4 * Real.cosh t ^ 2 * (t ^ 2 + (Real.pi / 2) ^ 2) := by positivity
      set E := Real.exp (2 * (3 / 4) * t)
      set E' := Real.exp (-(2 * (3 / 4) * t))
      have hEE : 0 < E + E' := by positivity
      have key : 0 < Real.sin (Real.pi * (3 / 4)) * (t * (E - E')) +
          Real.pi / 2 * -Real.cos (Real.pi * (3 / 4)) * (E + E') :=
        add_pos_of_nonneg_of_pos (mul_nonneg hs.le hst)
          (mul_pos (mul_pos (by positivity) (neg_pos.2 hc)) hEE)
      refine (div_pos key hD).trans_eq ?_
      field_simp
      ring
    have h2 : 0 < ∫ t, -((g t).im + (g (-t)).im) := by
      rw [integral_pos_iff_support_of_nonneg (fun t => (hpos t).le) (hi.add hi').neg]
      rw [show Function.support (fun t => _) = Set.univ from
        Set.eq_univ_of_forall fun t => (hpos t).ne']
      simp
    rw [integral_neg, integral_add hi hi', integral_neg_eq_self (fun t => (g t).im)] at h2
    linarith
  rw [faddeevPhi, if_pos ⟨by norm_num, by norm_num⟩]
  simp only [abs_one, inv_one, min_self, mul_one, integrand_one_mul_I]
  intro h
  obtain ⟨k, hk⟩ := exp_eq_one_iff.1 h
  have hk' : (∫ t, g t).im = k * (2 * Real.pi) := by
    rw [show (∫ t, g t) = k * (2 * Real.pi * I) from hk]
    simp
  rw [hk'] at hlow hneg
  have a : (-1 : ℤ) < k := by
    exact_mod_cast (show (-1 : ℝ) < k by nlinarith [Real.pi_pos])
  have b : k < 0 := by
    exact_mod_cast (show (k : ℝ) < 0 by nlinarith [Real.pi_pos])
  omega

/-- `Φ_b` has modulus `1` on the real line. -/
theorem norm_faddeevPhi_ofReal (b x : ℝ) : ‖faddeevPhi b x‖ = 1 := by
  have h := congrArg norm (faddeevPhi_conj b x)
  rw [conj_ofReal, norm_inv, norm_conj] at h
  have h0 : faddeevPhi b x ≠ 0 := by
    rcases eq_or_ne b 0 with rfl | hb
    · rw [faddeevPhi_zero_left]
      exact one_ne_zero
    · rw [← faddeevPhi_abs]
      exact StateIntegral.faddeevPhi_ne_zero (abs_pos.2 hb) (by simp; positivity)
  have := norm_pos_iff.2 h0
  field_simp at h
  nlinarith

/-- `Φ_1(0)` is not the default `1`. -/
theorem faddeevPhi_one_zero_ne : faddeevPhi 1 0 ≠ 1 := by
  rw [(faddeevPhi_origin one_pos).2]
  intro h
  have hi := congrArg Complex.im h
  rw [exp_ofReal_mul_I_im, one_im] at hi
  exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne' hi

/-- `Φ_1(x) → 1` as `x → -∞` along the real line. -/
theorem tendsto_faddeevPhi_one_atBot :
    Tendsto (fun x : ℝ => faddeevPhi 1 x) atBot (𝓝 1) := by
  have hF : ∀ x : ℝ, ‖∫ t : ℝ, exp (-2 * I * x * (t + (Real.pi / 2 : ℝ) * I)) /
      (-4 * (Real.cosh t : ℂ) ^ 2 * (t + (Real.pi / 2 : ℝ) * I))‖ ≤
      Real.exp (x * Real.pi) * (1 / 2) := fun x => by
    refine (norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
      (.of_forall (norm_integrand_one_le x))).trans_eq ?_
    rw [integral_const_mul, integral_univ_inv_one_add_sq]
    field_simp
  have hlim := squeeze_zero_norm hF (by
    simpa only [zero_mul, Function.comp_def, id] using
      (Real.tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const Real.pi_pos)).mul_const (1 / 2 : ℝ))
  have h := (continuous_exp.tendsto 0).comp hlim
  rw [exp_zero] at h
  refine h.congr fun x => ?_
  simp only [Function.comp_apply]
  rw [faddeevPhi, if_pos ⟨by norm_num, by norm_num⟩]
  simp only [abs_one]
  exact congrArg exp (integral_congr_ae (.of_forall fun t => (integrand_one x t).symm))

/-- In Kashaev's variables `Φ_b(z)` is `S_γ(p)` at `γ = π / b²`, `p = -2πiz / b`. -/
theorem faddeevPhi_eq_faddeevDilog {b : ℝ} (hb : 0 < b) {z : ℂ}
    (hz : |z.im| < (b + b⁻¹) / 2) :
    faddeevPhi b z = faddeevDilog (Real.pi / b ^ 2) (-2 * Real.pi * I * z / b) := by
  rw [StateIntegral.faddeevPhi_eq hb hz, faddeevDilog]
  simp only [StateIntegral.phiKernel]
  congr 1
  set c : ℝ := Real.pi * min b b⁻¹ / 2
  set F : ℝ → ℂ := fun t => exp (-2 * I * z * (t + c * I)) /
    (4 * sinh (b * (t + c * I)) * sinh ((t + c * I) / b) * (t + c * I))
  have hp : (0 : ℝ) < Real.pi / b := by positivity
  have hcomp : ∀ t : ℝ, exp (-2 * Real.pi * I * z / b *
        (t + ((min 1 (Real.pi / (Real.pi / b ^ 2)) / 2 : ℝ) : ℂ) * I)) /
      ((t + ((min 1 (Real.pi / (Real.pi / b ^ 2)) / 2 : ℝ) : ℂ) * I) *
        sinh (Real.pi * (t + ((min 1 (Real.pi / (Real.pi / b ^ 2)) / 2 : ℝ) : ℂ) * I)) *
        sinh ((Real.pi / b ^ 2 : ℝ) *
          (t + ((min 1 (Real.pi / (Real.pi / b ^ 2)) / 2 : ℝ) : ℂ) * I))) =
      4 * ((Real.pi / b : ℝ) : ℂ) * F (Real.pi / b * t) := by
    intro t
    have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have hb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
    set d : ℝ := min 1 (Real.pi / (Real.pi / b ^ 2)) / 2
    have hd : c = Real.pi / b * d := by
      have h1 : Real.pi / (Real.pi / b ^ 2) = b ^ 2 := by field_simp
      simp only [c, d, h1]
      rcases le_total b 1 with h | h
      · rw [min_eq_left (h.trans ((one_le_inv₀ hb).2 h)), min_eq_right (by nlinarith)]
        field_simp
      · rw [min_eq_right ((inv_le_one_of_one_le₀ h).trans h), min_eq_left (by nlinarith)]
        field_simp
    set u : ℂ := (t : ℂ) + d * I
    have hw : ((Real.pi / b * t : ℝ) : ℂ) + c * I = Real.pi / b * u := by
      rw [hd]; push_cast; ring
    simp only [F, hw]
    rw [show (b : ℂ) * (Real.pi / b * u) = Real.pi * u by field_simp,
      show (Real.pi : ℂ) / b * u / b = ((Real.pi / b ^ 2 : ℝ) : ℂ) * u by push_cast; field_simp,
      show -2 * I * z * (Real.pi / b * u) = -2 * Real.pi * I * z / b * u by field_simp,
      mul_div_assoc']
    push_cast
    field_simp
  rw [integral_congr_ae (.of_forall hcomp), integral_const_mul,
    Measure.integral_comp_mul_left F, abs_of_pos (inv_pos.2 hp), Complex.real_smul]
  push_cast
  field_simp
  rw [mul_div_cancel_right₀ _ (ofReal_ne_zero.2 hb.ne')]

/-- The cyclic dilogarithm of order `1` is `1`. -/
theorem cyclicDilog_one (x q : ℂ) : cyclicDilog 1 x q = 1 := by
  simp [cyclicDilog]

/-- At `x = 0` the cyclic dilogarithm is `1`. -/
theorem cyclicDilog_zero (n : ℕ) (q : ℂ) : cyclicDilog n 0 q = 1 := by
  simp [cyclicDilog]

/-- The value of order `2` at `x = 3`, `q = -1` is `2`. -/
theorem cyclicDilog_two : cyclicDilog 2 3 (-1) = 2 := by
  rw [cyclicDilog, show Finset.Ico 1 2 = {1} from rfl, Finset.prod_singleton]
  have h : (2 : ℂ) ^ (2 : ℕ) = 4 := by norm_num
  norm_num
  rw [← h, ← cpow_natCast, ← cpow_mul] <;> norm_num [Complex.log_im, Real.pi_pos, Real.pi_nonneg]

/-- The `n`-th power is the polynomial `∏ (1 - q ^ k x) ^ k`. -/
theorem cyclicDilog_pow (n : ℕ) (hn : 0 < n) (x q : ℂ) :
    cyclicDilog n x q ^ n = ∏ k ∈ Finset.Ico 1 n, (1 - q ^ k * x) ^ k := by
  rw [cyclicDilog, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← cpow_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast hn.ne'), cpow_natCast]

/-- Shifting the index in `∏ (f k) ^ k`. -/
theorem prod_pow_shift (f : ℕ → ℂ) (n : ℕ) :
    (∏ k ∈ Finset.range n, f (k + 1) ^ k) * ∏ k ∈ Finset.range n, f (k + 1) =
      (∏ k ∈ Finset.range n, f k ^ k) * f n ^ n := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_range_succ (fun k => f k ^ k),
    Finset.prod_range_succ' (fun k => f k ^ k), pow_zero, mul_one]
  exact Finset.prod_congr rfl fun k _ => (pow_succ _ _).symm

/-- The functional equation of the `n`-th power: `D(ζx)ⁿ (1 - xⁿ) = D(x)ⁿ (1 - x)ⁿ`. -/
theorem cyclicDilog_functional_equation {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (x : ℂ) :
    cyclicDilog n (ζ * x) ζ ^ n * (1 - x ^ n) = cyclicDilog n x ζ ^ n * (1 - x) ^ n := by
  have hico : ∀ g : ℕ → ℂ, ∏ k ∈ Finset.Ico 1 n, g k ^ k = ∏ k ∈ Finset.range n, g k ^ k :=
    fun g => by
      rw [Finset.range_eq_Ico, Finset.prod_eq_prod_Ico_succ_bot hn]
      simp
  have hgen : ∀ y : ℂ, ∏ k ∈ Finset.range n, (1 - ζ ^ k * y) = 1 - y ^ n := fun y => by
    have himg : Polynomial.nthRootsFinset n (1 : ℂ) = (Finset.range n).image (ζ ^ ·) := by
      ext w
      simp only [Polynomial.mem_nthRootsFinset hn, Finset.mem_image, Finset.mem_range]
      have : NeZero n := ⟨hn.ne'⟩
      refine ⟨fun h => hζ.eq_pow_of_pow_eq_one h, ?_⟩
      rintro ⟨i, _, rfl⟩
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [← one_pow (M := ℂ) n, hζ.pow_sub_pow_eq_prod_sub_mul 1 y hn, himg,
      Finset.prod_image hζ.injOn_pow]
    simp only [one_pow]
  set f : ℕ → ℂ := fun k => 1 - ζ ^ k * x
  have hper : f n = f 0 := by simp [f, hζ.pow_eq_one]
  have hprod : ∏ k ∈ Finset.range n, f (k + 1) = 1 - x ^ n := by
    rw [show (1 : ℂ) - x ^ n = 1 - (ζ * x) ^ n by rw [mul_pow, hζ.pow_eq_one, one_mul], ← hgen]
    exact Finset.prod_congr rfl fun k _ => by simp only [f, pow_succ]; ring
  rw [cyclicDilog_pow n hn, cyclicDilog_pow n hn, hico, hico]
  rw [show (1 - x) = f n by rw [hper]; simp [f], ← prod_pow_shift f n, hprod]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [f, pow_succ]
  ring

/-- With the last factor the variant is `(1 - x qⁿ) D_n`. -/
theorem cyclicDilogFull_eq (n : ℕ) (hn : 0 < n) (x q : ℂ) :
    cyclicDilogFull n x q = (1 - x * q ^ n) * cyclicDilog n x q := by
  rw [cyclicDilogFull, cyclicDilog, ← Finset.Ico_insert_right hn, Finset.prod_insert (by simp),
    div_self (by exact_mod_cast hn.ne'), cpow_one]
  congr 1
  exact Finset.prod_congr rfl fun k _ => by rw [mul_comm x]

/-- For `n = 1` the variant is `1 - xq`. -/
theorem cyclicDilogFull_one (x q : ℂ) : cyclicDilogFull 1 x q = 1 - x * q := by
  simp [cyclicDilogFull]

/-- The value of the variant of order `2` at `x = 3`, `q = -1` is `-4`. -/
theorem cyclicDilogFull_two : cyclicDilogFull 2 3 (-1) = -4 := by
  rw [cyclicDilogFull_eq 2 two_pos, cyclicDilog_two]
  norm_num

/-- The powers are taken factor by factor: at order `3`, `x = 1 - i` and `q = 1` the value is
`i ^ (1/3) i ^ (2/3) = i`, not the principal cube root of `i ^ 3`. -/
theorem cyclicDilog_three_branch : cyclicDilog 3 (1 - I) 1 = I := by
  rw [cyclicDilog, show Finset.Ico 1 3 = {1, 2} from rfl, Finset.prod_pair (by norm_num)]
  simp only [one_pow, one_mul, sub_sub_cancel]
  rw [← cpow_add _ _ I_ne_zero]
  norm_num

/-- The same branches give the variant of order `3` the value `-1` there. -/
theorem cyclicDilogFull_three_branch : cyclicDilogFull 3 (1 - I) 1 = -1 := by
  rw [cyclicDilogFull_eq 3 three_pos, cyclicDilog_three_branch]
  simp

/-- The reflection formula `R(z) + R(1 - z) = -π² / 6` between the two rays. -/
theorem rogersDilogAt_add_one_sub {z : ℂ} (hz : z ∈ KZAssociator.lens) :
    rogersDilogAt z (log z) + rogersDilogAt (1 - z) (log (1 - z)) =
      ((-(Real.pi ^ 2 / 6) : ℝ) : ℂ) := by
  have hd : ∀ w : ℂ, ‖w‖ < 1 → dilog w = KZAssociator.li2 w := fun w hw => by
    rw [KZAssociator.li2, ← (DilogarithmCoreSanity.hasSum_dilog hw).tsum_eq]
    exact tsum_congr fun k => by rw [div_eq_mul_inv, mul_comm]
  have h := KZAssociator.li2_add_li2_one_sub hz
  rw [rogersDilogAt, rogersDilogAt, hd z hz.1, hd (1 - z) ((norm_sub_rev 1 z).trans_lt hz.2),
    show (1 : ℂ) - (1 - z) = z by ring]
  push_cast at h ⊢
  linear_combination h

/-- `R = 0` at `z = 1` on every sheet. -/
theorem rogersDilogAt_one (ℓ : ℂ) : rogersDilogAt 1 ℓ = 0 := by
  rw [rogersDilogAt, DilogarithmCoreSanity.dilog_one]
  simp

/-- `R = -π² / 6` at `z = 0` on every sheet, the limit at that end. -/
theorem rogersDilogAt_zero (ℓ : ℂ) : rogersDilogAt 0 ℓ = -((Real.pi : ℂ) ^ 2 / 6) := by
  simp [rogersDilogAt, dilog]

/-- Changing the logarithm by `2πi` adds `πi log (1 - z)`. -/
theorem rogersDilogAt_add_two_pi_I (z ℓ : ℂ) :
    rogersDilogAt z (ℓ + 2 * Real.pi * I) = rogersDilogAt z ℓ + Real.pi * I * log (1 - z) := by
  rw [rogersDilogAt, rogersDilogAt]
  ring

/-- `R(1/2) = -π² / 12` with the principal logarithm. -/
theorem rogersDilogAt_half :
    rogersDilogAt 2⁻¹ (log 2⁻¹) = ((-(Real.pi ^ 2 / 12) : ℝ) : ℂ) := by
  have h := rogersDilogAt_add_one_sub KZAssociator.half_mem_lens
  rw [show (1 : ℂ) - 2⁻¹ = 2⁻¹ by norm_num] at h
  push_cast at h ⊢
  linear_combination h / 2

end StateIntegral.DilogarithmSanity

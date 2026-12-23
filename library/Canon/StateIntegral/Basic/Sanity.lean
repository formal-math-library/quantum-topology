import Canon.StateIntegral.Basic
import Canon.StateIntegral.Dilogarithm.Sanity
import Canon.Lemmas.StateIntegral.Band
import Canon.Lemmas.StateIntegral.FigureEightValue
import Canon.Lemmas.FurtherTheorems.StateIntegral.Evaluation
import Canon.Algebra.BigOperators.QPochhammerSymbol
import Canon.Analysis.SpecialFunctions.Dilogarithm.Core
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# Tests of state integrals and state sums

The modulus, the symmetry and the quasi-periodicity of the integrands, the values of the integrals
at `b = 1` and `b ^ 2 = 1/2`, values of the gluing function and of the summand,
the state sums of the smallest pairs `(M, N)`, the two saddle points of `I_{1,2}` at `M = N = 1`,
and the root sums of order `2`, at `ω = 1` and through the truncated state sum. The translations
by multiples of `i/b` show the second family to be `g_k` at `exp (2πi/b²)`, and with principal
branches alone the summand of the evaluation of `I_{2,3}` would depend on the band.
-/

namespace StateIntegral.BasicSanity

open Complex MeasureTheory ComplexConjugate

/-- The Gaussian factor has modulus `exp (2 π A ε t)` on the line `Im x = ε`. -/
theorem norm_integrand_zero_right (A : ℕ) (b ε t : ℝ) :
    ‖integrand A 0 b ε t‖ = Real.exp (2 * Real.pi * A * ε * t) := by
  rw [integrand, pow_zero, one_mul, norm_exp]
  congr 1
  simp [pow_two, Complex.mul_re, Complex.mul_im]
  ring

/-- On the real line the integrand has modulus `1`. -/
theorem norm_integrand_height_zero (A B : ℕ) (b t : ℝ) : ‖integrand A B b 0 t‖ = 1 := by
  rw [integrand, norm_mul, norm_pow, norm_exp]
  simp [DilogarithmSanity.norm_faddeevPhi_ofReal, pow_two, Complex.mul_re, Complex.mul_im]

/-- At the origin the integrand of `I_{1,2}(1)` is `exp (π i / 6)`. -/
theorem integrand_one_two_origin : integrand 1 2 1 0 0 = exp (Real.pi * I / 6) := by
  simp [integrand, (DilogarithmSanity.faddeevPhi_origin one_pos).2, ← exp_nat_mul]
  ring_nf

/-- For `0 < A < B` the state integral converges absolutely on every line in the upper half of
the strip; an example is `I_{1,2}(1)` on the line `Im x = 1/2`. -/
theorem integrable_integrand_example :
    Integrable (integrand 1 2 1 (1 / 2)) ∧
      ∀ {A B : ℕ}, 0 < A → A < B → ∀ {b ε : ℝ}, 0 < b → 0 < ε → ε < (b + b⁻¹) / 2 →
        Integrable (integrand A B b ε) :=
  ⟨integrable_integrand one_pos one_lt_two one_pos (by norm_num) (by norm_num),
    fun hA hAB _ _ hb h1 h2 => integrable_integrand hA hAB hb h1 h2⟩

/-- The integrand is symmetric in `b` and `1/b`. -/
theorem integrand_inv (A B : ℕ) (b ε t : ℝ) : integrand A B b⁻¹ ε t = integrand A B b ε t := by
  simp [integrand, DilogarithmSanity.faddeevPhi_inv]

/-- The state integral is symmetric in `b` and `1/b`. -/
theorem value_inv (A B : ℕ) (b ε : ℝ) : value A B b⁻¹ ε = value A B b ε := by
  simp only [value, integrand_inv]

/-- On the real line the integrand is not integrable. -/
theorem not_integrable_height_zero (A B : ℕ) (b : ℝ) :
    ¬ Integrable (integrand A B b 0) := fun h => by
  have h' := h.norm
  simp only [norm_integrand_height_zero] at h'
  simp [integrable_const_iff, isFiniteMeasure_iff] at h'

/-- On the real line the value is the default `0`. -/
theorem value_height_zero (A B : ℕ) (b : ℝ) : value A B b 0 = 0 :=
  integral_undef (not_integrable_height_zero A B b)

/-- The state integral does not depend on the height of the line in the upper half of the
strip. -/
theorem value_height_independent {A B : ℕ} (hA : 0 < A) (hAB : A < B) {b ε ε' : ℝ} (hb : 0 < b)
    (h0 : 0 < ε) (h1 : ε < (b + b⁻¹) / 2) (h0' : 0 < ε') (h1' : ε' < (b + b⁻¹) / 2) :
    value A B b ε = value A B b ε' :=
  value_eq_value hA hAB hb h0 h1 h0' h1'

/-- At the origin of the real line the integrand of the figure-eight integral is `1`. -/
theorem dilogRatioIntegrand_origin (b : ℝ) : dilogRatioIntegrand b 0 0 = 1 := by
  rw [dilogRatioIntegrand]
  have h := DilogarithmSanity.norm_faddeevPhi_ofReal b 0
  simp only [ofReal_zero, zero_mul, add_zero, neg_zero] at h ⊢
  exact div_self (norm_ne_zero_iff.1 (by rw [h]; exact one_ne_zero))

/-- On the real line the integrand of the figure-eight integral has modulus `1`. -/
theorem norm_dilogRatioIntegrand_height_zero (b t : ℝ) :
    ‖dilogRatioIntegrand b 0 t‖ = 1 := by
  simp [dilogRatioIntegrand, DilogarithmSanity.norm_faddeevPhi_ofReal, ← ofReal_neg]

/-- Reversing the real line inverts the integrand of the figure-eight integral. -/
theorem dilogRatioIntegrand_neg (b t : ℝ) :
    dilogRatioIntegrand b 0 (-t) = (dilogRatioIntegrand b 0 t)⁻¹ := by
  simp [dilogRatioIntegrand]

/-- At every point of the line the integrand of the figure-eight integral is
`exp (-π i (b² + b⁻²) / 12)` times `Φ_b(x)² exp (-π i x²)`, the integrand for `A = 1`, `B = 2`. -/
theorem dilogRatioIntegrand_eq_mul_integrand {b ε : ℝ} (hb : 0 < b) (hε : |ε| < (b + b⁻¹) / 2)
    (t : ℝ) :
    dilogRatioIntegrand b ε t =
      exp (-(Real.pi * I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 12)) * integrand 1 2 b ε t :=
  dilogRatioIntegrand_eq hb hε t

/-- At `x = i/2` and `b = 1` the integrand of the figure-eight integral is `|Φ_1(i/2)| ^ 2`, so
it has modulus less than `1`. -/
theorem norm_dilogRatioIntegrand_half : ‖dilogRatioIntegrand 1 (1 / 2) 0‖ < 1 := by
  have h' : dilogRatioIntegrand 1 (1 / 2) 0 =
      ((‖faddeevPhi 1 (((1 / 2 : ℝ) : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) := by
    rw [dilogRatioIntegrand, ofReal_zero, zero_add]
    have e : -(((1 / 2 : ℝ) : ℂ) * I) = (starRingEnd ℂ) (((1 / 2 : ℝ) : ℂ) * I) := by
      simp [map_ofNat]
    rw [e, DilogarithmSanity.faddeevPhi_conj, div_inv_eq_mul, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  rw [h', norm_real, Real.norm_eq_abs, abs_pow, abs_norm]
  exact pow_lt_one₀ (norm_nonneg _) DilogarithmSanity.norm_faddeevPhi_one_half two_ne_zero

/-- The figure-eight integral is symmetric in `b` and `1/b`. -/
theorem dilogRatioIntegral_inv (b ε : ℝ) : dilogRatioIntegral b⁻¹ ε = dilogRatioIntegral b ε := by
  simp [dilogRatioIntegral, dilogRatioIntegrand, DilogarithmSanity.faddeevPhi_inv]

/-- On the real line the figure-eight value is the default `0`. -/
theorem dilogRatioIntegral_height_zero (b : ℝ) : dilogRatioIntegral b 0 = 0 := by
  refine integral_undef fun h => ?_
  have h' := h.norm
  simp only [norm_dilogRatioIntegrand_height_zero] at h'
  simp [integrable_const_iff, isFiniteMeasure_iff] at h'

/-- The two normalisations differ by `exp (π i (b² + b⁻²) / 12)`. -/
theorem dilogRatioIntegral_normalisation {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε)
    (hε' : ε < (b + b⁻¹) / 2) :
    Integrable (dilogRatioIntegrand b ε) ∧
      dilogRatioIntegral b ε =
        exp (-(Real.pi * I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 12)) * value 1 2 b ε :=
  ⟨integrable_dilogRatioIntegrand hb hε hε', dilogRatioIntegral_eq hb hε hε'⟩

/-- At `b = 1` the integral `I_{1,2}` has an exact value, with `V` twice the imaginary part of
`Li₂ (exp (π i / 3))`. -/
theorem value_one_two_one (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    let V : ℝ := 2 * (dilog (exp (Real.pi * I / 3))).im
    value 1 2 1 ε = exp (Real.pi * I / 6) *
      (((Real.exp (V / (2 * Real.pi)) - Real.exp (-(V / (2 * Real.pi)))) / √3 : ℝ) : ℂ) :=
  StateIntegral.value_one_two_one ε hε hε'

/-- The value `I_{1,2}(1)` is not `0`. -/
theorem value_one_two_ne_zero : value 1 2 1 (1 / 2) ≠ 0 := by
  rw [StateIntegral.value_one_two_one _ (by norm_num) (by norm_num)]
  refine mul_ne_zero (exp_ne_zero _) (ofReal_ne_zero.2 (div_ne_zero (sub_ne_zero.2 fun h => ?_)
    (by positivity)))
  have h0 : 0 < 2 * (dilog (exp (Real.pi * I / 3))).im / (2 * Real.pi) := by
    rw [two_mul_im_dilog_eq_figureEightVolume]
    exact div_pos (by linarith [Hyperbolic.figureEightVolume_zero_bounds.1]) (by positivity)
  linarith [Real.exp_lt_exp.2 (neg_lt_self h0)]

/-- At `b = 1` the invariant of the figure-eight knot is a positive real number, given exactly. -/
theorem dilogRatioIntegral_one (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    (let V : ℝ := 2 * (dilog (exp (Real.pi * I / 3))).im
    dilogRatioIntegral 1 ε =
      (((Real.exp (V / (2 * Real.pi)) - Real.exp (-(V / (2 * Real.pi)))) / √3 : ℝ) : ℂ)) ∧
      ∃ r : ℝ, 0 < r ∧ dilogRatioIntegral 1 ε = r :=
  ⟨StateIntegral.dilogRatioIntegral_one ε hε hε', StateIntegral.dilogRatioIntegral_one_pos ε hε hε'⟩

/-- `g(-1) = 1/4` for `(A, B) = (1, 2)`. -/
theorem gluingFunction_one_two : gluingFunction 1 2 (-1) = 1 / 4 := by
  norm_num [gluingFunction]

/-- `g(2) = -4` for `(A, B) = (2, 3)`. -/
theorem gluingFunction_two_three : gluingFunction 2 3 2 = -4 := by
  norm_num [gluingFunction]

/-- `g(0) = 0` for positive `A`. -/
theorem gluingFunction_zero (A B : ℕ) (hA : 0 < A) : gluingFunction A B 0 = 0 := by
  simp [gluingFunction, hA.ne']

/-- At the pole `z = 1` the value is the default `0`. -/
theorem gluingFunction_pole (A B : ℕ) (hB : 0 < B) : gluingFunction A B 1 = 0 := by
  simp [gluingFunction, hB.ne']

/-- `g_0 = 1`. -/
theorem summand_zero (A B : ℕ) (x q : ℂ) : summand A B x q 0 = 1 :=
  Finset.prod_range_zero _

/-- `g_1 = g(q x)`. -/
theorem summand_one (A B : ℕ) (x q : ℂ) : summand A B x q 1 = gluingFunction A B (q * x) := by
  show ∏ j ∈ Finset.range 1, gluingFunction A B (x * q ^ ((j : ℤ) + 1)) = _
  simp [mul_comm x q]

/-- For nonnegative index the summand is
`(-x) ^ (A k) q ^ (A k (k + 1) / 2) / (q x; q)_k ^ B`. -/
theorem summand_natCast (A B : ℕ) (x q : ℂ) (k : ℕ) :
    summand A B x q k =
      (-x) ^ (A * k) * q ^ (A * ((k + 1).choose 2)) / Ring.qPochhammer (q * x) q k ^ B := by
  show ∏ j ∈ Finset.range k, gluingFunction A B (x * q ^ ((j : ℤ) + 1)) = _
  have h : ∀ j : ℕ, gluingFunction A B (x * q ^ ((j : ℤ) + 1)) =
      (-x * q ^ (j + 1)) ^ A / (1 - q * x * q ^ j) ^ B := fun j => by
    rw [gluingFunction, show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by simp, zpow_natCast, neg_mul]
    ring_nf
  simp only [h, Finset.prod_div_distrib, Finset.prod_pow, Ring.qPochhammer]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum,
    mul_pow, ← pow_mul, ← pow_mul, mul_comm k A, mul_comm _ A]
  have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range n, (i + 1) = (n + 1).choose 2 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ' (n + 1) 1, Nat.choose_one_right,
        add_comm]
  rw [hsum]

/-- `g_{-1} = 1 / g(x)`. -/
theorem summand_neg_one (A B : ℕ) (x q : ℂ) :
    summand A B x q (-1) = (gluingFunction A B x)⁻¹ := by
  show (∏ j ∈ Finset.range 1, gluingFunction A B (x * q ^ (-(j : ℤ))))⁻¹ = _
  simp

/-- The defining recursion `g_{k+1} = g(x q ^ (k + 1)) g_k` holds at all integers where no factor
vanishes. -/
theorem summand_add_one (A B : ℕ) (x q : ℂ)
    (h : ∀ j : ℤ, gluingFunction A B (x * q ^ j) ≠ 0) (k : ℤ) :
    summand A B x q (k + 1) = gluingFunction A B (x * q ^ (k + 1)) * summand A B x q k := by
  rcases k with k | k
  · show ∏ j ∈ Finset.range (k + 1), gluingFunction A B (x * q ^ ((j : ℤ) + 1)) = _
    rw [Finset.prod_range_succ, mul_comm]
    rfl
  · rcases k with _ | k
    · show summand A B x q 0 = _ * (∏ j ∈ Finset.range 1, gluingFunction A B (x * q ^ (-(j : ℤ))))⁻¹
      have h0 := h 0
      simp at h0 ⊢
      exact (mul_inv_cancel₀ h0).symm
    · show (∏ j ∈ Finset.range (k + 1), gluingFunction A B (x * q ^ (-(j : ℤ))))⁻¹ =
        gluingFunction A B (x * q ^ (-((k + 1 : ℕ) : ℤ))) *
          (∏ j ∈ Finset.range (k + 1 + 1), gluingFunction A B (x * q ^ (-(j : ℤ))))⁻¹
      rw [Finset.prod_range_succ _ (k + 1), mul_inv, mul_comm (gluingFunction A B _), mul_assoc,
        inv_mul_cancel₀ (h _), mul_one]

/-- The value of index `-2` at `x = 2`, `q = 3` is `1/12`. -/
theorem summand_neg_two : summand 1 2 2 3 (-2) = 1 / 12 := by
  show (∏ j ∈ Finset.range 2, gluingFunction 1 2 (2 * 3 ^ (-(j : ℤ))))⁻¹ = _
  norm_num [Finset.prod_range_succ, gluingFunction]

/-- With one factor in the order `exp (2πi/N)` it is the primitive root of Mathlib's convention. -/
theorem rootOfUnity_one (N : ℕ) : rootOfUnity 1 N = Complex.expPrimitiveRoot N := by
  simp [rootOfUnity, Complex.expPrimitiveRoot]

/-- For coprime arguments it is a primitive root of order `N`. -/
theorem isPrimitiveRoot_rootOfUnity (M N : ℕ) (hN : 0 < N) (h : M.Coprime N) :
    IsPrimitiveRoot (rootOfUnity M N) N := by
  rw [show rootOfUnity M N = exp (2 * Real.pi * I * ((M : ℂ) / N)) by
    rw [rootOfUnity, mul_div_assoc]]
  exact Complex.isPrimitiveRoot_exp_of_coprime M N hN.ne' h

/-- The values at `(1, 2)`, `(1, 4)` and `(3, 4)` are `-1`, `i` and `-i`. -/
theorem rootOfUnity_values :
    rootOfUnity 1 2 = -1 ∧ rootOfUnity 1 4 = I ∧ rootOfUnity 3 4 = -I := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [rootOfUnity]
  · rw [show 2 * (Real.pi : ℂ) * I * (1 : ℕ) / (2 : ℕ) = Real.pi * I by push_cast; ring,
      exp_pi_mul_I]
  · rw [show 2 * (Real.pi : ℂ) * I * (1 : ℕ) / (4 : ℕ) = Real.pi / 2 * I by push_cast; ring,
      exp_pi_div_two_mul_I]
  · rw [show 2 * (Real.pi : ℂ) * I * (3 : ℕ) / (4 : ℕ) = Real.pi * I + Real.pi / 2 * I by
      push_cast; ring, exp_add, exp_pi_mul_I, exp_pi_div_two_mul_I]
    ring

/-- For `M = N = 1` the state sum is `1`. -/
theorem stateSum_one_one (A B : ℕ) (P Q : ℤ) (x y : ℂ) : stateSum A B 1 1 P Q x y = 1 := by
  simp [stateSum]

/-- For `(M, N) = (1, 2)`, with `P = 1` and `Q = 0`, it is `1 + g(-x)`; at `x = 1` this is `5/4`. -/
theorem stateSum_one_two (y : ℂ) : stateSum 1 2 1 2 1 0 1 y = 5 / 4 := by
  rw [stateSum, rootOfUnity_values.1]
  simp [Finset.sum_range_succ, summand_one, gluingFunction_one_two]
  norm_num

/-- For `(M, N) = (1, 2)` and `y = x ^ 2` the pairs `(1, 0)` and `(-1, 1)` give the same sum. -/
theorem stateSum_independent (x : ℂ) (h1 : x ≠ 1) (h2 : x ≠ -1) (h0 : x ≠ 0) :
    stateSum 1 2 1 2 (-1) 1 x (x ^ 2) = stateSum 1 2 1 2 1 0 x (x ^ 2) := by
  have e : rootOfUnity 2 1 = 1 := by
    rw [rootOfUnity, exp_eq_one_iff]
    exact ⟨2, by push_cast; ring⟩
  have ha : 1 - x ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have hb : 1 + x ≠ 0 := fun h => h2 (by linear_combination h)
  have hc : 1 - x ^ 2 ≠ 0 := by
    rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]; exact mul_ne_zero ha hb
  rw [stateSum, stateSum, rootOfUnity_values.1, e]
  simp [Finset.sum_range_succ, summand_one, summand_neg_one, gluingFunction]
  field_simp
  ring

/-- Exchanging `(M, P, x)` with `(N, Q, y)` does not change the sum. -/
theorem stateSum_comm (A B M N : ℕ) (P Q : ℤ) (x y : ℂ) :
    stateSum A B M N P Q x y = stateSum A B N M Q P y x := by
  rw [stateSum, stateSum, Nat.mul_comm M N]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- For coprime `M`, `N` and `x ^ N = y ^ M ≠ 1` the sum does not depend on the solution of
`MP + NQ = 1`. -/
theorem stateSum_independent_general {A B M N : ℕ} (hA : 0 < A) (hM : 0 < M) (hN : 0 < N)
    (hMN : M.Coprime N) {P Q P' Q' : ℤ} (h : (M : ℤ) * P + N * Q = 1)
    (h' : (M : ℤ) * P' + N * Q' = 1) {x y : ℂ} (hz : x ^ N = y ^ M) (hz1 : x ^ N ≠ 1) :
    stateSum A B M N P Q x y = stateSum A B M N P' Q' x y :=
  StateIntegral.stateSum_independent hA hM hN hMN h h' hz hz1

/-- For `M = 1` the sum is the truncated sum `∑_{k < N} g_k(x; ζ_N)`, and for `N = 1` it is
`∑_{k < M} g_k(y; ζ_M)`. -/
theorem stateSum_reductions {A B n : ℕ} (hA : 0 < A) (hn : 0 < n) {P Q : ℤ}
    (h : P + (n : ℤ) * Q = 1) {x : ℂ} (hx : x ^ n ≠ 1) :
    stateSum A B 1 n P Q x (x ^ n) = ∑ k ∈ Finset.range n, summand A B x (rootOfUnity 1 n) k ∧
      stateSum A B n 1 Q P (x ^ n) x =
        ∑ k ∈ Finset.range n, summand A B x (rootOfUnity 1 n) k := by
  have e := StateIntegral.stateSum_of_M_eq_one (B := B) hA hn
    (by rw [one_mul]; exact h : (1 : ℤ) * P + (n : ℤ) * Q = 1) (rfl : x ^ n = x ^ n) hx
  exact ⟨e, by rw [stateSum_comm]; exact e⟩

/-- With both periods above `1` the roots are `exp (2πiM/N)` and `exp (2πiN/M)`: for
`(M, N) = (2, 3)` and for `(3, 2)` the sum below has imaginary part `-√3`. -/
theorem stateSum_two_three :
    (stateSum 1 0 2 3 1 0 (-1) 0).im = -√3 ∧ (stateSum 1 0 3 2 0 1 0 (-1)).im = -√3 := by
  rw [stateSum_comm 1 0 3 2, and_self]
  have hq : IsPrimitiveRoot (rootOfUnity 2 3) 3 :=
    isPrimitiveRoot_rootOfUnity 2 3 (by norm_num) (by norm_num)
  have him : (rootOfUnity 2 3).im = -(√3 / 2) := by
    rw [rootOfUnity, show 2 * (Real.pi : ℂ) * I * (2 : ℕ) / (3 : ℕ) =
      ((Real.pi / 3 + Real.pi : ℝ) : ℂ) * I by push_cast; ring, exp_ofReal_mul_I_im,
      Real.sin_add_pi, Real.sin_pi_div_three]
  have e : ∀ k : ℕ, summand 1 0 (-1) (rootOfUnity 2 3) k =
      rootOfUnity 2 3 ^ (1 * (k + 1).choose 2) := fun k => by
    rw [summand_natCast]; simp
  have h3 := hq.pow_eq_one
  have h10 : rootOfUnity 2 3 ^ 10 = rootOfUnity 2 3 := by
    rw [show 10 = 3 * 3 + 1 from rfl, pow_succ, pow_mul, h3, one_pow, one_mul]
  have h6 : rootOfUnity 2 3 ^ 6 = 1 := by rw [show 6 = 3 * 2 from rfl, pow_mul, h3, one_pow]
  have h15 : rootOfUnity 2 3 ^ 15 = 1 := by rw [show 15 = 3 * 5 from rfl, pow_mul, h3, one_pow]
  rw [stateSum]
  simp only [mul_one, mul_zero, summand_zero, e]
  simp [Finset.sum_range_succ, Nat.choose, h3, h6, h10, h15, him]
  ring

/-- `g(z) = 1` for `(A, B) = (1, 2)` exactly at the two primitive sixth roots of unity. -/
theorem gluingFunction_eq_one_iff (z : ℂ) :
    gluingFunction 1 2 z = 1 ↔
      z = exp (Real.pi * I / 3) ∨ z = exp (-Real.pi * I / 3) := by
  have hp : exp (Real.pi * I / 3) + exp (-Real.pi * I / 3) = 1 := by
    rw [show (Real.pi : ℂ) * I / 3 = ((Real.pi / 3 : ℝ) : ℂ) * I by push_cast; ring,
      show -(Real.pi : ℂ) * I / 3 = -((Real.pi / 3 : ℝ) : ℂ) * I by push_cast; ring,
      ← two_cos, ← ofReal_cos, Real.cos_pi_div_three]
    norm_num
  have hm : exp (Real.pi * I / 3) * exp (-Real.pi * I / 3) = 1 := by
    rw [← exp_add, ← exp_zero]; ring_nf
  rw [gluingFunction, ← sub_eq_zero (b := exp (Real.pi * I / 3)),
    ← sub_eq_zero (b := exp (-Real.pi * I / 3)), ← mul_eq_zero]
  rcases eq_or_ne z 1 with rfl | hz
  · simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
      zero_ne_one, false_iff, mul_eq_zero, not_or]
    constructor <;> intro h <;> apply one_ne_zero (α := ℂ)
    · linear_combination (1 - exp (-Real.pi * I / 3)) * h + hp - hm
    · linear_combination (1 - exp (Real.pi * I / 3)) * h + hp - hm
  · rw [div_eq_one_iff_eq (pow_ne_zero 2 (sub_ne_zero.2 hz.symm)), pow_one]
    constructor <;> intro h <;> linear_combination (-1 : ℂ) * h - z * hp + hm

/-- For `M = N = 1` and `-1/6 < h < 1/6` the two saddle points are `i/6` and `5i/6`. -/
theorem saddles_one_two {h : ℝ} (h1 : -(1 / 6) < h) (h2 : h < 1 / 6) :
    saddles 1 2 1 h = {I / 6, 5 * I / 6} := by
  ext w
  simp only [saddles, Set.mem_ofPred_eq, gluingFunction_eq_one_iff, exp_eq_exp_iff_exists_int,
    Set.mem_insert_iff, Set.mem_singleton_iff, ofReal_one, mul_one, one_mul]
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  constructor
  · rintro ⟨⟨k, hk⟩ | ⟨k, hk⟩, h3, h4⟩
    · have hw : w = (1 / 6 + k) * I := mul_left_cancel₀ (mul_ne_zero two_ne_zero hπ) (by
        rw [hk]; ring)
      rw [hw] at h3 h4 ⊢
      simp at h3 h4
      have : k = 0 := by
        have a : -1 < k := by exact_mod_cast (by linarith : (-1 : ℝ) < k)
        have b : k < 1 := by exact_mod_cast (by linarith : (k : ℝ) < 1)
        omega
      subst this
      left; push_cast; ring
    · have hw : w = (-1 / 6 + k) * I := mul_left_cancel₀ (mul_ne_zero two_ne_zero hπ) (by
        rw [hk]; ring)
      rw [hw] at h3 h4 ⊢
      simp at h3 h4
      have : k = 1 := by
        have a : 0 < k := by exact_mod_cast (by linarith : (0 : ℝ) < k)
        have b : k < 2 := by exact_mod_cast (by linarith : (k : ℝ) < 2)
        omega
      subst this
      right; push_cast; ring
  · rintro (rfl | rfl)
    · refine ⟨Or.inl ⟨0, by push_cast; ring⟩, ?_, ?_⟩ <;> simp <;> linarith
    · refine ⟨Or.inr ⟨1, by push_cast; ring⟩, ?_, ?_⟩ <;> simp <;> linarith

/-- For `s = 2` and `h = 1/2` the point `5i/12` lies in the set and `i/12` does not. -/
theorem saddles_scale :
    5 * I / 12 ∈ saddles 1 2 2 (1 / 2) ∧ I / 12 ∉ saddles 1 2 2 (1 / 2) := by
  constructor
  · refine ⟨(gluingFunction_eq_one_iff _).2 (Or.inr ?_), by norm_num, by norm_num⟩
    rw [exp_eq_exp_iff_exists_int]
    exact ⟨1, by push_cast; ring⟩
  · rintro ⟨-, h, -⟩
    norm_num at h

/-- For `s = 2` and `h = 1/2` the saddle points are `5i/12` and `7i/12`: both edges of the band
are divided by `s`. -/
theorem saddles_scale_eq : saddles 1 2 2 (1 / 2) = {5 * I / 12, 7 * I / 12} := by
  ext w
  simp only [saddles, Set.mem_ofPred_eq, gluingFunction_eq_one_iff, exp_eq_exp_iff_exists_int,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  constructor
  · rintro ⟨⟨k, hk⟩ | ⟨k, hk⟩, h3, h4⟩
    · have hw : w = (1 / 12 + k / 2) * I :=
        mul_left_cancel₀ (mul_ne_zero two_ne_zero (mul_ne_zero two_ne_zero hπ)) (by
          push_cast at hk; linear_combination hk)
      rw [hw] at h3 h4 ⊢
      simp at h3 h4
      have : k = 1 := by
        have a : 0 < k := by exact_mod_cast (by linarith : (0 : ℝ) < k)
        have b : k < 2 := by exact_mod_cast (by linarith : (k : ℝ) < 2)
        omega
      subst this
      right; push_cast; ring
    · have hw : w = (-1 / 12 + k / 2) * I :=
        mul_left_cancel₀ (mul_ne_zero two_ne_zero (mul_ne_zero two_ne_zero hπ)) (by
          push_cast at hk; linear_combination hk)
      rw [hw] at h3 h4 ⊢
      simp at h3 h4
      have : k = 1 := by
        have a : 0 < k := by exact_mod_cast (by linarith : (0 : ℝ) < k)
        have b : k < 2 := by exact_mod_cast (by linarith : (k : ℝ) < 2)
        omega
      subst this
      left; push_cast; ring
  · rintro (rfl | rfl)
    · exact ⟨Or.inr ⟨1, by push_cast; ring⟩, by norm_num, by norm_num⟩
    · exact ⟨Or.inl ⟨1, by push_cast; ring⟩, by norm_num, by norm_num⟩

/-- A solution on either edge of the band is left out: `i/6` at `h = 1/6` and `5i/6` at
`h = -1/6`. -/
theorem saddles_edges :
    I / 6 ∉ saddles 1 2 1 (1 / 6) ∧ 5 * I / 6 ∉ saddles 1 2 1 (-(1 / 6)) := by
  constructor
  · rintro ⟨-, h, -⟩
    norm_num at h
  · rintro ⟨-, -, h⟩
    norm_num at h

/-- For `(A, B) = (2, 3)` one of the saddle points is a negative real number, since
`z ^ 2 = (1 - z) ^ 3` has a root between `0` and `1`. -/
theorem exists_neg_mem_saddles : ∃ t : ℝ, t < 0 ∧ (t : ℂ) ∈ saddles 2 3 1 (-(1 / 2)) := by
  obtain ⟨r, ⟨h0, h1⟩, hr⟩ := intermediate_value_Ioo (zero_le_one (α := ℝ))
    (by fun_prop : ContinuousOn (fun x : ℝ => x ^ 2 - (1 - x) ^ 3) _)
    (show (0 : ℝ) ∈ Set.Ioo _ _ by norm_num)
  have he : exp (2 * Real.pi * (1 : ℝ) * (Real.log r / (2 * Real.pi) : ℝ)) = r := by
    rw [show (2 : ℂ) * Real.pi * (1 : ℝ) * (Real.log r / (2 * Real.pi) : ℝ) = (Real.log r : ℝ) by
      push_cast; field_simp, ← ofReal_exp, Real.exp_log h0]
  refine ⟨Real.log r / (2 * Real.pi),
    div_neg_of_neg_of_pos (Real.log_neg h0 h1) (by positivity), ?_, ?_, ?_⟩
  · rw [he, gluingFunction, neg_sq, div_eq_one_iff_eq (pow_ne_zero 3 (sub_ne_zero.2 (by
      exact_mod_cast h1.ne')))]
    exact_mod_cast sub_eq_zero.1 hr
  all_goals rw [ofReal_im]; norm_num

/-- For order `1` the sum is `1`. -/
theorem sumNormSqCyclicDilog_one (ω ξ : ℂ) : sumNormSqCyclicDilog 1 ω ξ = 1 := by
  have h : Polynomial.nthRootsFinset 1 ω = {ω} := by
    ext x
    simp [Polynomial.mem_nthRootsFinset one_pos]
  simp [sumNormSqCyclicDilog, cyclicDilog, h]

/-- For order `2`, `ω = 4` and `ξ = -1` the roots `± 2` give `3 + 1 = 4`. -/
theorem sumNormSqCyclicDilog_two : sumNormSqCyclicDilog 2 4 (-1) = 4 := by
  have h : Polynomial.nthRootsFinset 2 (4 : ℂ) = {2, -2} := by
    ext x
    rw [Polynomial.mem_nthRootsFinset two_pos, show (4 : ℂ) = 2 ^ 2 by norm_num,
      sq_eq_sq_iff_eq_or_eq_neg]
    simp
  rw [sumNormSqCyclicDilog, h, Finset.sum_pair (by norm_num)]
  simp only [StateIntegral.norm_cyclicDilog_sq]
  norm_num

/-- The summands are the products of the real powers `|1 - ξ ^ j x| ^ (2j / n)`. -/
theorem sumNormSqCyclicDilog_eq_prod (n : ℕ) (ω ξ : ℂ) :
    sumNormSqCyclicDilog n ω ξ = ∑ x ∈ Polynomial.nthRootsFinset n ω,
      ∏ j ∈ Finset.Ico 1 n, ‖1 - ξ ^ j * x‖ ^ (2 * (j : ℝ) / n) :=
  Finset.sum_congr rfl fun x _ => StateIntegral.norm_cyclicDilog_sq n x ξ

/-- **Quasi-periodicity** of the integrand: for `0 < b ≤ 1` a translation by `ib` multiplies it by
`g(x)` at `x = -exp (2πb (t + iε) + πib²)`, at every height. -/
theorem integrand_add_period (A B : ℕ) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (ε t : ℝ)
    (hx : -exp (2 * Real.pi * b * (t + ε * I) + Real.pi * I * (b : ℂ) ^ 2) ≠ 1) :
    integrand A B b (ε + b) t = integrand A B b ε t *
      gluingFunction A B (-exp (2 * Real.pi * b * (t + ε * I) + Real.pi * I * (b : ℂ) ^ 2)) := by
  have hmin : phiStep b = b := by
    rw [phiStep, min_eq_left]
    exact hb1.trans ((one_le_inv₀ hb).2 hb1)
  set y : ℂ := t + ε * I with hy
  set E : ℂ := exp (2 * Real.pi * b * y + Real.pi * I * (b : ℂ) ^ 2) with hE
  have hz : exp (2 * Real.pi * phiStep b * (y + b / 2 * I)) = E := by
    rw [hmin, hE]
    congr 1
    ring
  have h1 : 1 + E ≠ 0 := fun h => hx (by linear_combination -h)
  have h := faddeevPhi_sub_half hb (z := y + b / 2 * I) (by rwa [hz])
  rw [hz, hmin, add_sub_cancel_right,
    show y + (b : ℂ) / 2 * I + (b : ℂ) / 2 * I = y + b * I by ring] at h
  have hG : exp (-(A : ℂ) * Real.pi * I * (y + b * I) ^ 2) =
      exp (-(A : ℂ) * Real.pi * I * y ^ 2) * E ^ A := by
    rw [hE, ← exp_nat_mul, ← exp_add]
    congr 1
    linear_combination (-(A : ℂ) * Real.pi * b ^ 2 * I - 2 * A * Real.pi * b * y) * I_sq
  rw [integrand, integrand, gluingFunction, neg_neg, sub_neg_eq_add,
    show (t : ℂ) + ((ε + b : ℝ) : ℂ) * I = y + b * I by rw [hy]; push_cast; ring, hG, ← hy, h,
    mul_pow]
  field_simp

/-- The shift by `1/b` for `b ≥ 1`. -/
theorem integrand_add_dual_period (A B : ℕ) {b : ℝ} (hb1 : 1 ≤ b) (ε t : ℝ)
    (hx : -exp (2 * Real.pi * b⁻¹ * (t + ε * I) + Real.pi * I * (b : ℂ)⁻¹ ^ 2) ≠ 1) :
    integrand A B b (ε + b⁻¹) t = integrand A B b ε t *
      gluingFunction A B (-exp (2 * Real.pi * b⁻¹ * (t + ε * I) + Real.pi * I * (b : ℂ)⁻¹ ^ 2)) := by
  have hb : 0 < b := one_pos.trans_le hb1
  have h := integrand_add_period A B (inv_pos.2 hb) (inv_le_one_of_one_le₀ hb1) ε t
    (by simpa only [Complex.ofReal_inv] using hx)
  simp only [integrand_inv] at h
  simpa only [Complex.ofReal_inv] using h

/-- Repeated translation: with `x = exp (2πb (t + iε - c_b))`, `c_b = i (b + 1/b) / 2`, a
translation by `imb` multiplies the integrand by `g_m(x; q)`, `q = exp (2πib²)`. -/
theorem integrand_add_natCast_period (A B : ℕ) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (ε t : ℝ)
    (m : ℕ)
    (hx : ∀ j < m, exp (2 * Real.pi * b * (t + ε * I - I * ((b : ℂ) + (b : ℂ)⁻¹) / 2)) *
      exp (2 * Real.pi * I * (b : ℂ) ^ 2) ^ (j + 1) ≠ 1) :
    integrand A B b (ε + m * b) t = integrand A B b ε t *
      summand A B (exp (2 * Real.pi * b * (t + ε * I - I * ((b : ℂ) + (b : ℂ)⁻¹) / 2)))
        (exp (2 * Real.pi * I * (b : ℂ) ^ 2)) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hbc : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
    have e : exp (2 * Real.pi * b * (t + ε * I - I * ((b : ℂ) + (b : ℂ)⁻¹) / 2)) *
        exp (2 * Real.pi * I * (b : ℂ) ^ 2) ^ (m + 1) =
        -exp (2 * Real.pi * b * (t + ((ε + m * b : ℝ) : ℂ) * I) + Real.pi * I * (b : ℂ) ^ 2) := by
      rw [← exp_nat_mul, ← exp_add, neg_eq_neg_one_mul, ← exp_neg_pi_mul_I, ← exp_add]
      congr 1
      push_cast
      field_simp
      ring
    have hstep := integrand_add_period A B hb hb1 (ε + m * b) t (e ▸ hx m m.lt_succ_self)
    rw [show ε + ((m + 1 : ℕ) : ℝ) * b = ε + m * b + b by push_cast; ring, hstep, ← e,
      ih fun j hj => hx j (hj.trans m.lt_succ_self), mul_assoc]
    congr 1
    rw [StateIntegral.summand_natCast, StateIntegral.summand_natCast, Finset.prod_range_succ]

/-- For `b ≥ 1` a translation by `im/b` multiplies the integrand by the same `g_m`, taken at
`q₋ = exp (2πi/b²)` and not at its inverse: so the page has one formula for both families. -/
theorem integrand_add_natCast_dual_period (A B : ℕ) {b : ℝ} (hb1 : 1 ≤ b) (ε t : ℝ) (m : ℕ)
    (hx : ∀ j < m, exp (2 * Real.pi * (b : ℂ)⁻¹ *
        (t + ε * I - I * ((b : ℂ)⁻¹ + b) / 2)) *
      exp (2 * Real.pi * I * (b : ℂ)⁻¹ ^ 2) ^ (j + 1) ≠ 1) :
    integrand A B b (ε + m * b⁻¹) t = integrand A B b ε t *
      summand A B (exp (2 * Real.pi * (b : ℂ)⁻¹ * (t + ε * I - I * ((b : ℂ)⁻¹ + b) / 2)))
        (exp (2 * Real.pi * I * (b : ℂ)⁻¹ ^ 2)) m := by
  have hb : 0 < b := one_pos.trans_le hb1
  have h := integrand_add_natCast_period A B (inv_pos.2 hb) (inv_le_one_of_one_le₀ hb1) ε t m
    (by simpa only [Complex.ofReal_inv, inv_inv] using hx)
  simp only [integrand_inv] at h
  simpa only [Complex.ofReal_inv, inv_inv] using h

/-- Reflecting the line conjugates the integrand of the figure-eight integral. -/
theorem dilogRatioIntegrand_reflect (b ε t : ℝ) :
    dilogRatioIntegrand b ε (-t) = conj (dilogRatioIntegrand b ε t) := by
  rw [dilogRatioIntegrand, dilogRatioIntegrand, map_div₀]
  rw [show ((-t : ℝ) : ℂ) + ε * I = conj (-((t : ℂ) + ε * I)) by simp; ring,
    show -conj (-((t : ℂ) + ε * I)) = conj ((t : ℂ) + ε * I) by simp,
    DilogarithmSanity.faddeevPhi_conj, DilogarithmSanity.faddeevPhi_conj, inv_div_inv]

/-- The figure-eight integral is real for every `b`. -/
theorem dilogRatioIntegral_im (b ε : ℝ) : (dilogRatioIntegral b ε).im = 0 := by
  rw [← conj_eq_iff_im, dilogRatioIntegral, ← integral_conj]
  simp only [← dilogRatioIntegrand_reflect]
  exact integral_neg_eq_self (fun t => dilogRatioIntegrand b ε t) volume

/-- Its value does not depend on the height of the line. -/
theorem dilogRatioIntegral_height_independent {b ε ε' : ℝ} (hb : 0 < b) (h0 : 0 < ε)
    (h1 : ε < (b + b⁻¹) / 2) (h0' : 0 < ε') (h1' : ε' < (b + b⁻¹) / 2) :
    dilogRatioIntegral b ε = dilogRatioIntegral b ε' := by
  rw [dilogRatioIntegral_eq hb h0 h1, dilogRatioIntegral_eq hb h0' h1',
    value_height_independent one_pos one_lt_two hb h0 h1 h0' h1']

/-- The sum over the roots of order `2` of `exp (±πi/3)`, with `ξ = -1`, is `√6`. -/
theorem sumNormSqCyclicDilog_two_saddle {ω : ℂ}
    (hω : ω = exp (Real.pi * I / 3) ∨ ω = exp (-Real.pi * I / 3)) :
    sumNormSqCyclicDilog 2 ω (-1) = √6 := by
  obtain ⟨c, hc, rfl⟩ : ∃ c : ℝ, (c = Real.pi / 6 ∨ c = -(Real.pi / 6)) ∧
      ω = exp ((c : ℂ) * I) ^ 2 := by
    rcases hω with rfl | rfl
    · exact ⟨_, Or.inl rfl, by rw [← exp_nat_mul]; push_cast; ring_nf⟩
    · exact ⟨_, Or.inr rfl, by rw [← exp_nat_mul]; push_cast; ring_nf⟩
  set u : ℂ := exp ((c : ℂ) * I) with hu
  have h : Polynomial.nthRootsFinset 2 (u ^ 2) = {u, -u} := by
    ext x
    rw [Polynomial.mem_nthRootsFinset two_pos, sq_eq_sq_iff_eq_or_eq_neg]
    simp
  have hne : u ≠ -u := fun e => exp_ne_zero ((c : ℂ) * I) (by linear_combination e / 2)
  rw [sumNormSqCyclicDilog, h, Finset.sum_pair hne]
  simp only [StateIntegral.norm_cyclicDilog_sq]
  simp only [show Finset.Ico 1 2 = {1} from rfl, Finset.prod_singleton, pow_one, Nat.cast_one,
    Nat.cast_ofNat, mul_one, neg_mul, one_mul, neg_neg, sub_neg_eq_add,
    show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  have hp : normSq (1 + u) = 2 + √3 ∧ normSq (1 - u) = 2 - √3 := by
    rw [hu]
    rcases hc with rfl | rfl <;> constructor <;>
      simp only [normSq_apply, add_re, add_im, sub_re, sub_im, one_re, one_im, exp_ofReal_mul_I_re,
        exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_six,
        Real.sin_pi_div_six] <;>
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity), add_sq, ← normSq_eq_norm_sq,
    ← normSq_eq_norm_sq, mul_assoc, ← norm_mul,
    show ‖(1 + u) * (1 - u)‖ = 1 from ?_, hp.1, hp.2]
  · ring
  · have : normSq ((1 + u) * (1 - u)) = 1 := by
      rw [normSq_mul, hp.1, hp.2]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    rw [normSq_eq_norm_sq] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

/-- At `b² = 1/2` the invariant of the figure-eight knot is `2 sinh (V / 4π)`. -/
theorem dilogRatioIntegral_sqrt_half (ε : ℝ) (hε : 0 < ε)
    (hε' : ε < (√(1 / 2) + (√(1 / 2))⁻¹) / 2) :
    let V : ℝ := 2 * (dilog (exp (Real.pi * I / 3))).im
    dilogRatioIntegral (√(1 / 2)) ε = ((2 * Real.sinh (V / (4 * Real.pi)) : ℝ) : ℂ) := by
  intro V
  have hb : (0 : ℝ) < √(1 / 2) := by positivity
  have hPQ : ((1 : ℕ) : ℤ) * 1 + ((2 : ℕ) : ℤ) * 0 = 1 := by simp
  have hv := value_one_two_eq 1 2 one_pos two_pos (Nat.coprime_one_left 2)
    (h := -(1 / 12)) (by norm_num) (by norm_num) hPQ hε
  have hS := saddleSum_eq_rootSums (M := 1) (N := 2) one_pos two_pos (Nat.coprime_one_left 2)
    hPQ (h := -(1 / 12)) (by norm_num) (by norm_num)
  dsimp only at hv hS
  rw [show ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 by norm_num] at hv hS
  rw [dilogRatioIntegral_eq hb hε hε', hv hε', hS,
    show exp (-2 * Real.pi * I * ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) = -1 by
      rw [← exp_neg_pi_mul_I]; congr 1; push_cast; ring]
  simp only [sumNormSqCyclicDilog_two_saddle (Or.inl rfl),
    sumNormSqCyclicDilog_two_saddle (Or.inr rfl), BasicSanity.sumNormSqCyclicDilog_one]
  rw [Real.sinh_eq]
  congr 1
  rw [show (3 : ℝ) * (1 : ℕ) * (2 : ℕ) = 6 by norm_num]
  have : (√6 : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring_nf
  simp only [V]
  ring_nf

/-- The integral `I_{1,2}` at `b² = 1/2`. -/
theorem value_one_two_sqrt_half (ε : ℝ) (hε : 0 < ε)
    (hε' : ε < (√(1 / 2) + (√(1 / 2))⁻¹) / 2) :
    let V : ℝ := 2 * (dilog (exp (Real.pi * I / 3))).im
    value 1 2 (√(1 / 2)) ε =
      exp (5 * Real.pi * I / 24) * ((2 * Real.sinh (V / (4 * Real.pi)) : ℝ) : ℂ) := by
  intro V
  rw [← dilogRatioIntegral_sqrt_half ε hε hε', dilogRatioIntegral_eq (by positivity) hε hε',
    ← mul_assoc, ← exp_add, ← ofReal_pow, Real.sq_sqrt (by norm_num)]
  push_cast
  ring_nf
  simp

/-- At `b = 1` the integral `I_{A,B}` is a sum over the roots of `(-z) ^ A = (1 - z) ^ B`, for all
`0 < A < B`. -/
theorem value_at_one {A B : ℕ} (hA : 0 < A) (hAB : A < B) {h : ℝ}
    (hgen : ∀ w : ℂ, gluingFunction A B (exp (2 * Real.pi * w)) = 1 → ∀ k : ℤ, w.im - h ≠ k)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    value A B 1 ε = exp (Real.pi * I * ((B : ℂ) + 3 * A - 6) / 12) *
      ∑ᶠ w ∈ saddles A B 1 h,
        let z : ℂ := exp (2 * Real.pi * w)
        exp (I * B * rogersDilogAt z (2 * Real.pi * w) / (2 * Real.pi)) *
            (1 - z) ^ ((B : ℂ) / 4) *
            exp ((A * (2 * Real.pi * w - Real.pi * I) - B * log (1 - z)) * (5 - 2 * I * w) / 4) /
          (A + B * z / (1 - z)) := by
  have hs : ratS 1 1 = 1 := by simp [ratS]
  have hb : ratB 1 1 = 1 := by simp [ratB]
  have hv := FurtherTheorems.StateIntegral.value_eq_finsum_principal hA hAB one_pos one_pos
    (Nat.coprime_one_left 1) (P := 0) (Q := 1) (by norm_num) (h := h) (by simpa [hs] using hgen) hε
    (by rw [hb]; linarith)
  rw [hs, hb] at hv
  rw [hv, show (Real.pi : ℂ) * I * ((B : ℂ) + 3 * A * ((1 : ℕ) + (1 : ℕ) + 1) ^ 2 -
      6 * (1 : ℕ) * (1 : ℕ)) / (12 * (1 : ℕ) * (1 : ℕ)) =
      Real.pi * I * ((B : ℂ) + 3 * A - 6) / 12 + A * (2 * Real.pi * I) by push_cast; ring, exp_add,
    exp_nat_mul_two_pi_mul_I, ofReal_one, inv_one, mul_one, mul_one]
  congr 1
  refine finsum_congr fun w => finsum_congr fun hw => ?_
  have h1 : 1 - exp (2 * Real.pi * w) ≠ 0 :=
    sub_ne_zero.2 (ne_one_of_gluingFunction_eq_one (hA.trans hAB) (by simpa using hw.1)).symm
  have hD : cyclicDilogFull 1 (exp (2 * Real.pi * w)) (rootOfUnity 1 1) =
      1 - exp (2 * Real.pi * w) := by simp [cyclicDilogFull, rootOfUnity]
  have h2 := pow_ne_zero (2 * B) h1
  simp only [mul_one, div_one, stateSum_one_one, hD, Nat.cast_one]
  rw [mul_assoc ((A : ℂ) + _), ← mul_pow, ← pow_two, ← pow_mul,
    show (B : ℂ) * (2 + 1) * (2 + 1) / 4 = B / 4 + ((2 * B : ℕ) : ℂ) by push_cast; ring,
    cpow_add _ _ h1, cpow_natCast]
  field_simp
  ring_nf

/-- At `ω = 1` and a primitive root `ξ` only the root `1` contributes and the sum is `n`. -/
theorem sumNormSqCyclicDilog_at_one {n : ℕ} (hn : 0 < n) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ n) :
    sumNormSqCyclicDilog n 1 ξ = n := by
  rw [sumNormSqCyclicDilog, Finset.sum_eq_single_of_mem (1 : ℂ)
    ((Polynomial.mem_nthRootsFinset hn _).2 (one_pow n))]
  · rw [StateIntegral.norm_cyclicDilog_sq]
    simp only [mul_one]
    set P : ℝ := ∏ j ∈ Finset.Ico 1 n, ‖1 - ξ ^ j‖ ^ (2 * (j : ℝ) / n) with hP
    set P' : ℝ := ∏ j ∈ Finset.Ico 1 n, ‖1 - ξ ^ j‖ ^ (2 * ((n : ℝ) - j) / n) with hP'
    have hpos : ∀ j ∈ Finset.Ico 1 n, 0 < ‖1 - ξ ^ j‖ := fun j hj => by
      rw [Finset.mem_Ico] at hj
      exact norm_pos_iff.2 (sub_ne_zero.2 fun h => hξ.pow_ne_one_of_pos_of_lt (by omega) hj.2
        h.symm)
    have heq : P = P' := by
      refine Finset.prod_nbij' (n - ·) (n - ·) ?_ ?_ ?_ ?_ fun j hj => ?_
      any_goals (intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega)
      simp only [Finset.mem_Ico] at hj
      have hinv : ξ ^ (n - j) = conj (ξ ^ j) := by
        rw [← inv_eq_conj (by rw [norm_pow, hξ.norm'_eq_one hn.ne', one_pow])]
        exact eq_inv_of_mul_eq_one_left (by
          rw [← pow_add, Nat.sub_add_cancel hj.2.le, hξ.pow_eq_one])
      rw [show 1 - ξ ^ (n - j) = conj (1 - ξ ^ j) by rw [map_sub, map_one, hinv], norm_conj,
        Nat.cast_sub hj.2.le]
      ring_nf
    have hprod : P * P' = (n : ℝ) ^ 2 := by
      have h1 : ∏ j ∈ Finset.Ico 1 n, (1 - ξ ^ j) = (n : ℂ) := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        push_cast
        rw [← hξ.prod_one_sub_pow_eq_order, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
        simp only [add_comm]
      rw [hP, hP', ← Finset.prod_mul_distrib]
      calc _ = ∏ j ∈ Finset.Ico 1 n, ‖1 - ξ ^ j‖ ^ 2 := Finset.prod_congr rfl fun j hj => by
            rw [← Real.rpow_add (hpos j hj), ← Real.rpow_natCast]
            congr 1
            field_simp
            ring
        _ = _ := by rw [Finset.prod_pow, ← norm_prod, h1, Complex.norm_natCast]
    have h0 : 0 ≤ P := Finset.prod_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _
    have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  · intro x hx hx1
    have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨i, hi, rfl⟩ := hξ.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset hn _).1 hx)
    have hi0 : i ≠ 0 := by rintro rfl; exact hx1 (pow_zero ξ)
    rw [StateIntegral.norm_cyclicDilog_sq]
    refine Finset.prod_eq_zero (i := n - i) (Finset.mem_Ico.2 (by omega)) ?_
    rw [← pow_add, Nat.sub_add_cancel hi.le, hξ.pow_eq_one, sub_self, norm_zero,
      Real.zero_rpow]
    have : (0 : ℝ) < ((n - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - i)
    positivity

/-- Each term is `|D̸_n(x; ξ)| ^ 2 / |1 - x| ^ 2` for a root of unity `ξ`. -/
theorem sumNormSqCyclicDilog_eq_full {n : ℕ} (hn : 0 < n) {ω ξ : ℂ} (hξ : ξ ^ n = 1)
    (hω : ω ≠ 1) :
    sumNormSqCyclicDilog n ω ξ = ∑ x ∈ Polynomial.nthRootsFinset n ω,
      ‖cyclicDilogFull n x ξ‖ ^ 2 / ‖1 - x‖ ^ 2 := by
  refine Finset.sum_congr rfl fun x hx => ?_
  have h1 : ‖1 - x‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 fun e => hω (by
    rw [← (Polynomial.mem_nthRootsFinset hn _).1 hx, ← e, one_pow]))
  rw [DilogarithmSanity.cyclicDilogFull_eq n hn, hξ, mul_one, norm_mul, mul_pow,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 h1)]

/-- From one root to the next the summand obeys the functional equation of the cyclic
dilogarithm. -/
theorem sumNormSqCyclicDilog_step {n : ℕ} (hn : 0 < n) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ n) (x : ℂ) :
    (‖cyclicDilog n (ξ * x) ξ‖ ^ 2) ^ n * ‖1 - x ^ n‖ ^ 2 =
      (‖cyclicDilog n x ξ‖ ^ 2) ^ n * ‖1 - x‖ ^ (2 * n) := by
  have h := congrArg (fun z : ℂ => ‖z‖ ^ 2)
    (DilogarithmSanity.cyclicDilog_functional_equation hn hξ x)
  simp only [norm_mul, norm_pow, mul_pow, ← pow_mul] at h ⊢
  rw [mul_comm 2 n]
  exact h

/-- The truncated state sum of `I_{1,2}` at a root of `z`, `|z| = |1 - z| = 1`, has the modulus
`|D̸_n(u; q)| ^ 2` times the sum over the roots of `z`. -/
theorem norm_sum_summand {n : ℕ} (hn : 0 < n) {u q : ℂ} (hq : IsPrimitiveRoot q n) (hu : ‖u‖ = 1)
    (hu1 : u ^ n ≠ 1) (hω : ‖1 - u ^ n‖ = 1) :
    ‖∑ k ∈ Finset.range n, summand 1 2 u q k‖ =
      ‖cyclicDilogFull n u q‖ ^ 2 * sumNormSqCyclicDilog n (u ^ n) q⁻¹ := by
  rw [StateIntegral.sum_summand_eq_sumNormSqCyclicDilog hn hq hu hu1 hω, norm_mul, norm_mul,
    norm_pow, norm_exp, norm_real, Real.norm_eq_abs, abs_of_nonneg]
  · simp [Complex.neg_re, Complex.mul_re]
  · exact Finset.sum_nonneg fun x _ => by positivity

/-- At `ω = 1`, `ξ = 2` and order `2` the roots `± 1` give `1 + 3 = 4`. -/
theorem sumNormSqCyclicDilog_two_two : sumNormSqCyclicDilog 2 1 2 = 4 := by
  have h : Polynomial.nthRootsFinset 2 (1 : ℂ) = {1, -1} := by
    ext x
    rw [Polynomial.mem_nthRootsFinset two_pos, sq_eq_one_iff]
    simp
  rw [sumNormSqCyclicDilog, h, Finset.sum_pair (by norm_num)]
  simp only [StateIntegral.norm_cyclicDilog_sq]
  norm_num

/-- The three roots of `z ^ 2 = (1 - z) ^ 3`: one in `(2/5, 1/2)` and a conjugate pair, the
upper one with argument between `π/4` and `π/2` and outside the closed unit disc about `1`. -/
theorem exists_roots_two_three :
    ∃ r a c : ℝ, 0 < r ∧ 0 < a ∧ a < c ∧ 1 < ‖1 - (⟨a, c⟩ : ℂ)‖ ∧
      ∀ z : ℂ, gluingFunction 2 3 z = 1 ↔ z = r ∨ z = ⟨a, c⟩ ∨ z = conj (⟨a, c⟩ : ℂ) := by
  obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ := intermediate_value_Ioo (by norm_num : (2 / 5 : ℝ) ≤ 1 / 2)
    (by fun_prop : ContinuousOn (fun x : ℝ => x ^ 3 - 2 * x ^ 2 + 3 * x - 1) _)
    (show (0 : ℝ) ∈ Set.Ioo _ _ by norm_num)
  simp only at hr
  set a := (2 - r) / 2 with ha
  set c := √(r ^ 2 - 2 * r + 3 - a ^ 2) with hc
  have hc2 : c ^ 2 = r ^ 2 - 2 * r + 3 - a ^ 2 := Real.sq_sqrt (by rw [ha]; nlinarith)
  have hc1 : 1 < c := by
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [ha]
    nlinarith
  refine ⟨r, a, c, by linarith, by linarith, by linarith, ?_, fun z => ?_⟩
  · refine lt_of_lt_of_le (lt_of_lt_of_le hc1 (le_abs_self c)) ?_
    simpa using Complex.abs_im_le_norm (1 - (⟨a, c⟩ : ℂ))
  have h2a : (r : ℂ) + 2 * a = 2 := by
    rw [ha]; push_cast; ring
  have hac : (a : ℂ) ^ 2 + (c : ℂ) ^ 2 = (r : ℂ) ^ 2 - 2 * r + 3 := by
    exact_mod_cast (by linarith : a ^ 2 + c ^ 2 = r ^ 2 - 2 * r + 3)
  have hr' : (r : ℂ) ^ 3 - 2 * r ^ 2 + 3 * r - 1 = 0 := by exact_mod_cast hr
  rw [show (⟨a, c⟩ : ℂ) = a + c * I by apply Complex.ext <;> simp,
    ← sub_eq_zero (b := (r : ℂ)), ← sub_eq_zero (b := (a : ℂ) + c * I),
    ← sub_eq_zero (b := conj ((a : ℂ) + c * I)), ← mul_eq_zero, ← mul_eq_zero, map_add, map_mul,
    conj_ofReal, conj_ofReal, conj_I]
  have hfac : (z - r) * ((z - (a + c * I)) * (z - (a + c * -I))) =
      (-z) ^ 2 - (1 - z) ^ 3 := by
    linear_combination (-(z - r) * c ^ 2) * I_sq + (-(z ^ 2) + r * z) * h2a + (z - r) * hac
      - hr'
  rw [hfac, sub_eq_zero, gluingFunction]
  rcases eq_or_ne z 1 with rfl | hz
  · norm_num
  · rw [div_eq_one_iff_eq (pow_ne_zero 3 (sub_ne_zero.2 hz.symm))]

/-- With principal branches alone the summand of the evaluation of `I_{2,3}` depends on the band:
at `M = N = 1` the two generic values `h = -1/2` and `h = -1/8` give different sums, while the
integral does not depend on `h`. So the branch factor cannot be left out. -/
theorem principal_two_three_depends_on_band :
    let T : ℂ → ℂ := fun w =>
      exp (3 * I * rogersDilogAt (exp (2 * Real.pi * w)) (2 * Real.pi * w) / (2 * Real.pi)) *
          exp (27 / 4 * log (1 - exp (2 * Real.pi * w))) *
          stateSum 2 3 1 1 0 1 (exp (2 * Real.pi * w)) (exp (2 * Real.pi * w)) /
        ((2 + 3 * exp (2 * Real.pi * w) / (1 - exp (2 * Real.pi * w))) *
          cyclicDilogFull 1 (exp (2 * Real.pi * w)) (rootOfUnity 1 1) ^ 3 *
          cyclicDilogFull 1 (exp (2 * Real.pi * w)) (rootOfUnity 1 1) ^ 3)
    (∀ h ∈ ({-(1 / 2), -(1 / 8)} : Set ℝ), -1 < h ∧ h < 0 ∧
      ∀ w : ℂ, gluingFunction 2 3 (exp (2 * Real.pi * w)) = 1 → ∀ k : ℤ, w.im - h ≠ k) ∧
    ∑ᶠ w ∈ saddles 2 3 1 (-(1 / 2)), T w ≠ ∑ᶠ w ∈ saddles 2 3 1 (-(1 / 8)), T w := by
  intro T
  obtain ⟨r, a, c, hr, ha, hac, hn, hroots⟩ := exists_roots_two_three
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  set z₁ : ℂ := ⟨a, c⟩ with hz₁
  set w₀ : ℂ := ((Real.log r / (2 * Real.pi) : ℝ) : ℂ) with hw₀
  set w₁ : ℂ := log z₁ / (2 * Real.pi) with hw₁
  set w₂ : ℂ := conj w₁ with hw₂
  have h₁0 : z₁ ≠ 0 := fun h => ha.ne' (congrArg Complex.re h)
  have e₀ : exp (2 * Real.pi * w₀) = r := by
    rw [hw₀, show (2 : ℂ) * Real.pi * ((Real.log r / (2 * Real.pi) : ℝ) : ℂ) = (Real.log r : ℂ) by
      push_cast; field_simp, ← ofReal_exp, Real.exp_log hr]
  have e₁ : exp (2 * Real.pi * w₁) = z₁ := by
    rw [hw₁, show (2 : ℂ) * Real.pi * (log z₁ / (2 * Real.pi)) = log z₁ by field_simp,
      exp_log h₁0]
  have e₂ : exp (2 * Real.pi * w₂) = conj z₁ := by
    rw [hw₂, ← e₁, ← exp_conj]
    simp [map_ofNat]
  have i₀ : w₀.im = 0 := ofReal_im _
  have i₁ : 1 / 8 < w₁.im ∧ w₁.im < 1 / 4 := by
    have him : w₁.im = arg z₁ / (2 * Real.pi) := by
      rw [hw₁, show (2 : ℂ) * Real.pi = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
        div_ofReal_im, log_im]
    have h2 : |arg z₁| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl ha)
    have ht : Real.arctan (c / a) = arg z₁ := by
      rw [show c / a = Real.tan (arg z₁) by rw [tan_arg], Real.arctan_tan (abs_lt.1 h2).1
        (abs_lt.1 h2).2]
    have h4 : Real.pi / 4 < arg z₁ := by
      rw [← ht, ← Real.arctan_one]
      exact Real.arctan_strictMono ((one_lt_div ha).2 hac)
    rw [him, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    constructor <;> linarith [(abs_lt.1 h2).2]
  have i₂ : w₂.im = -w₁.im := conj_im _
  have hsol : ∀ w : ℂ, gluingFunction 2 3 (exp (2 * Real.pi * w)) = 1 ↔
      ∃ n : ℤ, w = w₀ + n * I ∨ w = w₁ + n * I ∨ w = w₂ + n * I := by
    intro w
    rw [hroots, ← e₀, ← e₂, ← e₁, exp_eq_exp_iff_exists_int, exp_eq_exp_iff_exists_int,
      exp_eq_exp_iff_exists_int, ← exists_or, ← exists_or]
    refine exists_congr fun n => or_congr ?_ (or_congr ?_ ?_) <;>
      constructor <;> intro h
    all_goals
      refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hπ) ?_
      rw [h]
      ring
  refine ⟨fun h hh => ?_, ?_⟩
  · rcases hh with rfl | rfl <;> refine ⟨by norm_num, by norm_num, fun w hw k hk => ?_⟩
    all_goals
      obtain ⟨n, rfl | rfl | rfl⟩ := (hsol w).1 hw <;>
        simp [i₀, i₂] at hk <;>
        rcases (by omega : (k - n ≤ -1 ∨ k - n = 0) ∨ 1 ≤ k - n) with (h0 | h0) | h0 <;>
        (first
          | have := (Int.cast_le (R := ℝ)).2 h0
          | have := congrArg (Int.cast : ℤ → ℝ) h0) <;>
        push_cast at this <;> linarith [i₁.1, i₁.2]
  have hband : ∀ (n : ℤ) (x : ℝ), 0 < x + n → x + n < 1 → 0 < x → x < 1 → n = 0 := by
    intro n x h1 h2 h3 h4
    have : -1 < n := by exact_mod_cast (by linarith : (-1 : ℝ) < n)
    have : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
    omega
  have hS : saddles 2 3 1 (-(1 / 2)) = {w₂, w₀, w₁} := by
    ext w
    simp only [saddles, ofReal_one, mul_one, one_mul, Set.mem_ofPred_eq, hsol, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨n, rfl | rfl | rfl⟩, h1, h2⟩ <;> simp [i₀, i₂] at h1 h2
      · obtain rfl := hband n (1 / 2) (by linarith) (by linarith) (by norm_num) (by norm_num)
        simp
      · obtain rfl := hband n (w₁.im + 1 / 2) (by linarith) (by linarith) (by linarith) (by linarith)
        simp
      · obtain rfl := hband n (1 / 2 - w₁.im) (by linarith) (by linarith) (by linarith) (by linarith)
        simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨0, by simp⟩, by linarith, by linarith⟩
      · exact ⟨⟨0, by simp⟩, by linarith, by linarith⟩
      · exact ⟨⟨0, by simp⟩, by linarith, by linarith⟩
  have hS' : saddles 2 3 1 (-(1 / 8)) = {w₂ + I, w₀, w₁} := by
    ext w
    simp only [saddles, ofReal_one, mul_one, one_mul, Set.mem_ofPred_eq, hsol, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨n, rfl | rfl | rfl⟩, h1, h2⟩ <;> simp [i₀, i₂] at h1 h2
      · obtain rfl := hband n (1 / 8) (by linarith) (by linarith) (by norm_num) (by norm_num)
        simp
      · obtain rfl := hband n (w₁.im + 1 / 8) (by linarith) (by linarith) (by linarith) (by linarith)
        simp
      · have hn1 := hband (n - 1) (9 / 8 - w₁.im) (by push_cast; linarith) (by push_cast; linarith)
          (by linarith) (by linarith)
        rw [show n = 1 by omega]
        simp
    · rintro (rfl | rfl | rfl)
      · refine ⟨⟨1, by simp⟩, ?_, ?_⟩ <;> simp [i₂] <;> linarith
      · exact ⟨⟨0, by simp⟩, by linarith, by linarith⟩
      · exact ⟨⟨0, by simp⟩, by linarith, by linarith⟩
  have d01 : w₀ ≠ w₁ := fun h => by
    have := congrArg Complex.im h
    rw [i₀] at this
    linarith
  have d2 : w₂ ∉ ({w₀, w₁} : Set ℂ) := by
    rintro (h | h) <;> have := congrArg Complex.im h <;> rw [i₂] at this <;> linarith
  have d2' : w₂ + I ∉ ({w₀, w₁} : Set ℂ) := by
    rintro (h | h) <;> have := congrArg Complex.im h <;>
      simp only [add_im, I_im, i₂, i₀] at this <;> linarith
  rw [hS, hS', finsum_mem_insert _ d2 (Set.toFinite _), finsum_mem_insert _ d2' (Set.toFinite _)]
  intro h
  have hT : T w₂ = T (w₂ + I) := add_right_cancel h
  set z := conj z₁ with hz
  have ez : exp (2 * Real.pi * (w₂ + I)) = z := by
    rw [mul_add, exp_add, e₂, exp_two_pi_mul_I, mul_one]
  have hnz : 1 < ‖1 - z‖ := by
    rw [hz, ← map_one (starRingEnd ℂ), ← map_sub, norm_conj]
    exact hn
  have hz1 : 1 - z ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  have hden : 2 + 3 * z / (1 - z) ≠ 0 := by
    rw [show 2 + 3 * z / (1 - z) = (2 + z) / (1 - z) by field_simp; ring]
    refine div_ne_zero (fun h2 => ?_) hz1
    have := congrArg Complex.re h2
    simp [hz, hz₁] at this
    linarith
  have hR : rogersDilogAt z (2 * Real.pi * (w₂ + I)) =
      rogersDilogAt z (2 * Real.pi * w₂) + Real.pi * I * log (1 - z) := by
    simp only [rogersDilogAt]
    ring
  have hD : cyclicDilogFull 1 z (rootOfUnity 1 1) = 1 - z := by
    simp [cyclicDilogFull, rootOfUnity]
  simp only [T, e₂, ez, stateSum_one_one, hD, hR, mul_one] at hT
  rw [div_left_inj' (mul_ne_zero (mul_ne_zero hden (pow_ne_zero 3 hz1)) (pow_ne_zero 3 hz1)),
    mul_left_inj' (exp_ne_zero _),
    show 3 * I * (rogersDilogAt z (2 * Real.pi * w₂) + Real.pi * I * log (1 - z)) /
        (2 * Real.pi) = 3 * I * rogersDilogAt z (2 * Real.pi * w₂) / (2 * Real.pi) +
          (-(3 / 2 : ℝ) : ℂ) * log (1 - z) by
      push_cast; field_simp; linear_combination (log (1 - z) * Real.pi) * I_sq,
    exp_add, left_eq_mul₀ (exp_ne_zero _)] at hT
  have := congrArg (‖·‖) hT
  simp only [norm_exp, norm_one, Real.exp_eq_one_iff] at this
  simp [log_re] at this
  rcases this with h | h | h
  exacts [hz1 h, hnz.ne' h, by linarith]

end StateIntegral.BasicSanity

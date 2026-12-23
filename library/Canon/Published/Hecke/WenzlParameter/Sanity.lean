/-
Tests for the parameters of Wenzl's Markov traces.
-/
import Canon.Hecke.MarkovParameter
import Canon.Lemmas.Hecke.MarkovExistence
import Canon.Lemmas.Hecke.Tower
import Canon.Published.Hecke.WenzlParameter
import Mathlib

/-!
# Tests for the parameters of Wenzl's Markov traces

* The two parameters belong to the same Markov trace, which exists and is unique.
* For `N = 1` the trace is the character `g ↦ q`.  For `N = 2` the weight is `q / (1 + q) ^ 2`, the
  inverse of the Jones index, and the trace vanishes on the relation of the Temperley–Lieb algebra.
* In balanced quantum integers the weight is `[N - 1] / ([2] [N])`.
* Values at `q = 2`, at `q = 1` and at the roots of unity of the levels `1` and `2`.
-/

namespace Published.Hecke

namespace WenzlParameterSanity

open HeckeAlgebraB

variable {F : Type*} [Field F] {q : F} {N : ℕ}

/-- The parameter as a quotient, for `q ≠ 1`. -/
theorem wenzlParameter_eq_div (hq : q ≠ 1) :
    wenzlParameter q N = q ^ N * (q - 1) / (q ^ N - 1) := by
  rw [wenzlParameter, quantumInteger, if_neg hq, zpow_natCast, div_div_eq_mul_div]

/-- Property. The two parameters belong to the same trace: `z = q - (1 + q) η`. -/
theorem wenzlParameter_eq_sub (hq : q ≠ 1) (h2 : 1 + q ≠ 0) (hN : q ^ N ≠ 1) :
    wenzlParameter q N = q - (1 + q) * wenzlWeight q N := by
  have h1 : q ^ N - 1 ≠ 0 := sub_ne_zero.2 hN
  have h3 : 1 - q ^ N ≠ 0 := sub_ne_zero.2 hN.symm
  rw [wenzlParameter_eq_div hq, wenzlWeight]
  field_simp
  ring

/-- Property. For every `N` there is exactly one Markov trace with the weight `η`, and its value on
a generator is the parameter `z`. -/
theorem existsUnique_isMarkovTrace (hq : q ≠ 1) (h2 : 1 + q ≠ 0) (hN : q ^ N ≠ 1) :
    ∃! tr : Limit F (q - 1) q →ₗ[F] F, IsMarkovTraceWithParameter q (wenzlParameter q N) tr ∧
      tr (toLimit (q - 1) q 2 (idem q 0)) = wenzlWeight q N := by
  obtain ⟨tr, ⟨h, hη⟩, huniq⟩ := existsUnique_isMarkovTrace_weight h2 (wenzlWeight q N)
  refine ⟨tr, ⟨⟨h, fun n x => ?_⟩, hη⟩, fun tr' h' => huniq tr' ⟨h'.1.1, h'.2⟩⟩
  obtain ⟨η, hη'⟩ := h.2.2
  have h0 := hη' 0 1
  rw [map_one, one_mul, h.1, mul_one] at h0
  rw [wenzlParameter_eq_sub hq h2 hN, ← apply_mul_idem_iff_apply_mul_T h2, hη' n x, ← h0]
  exact congrArg (· * _) hη

/-- Value. For `N = 1` the weight is `0` and the parameter is `q`, as for the character `g ↦ q`. -/
theorem wenzlWeight_one : wenzlWeight q 1 = 0 ∧ wenzlParameter q 1 = q := by
  by_cases hq : q = 1
  · simp [wenzlWeight, wenzlParameter, quantumInteger, hq]
  · simp [wenzlWeight, wenzlParameter, quantumInteger, hq, sub_ne_zero.2 hq]

/-- Value. For `N = 2` the weight is `q / (1 + q) ^ 2`, the inverse of the Jones index. -/
theorem wenzlWeight_two (hq : q ≠ 1) (h2 : 1 + q ≠ 0) : wenzlWeight q 2 = q / (1 + q) ^ 2 := by
  have h1 : 1 - q ≠ 0 := sub_ne_zero.2 hq.symm
  rw [wenzlWeight, show 1 - q ^ 2 = (1 - q) * (1 + q) by ring]
  field_simp

/-- Value. In balanced quantum integers, with `q = u ^ 2`, the weight is `[N - 1] / ([2] [N])`. -/
theorem wenzlWeight_sq (u : F) (hu : u ≠ 0) (h1 : u - u⁻¹ ≠ 0) :
    wenzlWeight (u ^ 2) (N + 1) =
      ((u ^ N - u⁻¹ ^ N) / (u - u⁻¹)) /
        ((u + u⁻¹) * ((u ^ (N + 1) - u⁻¹ ^ (N + 1)) / (u - u⁻¹))) := by
  have h3 : 1 + u ^ 2 = u * (u + u⁻¹) := by field_simp; ring
  have h4 : 1 - (u ^ 2) ^ (N + 1) = -(u ^ (N + 1) * (u ^ (N + 1) - u⁻¹ ^ (N + 1))) := by
    rw [mul_sub, ← mul_pow, ← mul_pow, mul_inv_cancel₀ hu]; ring
  have h5 : u ^ 2 - (u ^ 2) ^ (N + 1) = -(u * u ^ (N + 1) * (u ^ N - u⁻¹ ^ N)) := by
    have h : u ^ N * u⁻¹ ^ N = 1 := by rw [← mul_pow, mul_inv_cancel₀ hu, one_pow]
    linear_combination (-u ^ 2) * h
  have h6 : u * u ^ (N + 1) ≠ 0 := mul_ne_zero hu (pow_ne_zero _ hu)
  rw [wenzlWeight, h3, h4, h5, mul_neg, neg_div_neg_eq,
    show u * (u + u⁻¹) * (u ^ (N + 1) * (u ^ (N + 1) - u⁻¹ ^ (N + 1))) =
      u * u ^ (N + 1) * ((u + u⁻¹) * (u ^ (N + 1) - u⁻¹ ^ (N + 1))) by ring,
    mul_div_mul_left _ _ h6, ← mul_div_assoc, div_div_div_cancel_right₀ h1]

/-- Value. At `q = 2` and `N = 3` the weight is `2 / 7` and the parameter is `8 / 7`. -/
theorem wenzlWeight_two_three :
    wenzlWeight (2 : ℚ) 3 = 2 / 7 ∧ wenzlParameter (2 : ℚ) 3 = 8 / 7 := by
  constructor
  · norm_num [wenzlWeight]
  · norm_num [wenzlParameter, quantumInteger]

/-- Value. At `q = 1` the parameter is `1 / N`, the value of the trace on a transposition of the
tensor factors of the powers of an `N`-dimensional space. -/
theorem wenzlParameter_one_left : wenzlParameter (1 : F) N = 1 / N := by
  simp [wenzlParameter, quantumInteger]

/-- Value. For `N = 2` at the level `2`, where `q = exp (2 π i / 4) = i`, the weight is `1 / 2`. -/
theorem wenzlWeight_I : wenzlWeight Complex.I 2 = 1 / 2 := by
  have h : 1 + Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.im h
  rw [wenzlWeight, Complex.I_sq]
  field_simp
  ring

/-- Value. For `N = 2` at the level `1`, where `q` is a primitive third root of unity, the weight
is `1`. -/
theorem wenzlWeight_three (h : IsPrimitiveRoot q 3) : wenzlWeight q 2 = 1 := by
  have h1 : q ≠ 1 := h.ne_one (by norm_num)
  have h0 : q ≠ 0 := h.ne_zero (by norm_num)
  have h3 : 1 + q = -q ^ 2 := by
    have := h.geom_sum_eq_zero (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
    linear_combination this
  have h2 : 1 + q ≠ 0 := by
    rw [h3]
    exact neg_ne_zero.2 (pow_ne_zero _ h0)
  rw [wenzlWeight_two h1 h2, h3, neg_sq, ← pow_mul, pow_succ, h.pow_eq_one, one_mul, div_self h0]

/-- Property. For `N = 2` a Markov trace with the weight `η` vanishes on the element
`e₁ e₂ e₁ - q / (1 + q) ^ 2 e₁`, which is `0` in the Temperley–Lieb algebra. -/
theorem apply_temperleyLieb (hq : q ≠ 1) (h2 : 1 + q ≠ 0) {tr : Limit F (q - 1) q →ₗ[F] F}
    (h : IsMarkovTrace q tr) (hη : tr (toLimit (q - 1) q 2 (idem q 0)) = wenzlWeight q 2) :
    tr (toLimit (q - 1) q 3
      (idem q 0 * idem q 1 * idem q 0 - (q / (1 + q) ^ 2) • idem q 0)) = 0 := by
  have h3 : toLimit (q - 1) q 3 (idem q 0) = toLimit (q - 1) q 2 (idem q 0) := by
    rw [← toLimit_incl (q - 1) q (by norm_num : 2 ≤ 3)]
    simp [idem, incl_T]
  obtain ⟨η, hm⟩ := h.2.2
  have h0 := hm 0 1
  rw [map_one, one_mul, h.1, mul_one] at h0
  obtain rfl : η = wenzlWeight q 2 := h0.symm.trans hη
  have h4 : tr (toLimit (q - 1) q 3 (idem q 0 * idem q 1 * idem q 0)) =
      wenzlWeight q 2 * wenzlWeight q 2 := by
    have h5 : idem q 0 * idem q 0 = (idem q 0 : HeckeAlgebraB F (q - 1) q 3) :=
      Quadratic.idemOf_mul_self h2 (T_mul_self (q - 1) q 0)
    rw [map_mul, h.2.1, ← map_mul, ← mul_assoc, h5, map_mul, h3]
    exact (hm 1 (idem q 0)).trans (congrArg _ hη)
  rw [map_sub, map_smul, map_sub, map_smul, h4, h3, hη, ← wenzlWeight_two hq h2, smul_eq_mul,
    sub_self]

end WenzlParameterSanity

end Published.Hecke

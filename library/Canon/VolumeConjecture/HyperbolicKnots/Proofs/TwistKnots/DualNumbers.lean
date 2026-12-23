import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.ColourSymmetry
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.SineFactor
import Mathlib.Algebra.DualNumber

/-!
# The variable of the coloured Jones polynomials near a root of unity

The coloured Jones polynomial of a knot divided by that of the circle is a quotient `0 / 0` at the
root of unity of Kashaev's invariant.  So the variable is `exp (π i / (2 N) + ε)` with `ε ^ 2 = 0`.

## Main definitions

* `KashaevVolumeConjecture.TwistKnots.dualExp`: the powers of the variable.
* `KashaevVolumeConjecture.TwistKnots.dualUnit`: the variable.

## Main results

* `KashaevVolumeConjecture.TwistKnots.prod_turned_mul_prod_inv`: a term of a colour coefficient is a
  term of the symmetric sum up to sums of cotangents in the direction of `ε`.
-/

open Complex DualNumber TrivSqZeroExt Finset
open scoped Real

noncomputable section

namespace KashaevVolumeConjecture.TwistKnots

variable {N : ℕ}

/-- The dual number `1 + a ε`. -/
def nearOne (a : ℂ) : ℂ[ε] := inl 1 + inr a

/-- The value of `exp (a t)` at `t = π i / (2 N) + ε`. -/
def dualExp (N : ℕ) (a : ℂ) : ℂ[ε] := inl (cexp (a * (π * I / (2 * N)))) * nearOne a

/-- The dual numbers near one multiply by adding their parts at `ε`. -/
theorem nearOne_add (a b : ℂ) : nearOne (a + b) = nearOne a * nearOne b := by
  ext <;> simp [nearOne, add_comm]

/-- The dual number near one without a part at `ε` is one. -/
theorem nearOne_zero : nearOne 0 = 1 := by
  ext <;> simp [nearOne]

/-- The dual number near one of a sum is a product. -/
theorem nearOne_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    nearOne (∑ i ∈ s, f i) = ∏ i ∈ s, nearOne (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nearOne_zero]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, nearOne_add, ih]

/-- The product with a dual number near one. -/
theorem mul_nearOne (x : ℂ[ε]) (a : ℂ) : x * nearOne a = x + inr (x.fst * a) := by
  ext <;> simp [nearOne, add_comm]

/-- The exponential of a sum. -/
theorem dualExp_add (a b : ℂ) : dualExp N (a + b) = dualExp N a * dualExp N b := by
  rw [dualExp, dualExp, dualExp, nearOne_add, add_mul, exp_add, inl_mul]
  ring

/-- The exponential at zero. -/
theorem dualExp_zero : dualExp N 0 = 1 := by
  simp [dualExp, nearOne_zero]

/-- The variable at `t = π i / (2 N) + ε`. -/
def dualUnit (N : ℕ) : ℂ[ε]ˣ where
  val := dualExp N 1
  inv := dualExp N (-1)
  val_inv := by rw [← dualExp_add, add_neg_cancel, dualExp_zero]
  inv_val := by rw [← dualExp_add, neg_add_cancel, dualExp_zero]

/-- The powers of the variable are exponentials. -/
theorem val_dualUnit_zpow (n : ℤ) : ((dualUnit N ^ n : ℂ[ε]ˣ) : ℂ[ε]) = dualExp N n := by
  induction n with
  | zero => simp [dualExp_zero]
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    push_cast
    rw [dualExp_add]
    rfl
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    push_cast
    rw [sub_eq_add_neg, dualExp_add]
    rfl

/-- The variable has order `4 N`, up to `ε`. -/
theorem dualExp_natCast_mul (hN : N ≠ 0) (k : ℤ) :
    dualExp N (N * k) = inl (I ^ k) * nearOne (N * k) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [dualExp, show (N : ℂ) * k * (π * I / (2 * N)) = k * (π / 2 * I) by field_simp,
    exp_int_mul, exp_pi_div_two_mul_I]

/-- The first part of the exponential is its value. -/
theorem fst_dualExp (a : ℂ) : (dualExp N a).fst = cexp (a * (π * I / (2 * N))) := by
  simp [dualExp, nearOne]

/-- The second part of the exponential is its derivative. -/
theorem snd_dualExp (a : ℂ) : (dualExp N a).snd = a * cexp (a * (π * I / (2 * N))) := by
  simp [dualExp, nearOne, mul_comm]

/-- The symmetric factor as a sum of exponentials. -/
theorem turned_dualUnit (m : ℕ) :
    turned (dualUnit N) N m = dualExp N (2 * m - N) + dualExp N (N - 2 * m) := by
  rw [turned, val_dualUnit_zpow, val_dualUnit_zpow]
  push_cast
  rfl

/-- The antisymmetric factor as a difference of exponentials. -/
theorem brace_dualUnit (m : ℕ) :
    brace (dualUnit N) m = dualExp N (2 * m) - dualExp N (-(2 * m)) := by
  rw [brace, val_dualUnit_zpow, val_dualUnit_zpow]
  push_cast
  rfl

/-- The value of the symmetric factor is a sine. -/
theorem fst_turned (hN : N ≠ 0) (m : ℕ) :
    (turned (dualUnit N) N m).fst = ((2 * Real.sin (π * m / N) : ℝ) : ℂ) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [turned_dualUnit, fst_add, fst_dualExp, fst_dualExp]
  have h1 : (2 * m - N : ℂ) * (π * I / (2 * N)) = (π * m / N - π / 2) * I := by field_simp
  have h2 : (N - 2 * m : ℂ) * (π * I / (2 * N)) = -(π * m / N - π / 2) * I := by field_simp; ring
  rw [h1, h2, ← two_cos, cos_sub_pi_div_two]
  push_cast
  rfl

/-- The two factors agree up to a cotangent in the direction of `ε`. -/
theorem brace_eq_turned {m : ℕ} (h0 : 0 < m) (hm : m < N) : brace (dualUnit N) m =
    inl I * turned (dualUnit N) N m * nearOne (-(I * N * (Real.cot (π * m / N) : ℝ))) := by
  have hN : N ≠ 0 := by omega
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hs : Real.sin (π * m / N) ≠ 0 := by
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    rw [div_lt_iff₀ hN0]
    gcongr
  have h1 : dualExp N (2 * m - N) = dualExp N (2 * m) * (inl (-I) * nearOne (-N)) := by
    have := dualExp_natCast_mul hN (-1)
    simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, zpow_neg_one, inv_I] at this
    rw [sub_eq_add_neg, dualExp_add, this]
  have h2 : dualExp N (N - 2 * m) = dualExp N (-(2 * m)) * (inl I * nearOne N) := by
    have := dualExp_natCast_mul hN 1
    simp only [Int.cast_one, mul_one, zpow_one] at this
    rw [sub_eq_neg_add, dualExp_add, this]
  have e : (2 * m : ℂ) * (π * I / (2 * N)) = ((π * m / N : ℝ) : ℂ) * I := by
    push_cast
    field_simp
  have e' : (-(2 * m) : ℂ) * (π * I / (2 * N)) = -((π * m / N : ℝ) : ℂ) * I := by
    rw [neg_mul, e, neg_mul]
  have hcos := two_cos ((π * m / N : ℝ) : ℂ)
  have hsin := two_sin ((π * m / N : ℝ) : ℂ)
  have hcot : (Real.cot (π * m / N) : ℂ) * (Real.sin (π * m / N) : ℝ) =
      (Real.cos (π * m / N) : ℝ) := by
    rw [← ofReal_mul, Real.cot_eq_cos_div_sin, div_mul_cancel₀ _ hs]
  rw [ofReal_sin, ofReal_cos] at hcot
  rw [turned_dualUnit, brace_dualUnit, h1, h2]
  generalize (Real.cot (π * m / N) : ℂ) = t at *
  generalize ((π * m / N : ℝ) : ℂ) = θ at *
  have hI := I_mul_I
  ext
  · simp only [fst_sub, fst_mul, fst_add, fst_inl, fst_inr, fst_dualExp, nearOne, e, e', add_zero,
      mul_one]
    linear_combination (cexp (θ * I) - cexp (-θ * I)) * hI
  · simp only [snd_sub, DualNumber.snd_mul, fst_mul, fst_add, snd_add, fst_inl, fst_inr, snd_inl,
      snd_inr, fst_dualExp, snd_dualExp, nearOne, e, e', add_zero, zero_add, mul_one, zero_mul]
    linear_combination 2 * m * (cexp (θ * I) + cexp (-θ * I)) * hI +
      I * I * N * (-t * hsin + 2 * hcot + hcos)

/-- The value of the symmetric factor does not vanish between `0` and `N`. -/
theorem fst_turned_ne_zero {m : ℕ} (h0 : 0 < m) (hm : m < N) :
    (turned (dualUnit N) N m).fst ≠ 0 := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  rw [fst_turned (by omega), ofReal_ne_zero]
  refine mul_ne_zero two_ne_zero (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
  rw [div_lt_iff₀ hN0]
  gcongr

/-- The inverses of the two factors. -/
theorem inv_brace {m : ℕ} (h0 : 0 < m) (hm : m < N) : (brace (dualUnit N) m)⁻¹ =
    inl (-I) * (turned (dualUnit N) N m)⁻¹ * nearOne (I * N * (Real.cot (π * m / N) : ℝ)) := by
  have h1 := TrivSqZeroExt.mul_inv_cancel (fst_turned_ne_zero h0 hm)
  set a : ℂ := I * N * (Real.cot (π * m / N) : ℝ)
  set x := turned (dualUnit N) N m
  have h2 : brace (dualUnit N) m * (inl (-I) * x⁻¹ * nearOne a) = 1 := by
    have hI : (inl I * inl (-I) : ℂ[ε]) = 1 := by rw [← inl_mul, mul_neg, I_mul_I, neg_neg, inl_one]
    have ha : nearOne (-a) * nearOne a = 1 := by rw [← nearOne_add, neg_add_cancel, nearOne_zero]
    rw [brace_eq_turned h0 hm]
    linear_combination (x * x⁻¹ * nearOne (-a) * nearOne a) * hI + x * x⁻¹ * ha + h1
  have h3 : (brace (dualUnit N) m).fst ≠ 0 := fun h => by
    have := congrArg fst h2
    rw [fst_mul, h, zero_mul, fst_one] at this
    exact zero_ne_one this
  exact left_inv_eq_right_inv (TrivSqZeroExt.inv_mul_cancel h3) h2

/-- A product of inverses. -/
theorem prod_inv_brace {n : ℕ} (hn : n < N) : ∏ m ∈ range n, (brace (dualUnit N) (m + 1))⁻¹ =
    inl ((-I) ^ n) * (∏ m ∈ range n, (turned (dualUnit N) N (m + 1))⁻¹) *
      nearOne (I * N * cotSum N n) := by
  have h : ∀ m ∈ range n, (brace (dualUnit N) (m + 1))⁻¹ =
      inl (-I) * (turned (dualUnit N) N (m + 1))⁻¹ *
        nearOne (I * N * (Real.cot (π * (m + 1) / N) : ℝ)) := fun m hm => by
    have := mem_range.1 hm
    rw [inv_brace (by omega) (by omega)]
    push_cast
    rfl
  rw [prod_congr rfl h, prod_mul_distrib, prod_mul_distrib, prod_const, card_range, ← nearOne_sum,
    ← mul_sum, cotSum, ofReal_sum, inl_pow]

/-- The terms of the sum over the inner colours near the root of unity. -/
def dualTerm (N c i : ℕ) : ℂ[ε] := colourTerm (dualUnit N) N (brace (dualUnit N))⁻¹ c i

/-- **A term of a colour coefficient** and the term of the symmetric sum. -/
theorem prod_turned_mul_prod_inv {c i : ℕ} (h : c + i < N) :
    (∏ m ∈ range c, turned (dualUnit N) N (i + m + 1) ^ 2) *
        ∏ m ∈ range c, (brace (dualUnit N) (m + 1))⁻¹ =
      inl ((-I) ^ c) * dualTerm N c i * nearOne (I * N * (cotSum N c - 2 * cotSum N i)) := by
  set t : ℕ → ℂ[ε] := fun m => turned (dualUnit N) N (m + 1)
  have hP : ∀ n < N, (∏ m ∈ range n, t m) * ∏ m ∈ range n, (t m)⁻¹ = 1 := fun n hn => by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun m hm => ?_
    have := mem_range.1 hm
    exact TrivSqZeroExt.mul_inv_cancel (fst_turned_ne_zero (by omega) (by omega))
  have h1 := prod_range_add t i c
  have h2 := prod_range_add t c i
  rw [add_comm i c] at h1
  have hc := hP c (by omega)
  have hi := hP i (by omega)
  simp only [dualTerm, colourTerm, Pi.inv_apply]
  rw [prod_pow, prod_pow, prod_mul_distrib, prod_inv_brace (by omega), prod_inv_brace (by omega)]
  set C : ℂ := (cotSum N c : ℂ)
  set S : ℂ := (cotSum N i : ℂ)
  have hn : nearOne (I * N * C) = nearOne (I * N * S) ^ 2 * nearOne (I * N * (C - 2 * S)) := by
    rw [pow_two, ← nearOne_add, ← nearOne_add]
    ring_nf
  have hs : ((-1) ^ i * inl ((-I) ^ i) ^ 2 : ℂ[ε]) = 1 := by
    rw [inl_pow, ← pow_mul, mul_comm i 2, pow_mul, neg_sq, I_sq, ← inl_pow, inl_neg, inl_one,
      ← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hA : ∏ m ∈ range c, turned (dualUnit N) N (i + m + 1) = (∏ m ∈ range i, (t m)⁻¹) *
      (∏ m ∈ range c, t m) * ∏ m ∈ range i, turned (dualUnit N) N (c + m + 1) := by
    linear_combination (∏ m ∈ range i, (t m)⁻¹) * (h2 - h1) -
      (∏ m ∈ range c, turned (dualUnit N) N (i + m + 1)) * hi
  rw [hn]
  generalize (∏ m ∈ range c, turned (dualUnit N) N (i + m + 1)) = A at *
  generalize (∏ m ∈ range i, turned (dualUnit N) N (c + m + 1)) = B at *
  generalize nearOne (I * N * S) = n
  generalize nearOne (I * N * (C - 2 * S)) = n'
  generalize (inl ((-I) ^ c) : ℂ[ε]) = u
  generalize (inl ((-I) ^ i) : ℂ[ε]) = v at *
  linear_combination u * n ^ 2 * n' * ((A + (∏ m ∈ range i, (t m)⁻¹) * (∏ m ∈ range c, t m) * B) *
    (∏ m ∈ range c, (t m)⁻¹) * hA + (∏ m ∈ range i, (t m)⁻¹) ^ 2 * (∏ m ∈ range c, t m) * B ^ 2 *
      (hc - hs))

end KashaevVolumeConjecture.TwistKnots

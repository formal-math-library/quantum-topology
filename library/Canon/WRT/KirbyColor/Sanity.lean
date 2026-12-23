/-
Tests for the Kirby colour.
-/
import Canon.WRT.KirbyColor
import Canon.Lemmas.WRT.ChebyshevSum
import Canon.Lemmas.WRT.ChebyshevSumOdd
import Canon.Lemmas.WRT.ChebyshevQInt
import Canon.Lemmas.WRT.ChebyshevBasis
import Canon.Lemmas.WRT.TwistedSum
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace WRT.KirbyColorSanity

open Polynomial WRT

/-- Degenerate case. At the levels `0` and `1` the sum is empty and the Kirby colour is `0`. -/
theorem kirbyColor_zero_one :
    ∀ (R : Type) [CommRing R] (A : Rˣ), kirbyColor A 0 = 0 ∧ kirbyColor A 1 = 0 := by
  intro R _ A
  constructor <;> simp [kirbyColor]

/-- Value. `ω_2 = 1`: at level `2` only the trivial colour `e_0 = 1` occurs. -/
theorem kirbyColor_two : ∀ (R : Type) [CommRing R] (A : Rˣ), kirbyColor A 2 = 1 := by
  intro R _ A
  simp [kirbyColor]

/-- Value. `ω_3 = 1 + δ z` with `δ = -A² - A⁻²` the value of a loop. -/
theorem kirbyColor_three :
    ∀ (R : Type) [CommRing R] (A : Rˣ),
      kirbyColor A 3 = 1 + C (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) * X := by
  intro R _ A
  simp [kirbyColor, Finset.sum_range_succ]

/-- Value. `ω_4 = 1 + δ z + (δ² - 1)(z² - 1)`. -/
theorem kirbyColor_four :
    ∀ (R : Type) [CommRing R] (A : Rˣ),
      kirbyColor A 4 = 1 + C (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) * X
        + C ((-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) ^ 2 - 1) * (X ^ 2 - 1) := by
  intro R _ A
  have h2 : Chebyshev.S R ((2 : ℕ) : ℤ) = X ^ 2 - 1 := by
    simpa using Chebyshev.S_two R
  have h1 : Chebyshev.S R ((1 : ℕ) : ℤ) = X := by simp
  have h0 : Chebyshev.S R ((0 : ℕ) : ℤ) = 1 := by simp
  simp only [kirbyColor, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    show 4 - 1 = 3 from rfl, h0, h1, h2]
  simp

/-- Property. Passing from level `r + 1` to level `r + 2` adds the term `(-1)^r [r+1] e_r`: the
coefficient of `e_i` in the Kirby colour is `⟨e_i⟩ = (-1)^i [i+1]`, with the quantum integer taken
at `A²`. -/
theorem kirbyColor_succ :
    ∀ (R : Type) [CommRing R] (A : Rˣ) (r : ℕ),
      kirbyColor A (r + 2) = kirbyColor A (r + 1)
        + C ((-1) ^ r * QuantumGroup.qInt (A ^ 2) ((r : ℤ) + 1)) * Chebyshev.S R r := by
  intro R _ A r
  have h := eval_S_neg_qInt_two (A ^ 2) r
  simp only [kirbyColor, show r + 2 - 1 = r + 1 from rfl, show r + 1 - 1 = r from rfl,
    Finset.sum_range_succ, h]

/-- Property. The Kauffman bracket of the unknot coloured by the Kirby colour, that is the value
of `ω_r` at `-A² - A⁻²`, is `∑_{i=0}^{r-2} [i+1]²`. -/
theorem eval_kirbyColor_loop :
    ∀ (R : Type) [CommRing R] (A : Rˣ) (r : ℕ),
      (kirbyColor A r).eval (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ))
        = ∑ i ∈ Finset.range (r - 1), QuantumGroup.qInt (A ^ 2) ((i : ℤ) + 1) ^ 2 := by
  intro R _ A r
  simp only [kirbyColor, eval_finsetSum, eval_mul, eval_C]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_S_neg_qInt_two (A ^ 2) i]
  have : ((-1 : R) ^ i) * (-1) ^ i = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  generalize QuantumGroup.qInt (A ^ 2) ((i : ℤ) + 1) = x
  linear_combination x ^ 2 * this

/-- Property (the Kirby colour kills the non-trivial colours). Let `A` be a primitive `4r`-th
root of unity in a domain and `1 ≤ j ≤ r - 2`. Encircling a strand coloured by `e_j` with a loop
multiplies the bracket by `-A^(2j+2) - A^(-2j-2)`; the Kirby colour `ω_r` vanishes at this
value. -/
theorem eval_kirbyColor_eq_zero :
    ∀ (R : Type) [CommRing R] [IsDomain R] (A : Rˣ) (r j : ℕ),
      IsPrimitiveRoot (A : R) (4 * r) → 1 ≤ j → j + 2 ≤ r →
        (kirbyColor A r).eval (-((A ^ (2 * j + 2) : Rˣ) : R) - ((A ^ (2 * j + 2))⁻¹ : Rˣ)) = 0 := by
  intro R _ _ A r j hA hj hjr
  have hAB : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  have h := sum_eval_S_mul_eval_S_eq_zero hA hAB hj hjr
  simp only [kirbyColor, eval_finsetSum, eval_mul, eval_C]
  have e1 : (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) = -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 := by
    simp
  have e2 : (-((A ^ (2 * j + 2) : Rˣ) : R) - ((A ^ (2 * j + 2))⁻¹ : Rˣ))
      = -(A : R) ^ (2 * j + 2) - ((A⁻¹ : Rˣ) : R) ^ (2 * j + 2) := by
    simp
  rw [e1, e2]
  exact h

/-- Property (value on the unknot at a root of unity). For a primitive `4r`-th root of unity `A`
in a domain, `r ≥ 2`, the bracket `⟨ω_r⟩` of the unknot coloured by the Kirby colour satisfies
`(A² - A⁻²)² ⟨ω_r⟩ = -2r`. -/
theorem sq_mul_eval_kirbyColor_loop :
    ∀ (R : Type) [CommRing R] [IsDomain R] (A : Rˣ) (r : ℕ),
      IsPrimitiveRoot (A : R) (4 * r) → 2 ≤ r →
        (((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) ^ 2
          * (kirbyColor A r).eval (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) = -2 * (r : R) := by
  intro R _ _ A r hA hr
  have hAB : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  have h := sq_mul_sum_eval_S_sq hA hAB hr
  simp only [kirbyColor, eval_finsetSum, eval_mul, eval_C]
  have e1 : (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) = -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 := by
    simp
  have e3 : (((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) = (A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 := by
    simp
  rw [e1, e3]
  simpa only [sq] using h

/-- Example. At a primitive twelfth root of unity, the case `r = 3`, a loop has the value `-1`
and the Kirby colour is `ω_3 = 1 - z`. -/
theorem kirbyColor_three_of_isPrimitiveRoot :
    ∀ (R : Type) [CommRing R] [IsDomain R] (A : Rˣ),
      IsPrimitiveRoot (A : R) 12 → kirbyColor A 3 = 1 - X := by
  intro R _ _ A hA
  have hAB : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  have h6 : (A : R) ^ 6 = -1 :=
    pow_two_mul_eq_neg_one (r := 3) (by simpa using hA) (by norm_num)
  have h4 : (A : R) ^ 4 ≠ 1 := hA.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  -- `A⁴ - A² + 1 = 0`
  have hcyc : (A : R) ^ 4 - (A : R) ^ 2 + 1 = 0 := by
    have hfac : ((A : R) ^ 2 + 1) * ((A : R) ^ 4 - (A : R) ^ 2 + 1) = 0 := by
      linear_combination h6
    rcases mul_eq_zero.1 hfac with h | h
    · exfalso
      apply h4
      have : (A : R) ^ 2 = -1 := by linear_combination h
      calc (A : R) ^ 4 = ((A : R) ^ 2) ^ 2 := by ring
        _ = 1 := by rw [this]; norm_num
    · exact h
  have hloop : -((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ) = -1 := by
    have e : -((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)
        = -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 := by simp
    rw [e]
    have hB2 : (A : R) ^ 2 * ((A⁻¹ : Rˣ) : R) ^ 2 = 1 := by rw [← mul_pow, hAB, one_pow]
    linear_combination (-((A⁻¹ : Rˣ) : R) ^ 2) * hcyc + ((A : R) ^ 2 - 1) * hB2
  rw [kirbyColor_three R A, hloop]
  simp [sub_eq_add_neg]

/-- Non-example. Away from roots of unity the Kirby colour does not kill: over `ℚ` with `A = 1`
a loop has the value `-2`, and `ω_3 = 1 - 2z` takes the value `5` there. -/
theorem eval_kirbyColor_one_ne_zero : (kirbyColor (1 : ℚˣ) 3).eval (-2) ≠ 0 := by
  rw [kirbyColor_three ℚ 1]
  norm_num

/-- Property (the killing property at a root of unity of order twice an odd number). Let `r` be
odd, `A` a primitive `2r`-th root of unity in a domain and `1 ≤ j ≤ r - 3`. The Kirby colour of
level `(r + 1) / 2`, the sum of the terms with `e_0, …, e_{(r-3)/2}`, vanishes at
`-A^(2j+2) - A^(-2j-2)`. -/
theorem eval_kirbyColor_eq_zero_of_odd :
    ∀ (R : Type) [CommRing R] [IsDomain R] (A : Rˣ) (r j : ℕ),
      IsPrimitiveRoot (A : R) (2 * r) → Odd r → 1 ≤ j → j + 3 ≤ r →
        (kirbyColor A ((r + 1) / 2)).eval
          (-((A ^ (2 * j + 2) : Rˣ) : R) - ((A ^ (2 * j + 2))⁻¹ : Rˣ)) = 0 := by
  intro R _ _ A r j hA hr hj hjr
  have hAB : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  have h := sum_eval_S_mul_eval_S_eq_zero_of_odd hA hr hAB hj hjr
  have hn : (r + 1) / 2 - 1 = (r - 1) / 2 := by
    obtain ⟨n, rfl⟩ := hr
    omega
  simp only [kirbyColor, eval_finsetSum, eval_mul, eval_C, hn]
  have e1 : (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) = -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 := by
    simp
  have e2 : (-((A ^ (2 * j + 2) : Rˣ) : R) - ((A ^ (2 * j + 2))⁻¹ : Rˣ))
      = -(A : R) ^ (2 * j + 2) - ((A⁻¹ : Rˣ) : R) ^ (2 * j + 2) := by
    simp
  rw [e1, e2]
  exact h

/-- Property (value on the unknot at a root of unity of order twice an odd number). For an odd
`r ≥ 3` and a primitive `2r`-th root of unity `A` in a domain, the bracket of the unknot coloured
by the Kirby colour `ω` of level `(r + 1) / 2` satisfies `(A² - A⁻²)² ⟨ω⟩ = -r`. -/
theorem sq_mul_eval_kirbyColor_loop_of_odd :
    ∀ (R : Type) [CommRing R] [IsDomain R] (A : Rˣ) (r : ℕ),
      IsPrimitiveRoot (A : R) (2 * r) → Odd r → 3 ≤ r →
        (((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) ^ 2
          * (kirbyColor A ((r + 1) / 2)).eval (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ))
            = -(r : R) := by
  intro R _ _ A r hA hr hr3
  have hAB : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  have h := sq_mul_sum_eval_S_sq_of_odd hA hr hr3 hAB
  have hn : (r + 1) / 2 - 1 = (r - 1) / 2 := by
    obtain ⟨n, rfl⟩ := hr
    omega
  simp only [kirbyColor, eval_finsetSum, eval_mul, eval_C, hn]
  have e1 : (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) = -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 := by
    simp
  have e3 : (((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) = (A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 := by
    simp
  rw [e1, e3]
  simpa only [sq] using h

/-- Example. Over the complex numbers with `A = exp(2πi/12)`, the Kirby colour of level `3` is
`ω_3 = 1 - z`. -/
theorem kirbyColor_three_complex :
    kirbyColor (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 12)) (Complex.exp_ne_zero _)) 3
      = 1 - X := by
  refine kirbyColor_three_of_isPrimitiveRoot ℂ _ ?_
  have h := Complex.isPrimitiveRoot_exp 12 (by norm_num)
  simpa using h

/-- Non-example. The level has to fit the root of unity: at a primitive twelfth root of unity
`A`, where the Kirby colour of level `3` vanishes at `-A⁴ - A⁻⁴` (the case `j = 1`), the Kirby
colour of level `5` takes the value `-1` there. -/
theorem eval_kirbyColor_five_of_isPrimitiveRoot :
    ∀ (R : Type) [CommRing R] [IsDomain R] (A : Rˣ),
      IsPrimitiveRoot (A : R) 12 →
        (kirbyColor A 5).eval (-((A ^ 4 : Rˣ) : R) - ((A ^ 4)⁻¹ : Rˣ)) = -1 := by
  intro R _ _ A hA
  have hAB : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  have h6 : (A : R) ^ 6 = -1 :=
    pow_two_mul_eq_neg_one (r := 3) (by simpa using hA) (by norm_num)
  have h4 : (A : R) ^ 4 ≠ 1 := hA.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have hcyc : (A : R) ^ 4 - (A : R) ^ 2 + 1 = 0 := by
    have hfac : ((A : R) ^ 2 + 1) * ((A : R) ^ 4 - (A : R) ^ 2 + 1) = 0 := by
      linear_combination h6
    rcases mul_eq_zero.1 hfac with h | h
    · exfalso
      apply h4
      have : (A : R) ^ 2 = -1 := by linear_combination h
      calc (A : R) ^ 4 = ((A : R) ^ 2) ^ 2 := by ring
        _ = 1 := by rw [this]; norm_num
    · exact h
  have hB2 : (A : R) ^ 2 * ((A⁻¹ : Rˣ) : R) ^ 2 = 1 := by rw [← mul_pow, hAB, one_pow]
  have hB4 : (A : R) ^ 4 * ((A⁻¹ : Rˣ) : R) ^ 4 = 1 := by rw [← mul_pow, hAB, one_pow]
  -- a loop has the value `-1`, and the value for `j = 1` is `1`
  have hloop : -((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ) = -1 := by
    have e : -((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)
        = -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 := by simp
    rw [e]
    linear_combination (-((A⁻¹ : Rˣ) : R) ^ 2) * hcyc + ((A : R) ^ 2 - 1) * hB2
  have hone : -((A ^ 4 : Rˣ) : R) - ((A ^ 4)⁻¹ : Rˣ) = 1 := by
    have e : -((A ^ 4 : Rˣ) : R) - ((A ^ 4)⁻¹ : Rˣ)
        = -(A : R) ^ 4 - ((A⁻¹ : Rˣ) : R) ^ 4 := by simp
    rw [e]
    linear_combination
      (-1 - ((A⁻¹ : Rˣ) : R) ^ 4 * ((A : R) ^ 2 + 1)) * hcyc + (A : R) ^ 2 * hB4
  have h0 : Chebyshev.S R ((0 : ℕ) : ℤ) = 1 := by simp
  have h1 : Chebyshev.S R ((1 : ℕ) : ℤ) = X := by simp
  have h2 : Chebyshev.S R ((2 : ℕ) : ℤ) = X ^ 2 - 1 := by simpa using Chebyshev.S_two R
  have h3 : Chebyshev.S R ((3 : ℕ) : ℤ) = X ^ 3 - 2 * X := by
    have h := Chebyshev.S_add_two R 1
    have e2 : Chebyshev.S R (1 + 1 : ℤ) = X ^ 2 - 1 := by simpa using Chebyshev.S_two R
    rw [show ((3 : ℕ) : ℤ) = 1 + 2 by norm_num, h, e2, Chebyshev.S_one]
    ring
  simp only [kirbyColor, show 5 - 1 = 4 from rfl, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, h0, h1, h2, h3, hloop, hone]
  simp
  norm_num

/-- Property (the second form of the colour). The Kirby colour is the sum of the elements
`V_i = (-1)^i e_i` with the quantum integers `[i + 1]`, taken at `A²`, as coefficients:
`ω_r = ∑_{i=0}^{r-2} [i+1] V_i`. -/
theorem kirbyColor_eq_sum_qInt :
    ∀ (R : Type) [CommRing R] (A : Rˣ) (r : ℕ),
      kirbyColor A r = ∑ i ∈ Finset.range (r - 1),
        C (QuantumGroup.qInt (A ^ 2) ((i : ℤ) + 1)) * ((-1) ^ i * Chebyshev.S R i) := by
  intro R _ A r
  unfold kirbyColor
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_S_neg_qInt_two (A ^ 2) i, C_mul, C_pow, C_neg, C_1]
  ring

/-- Non-example. The sum over the even indices alone, the element `ω'_r = ∑_{i<m} ⟨e_{2i}⟩ e_{2i}`
of the source for `r = 2m + 1`, is not the Kirby colour: at a primitive twelfth root of unity,
where `r = 3` and `m = 1`, it is `1`, while `ω_3 = 1 - z`. -/
theorem kirbyColor_three_ne_even_sum :
    ∀ (R : Type) [CommRing R] [IsDomain R] (A : Rˣ), IsPrimitiveRoot (A : R) 12 →
      kirbyColor A 3 ≠ ∑ i ∈ Finset.range ((3 - 1) / 2),
        C ((Chebyshev.S R ((2 * i : ℕ) : ℤ)).eval (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)))
          * Chebyshev.S R ((2 * i : ℕ) : ℤ) := by
  intro R _ _ A hA h
  rw [kirbyColor_three_of_isPrimitiveRoot R A hA] at h
  have h1 := congrArg (eval (1 : R)) h
  simp at h1

/-- Example (the unknot with framing `1` coloured by the Kirby colour, level `3`). Over a field
with a primitive twelfth root of unity `A` there is a linear functional `τ₊` on the polynomial
ring with `τ₊ e_i = μ_i ⟨e_i⟩` for all `i`, where `μ_i = (-1)^i A^(i(i+2))` is the factor by
which a full twist multiplies a strand coloured by `e_i`: the Kauffman bracket of the unknot with
framing `1`. Its value on `ω_3 = 1 - z` is `1 - A³`. -/
theorem bracket_framed_unknot_kirbyColor_three :
    ∀ (K : Type) [Field K] (A : Kˣ), IsPrimitiveRoot (A : K) 12 →
      ∃ τ : K[X] →ₗ[K] K,
        (∀ i : ℕ, τ (Chebyshev.S K i) = ((-1) ^ i * (A : K) ^ (i * (i + 2)))
          * (Chebyshev.S K i).eval (-((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ))) ∧
        τ (kirbyColor A 3) = 1 - (A : K) ^ 3 := by
  intro K _ A hA
  obtain ⟨τ, hτ⟩ := exists_linearMap_apply_S (K := K) fun i =>
    ((-1) ^ i * (A : K) ^ (i * (i + 2)))
      * (Chebyshev.S K i).eval (-((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ))
  refine ⟨τ, hτ, ?_⟩
  -- a loop has the value `-1`: compare the two forms of `ω_3`
  have hloop : -((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ) = -1 := by
    have h := (kirbyColor_three K A).symm.trans (kirbyColor_three_of_isPrimitiveRoot K A hA)
    generalize -((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ) = d at h ⊢
    have h1 := congrArg (fun p : K[X] => p.coeff 1) h
    simpa [coeff_one, coeff_X] using h1
  have h0 := hτ 0
  have h1 := hτ 1
  rw [hloop] at h0 h1
  simp only [Nat.cast_zero, Chebyshev.S_zero, eval_one, pow_zero, zero_mul, mul_one,
    Nat.cast_one, Chebyshev.S_one, eval_X, pow_one, one_mul] at h0 h1
  rw [kirbyColor_three_of_isPrimitiveRoot K A hA, map_sub, h0, h1]
  ring

/-- Property (the Kirby colour on the unknots with framing `1` and `-1`). Let `A` be a primitive
`4r`-th root of unity in a field, `r ≥ 2`, and let `τ₊`, `τ₋` be the brackets of the unknots with
framing `1` and `-1`: the linear functionals with `τ₊ e_i = μ_i ⟨e_i⟩` and `τ₋ e_i = μ_i⁻¹ ⟨e_i⟩`,
`μ_i = (-1)^i A^(i(i+2))`. Then `τ₊(ω_r) τ₋(ω_r) = ⟨ω_r⟩`, and neither `τ₊(ω_r)` nor `τ₋(ω_r)`
is zero. -/
theorem bracket_framed_unknot_kirbyColor :
    ∀ (K : Type) [Field K] (A : Kˣ) (r : ℕ), 2 ≤ r → IsPrimitiveRoot (A : K) (4 * r) →
      ∀ τp τm : K[X] →ₗ[K] K,
        (∀ i : ℕ, τp (Chebyshev.S K i) = ((-1) ^ i * (A : K) ^ (i * (i + 2)))
          * (Chebyshev.S K i).eval (-((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ))) →
        (∀ i : ℕ, τm (Chebyshev.S K i) = ((-1) ^ i * ((A⁻¹ : Kˣ) : K) ^ (i * (i + 2)))
          * (Chebyshev.S K i).eval (-((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ))) →
        τp (kirbyColor A r) * τm (kirbyColor A r)
            = (kirbyColor A r).eval (-((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ))
          ∧ τp (kirbyColor A r) ≠ 0 ∧ τm (kirbyColor A r) ≠ 0 := by
  intro K _ A r hr hA τp τm hp hm
  have e1 : (-((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ)) = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2 := by
    simp
  rw [e1] at hp hm ⊢
  have hAB : (A : K) * ((A⁻¹ : Kˣ) : K) = 1 := by simp
  -- the values of a linear functional and of the evaluation on the Kirby colour
  have hτ : ∀ τ : K[X] →ₗ[K] K, τ (kirbyColor A r) = ∑ i ∈ Finset.range (r - 1),
      (Chebyshev.S K i).eval (-(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) * τ (Chebyshev.S K i) := by
    intro τ
    unfold kirbyColor
    rw [e1, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
  have hev : (kirbyColor A r).eval (-(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2)
      = ∑ i ∈ Finset.range (r - 1),
        (Chebyshev.S K i).eval (-(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) ^ 2 := by
    unfold kirbyColor
    rw [e1, eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_mul, eval_C]
    ring
  have hprod := twistedSum_mul_twistedSum_units A r hr hA
  have hp' : τp (kirbyColor A r) = ∑ i ∈ Finset.range (r - 1),
      (Chebyshev.S K i).eval (-(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) ^ 2 *
        ((-1) ^ i * (A : K) ^ (i * (i + 2))) := by
    rw [hτ τp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hp i]; ring
  have hm' : τm (kirbyColor A r) = ∑ i ∈ Finset.range (r - 1),
      (Chebyshev.S K i).eval (-(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) ^ 2 *
        ((-1) ^ i * ((A⁻¹ : Kˣ) : K) ^ (i * (i + 2))) := by
    rw [hτ τm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hm i]; ring
  have hmul : τp (kirbyColor A r) * τm (kirbyColor A r)
      = (kirbyColor A r).eval (-(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) := by
    rw [hp', hm', hev, hprod]
  -- the value on the unknot with framing `0` is not zero
  have hne : (kirbyColor A r).eval (-(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) ≠ 0 := by
    intro h0
    have key := sq_mul_sum_eval_S_sq hA hAB hr
    rw [← hev, h0, mul_zero] at key
    have : NeZero (4 * r) := ⟨by omega⟩
    have h4 : ((4 * r : ℕ) : K) ≠ 0 := hA.neZero'.ne
    apply h4
    push_cast
    linear_combination (2 : K) * key
  refine ⟨hmul, ?_, ?_⟩
  · intro h0
    rw [h0, zero_mul] at hmul
    exact hne hmul.symm
  · intro h0
    rw [h0, mul_zero] at hmul
    exact hne hmul.symm

end WRT.KirbyColorSanity

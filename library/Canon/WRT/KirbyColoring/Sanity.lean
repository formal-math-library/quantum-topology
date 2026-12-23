/-
Tests for the Kirby colouring over the Laurent polynomials.
-/
import Canon.WRT.KirbyColoring
import Canon.WRT.Bracket
import Canon.Lemmas.WRT.ChebyshevSum
import Canon.Lemmas.WRT.ChebyshevQInt
import Canon.Lemmas.WRT.OddLevelStabilizer
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace WRT.KirbyColoringSanity

open Polynomial WRT
open scoped LaurentPolynomial
open LaurentPolynomial (T T_add)

/-! ### The element over the Laurent polynomials -/

/-- Value. The powers of the variable `A` are the monomials `A^n`, for every integer `n`. -/
theorem val_laurentVariable_zpow :
    ∀ n : ℤ, ((laurentVariable ^ n : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = T n := by
  intro n
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, Units.val_pow_eq_pow_val,
      show ((laurentVariable : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = T 1 from rfl, LaurentPolynomial.T_pow,
      mul_one]
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val,
      show ((laurentVariable⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = T (-1) from rfl,
      LaurentPolynomial.T_pow, mul_neg_one]

/-- The square of the variable and its inverse are the monomials `A²` and `A⁻²`. -/
theorem val_laurentVariable_sq :
    ((laurentVariable ^ 2 : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = T 2 ∧
      (((laurentVariable ^ 2)⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = T (-2) := by
  have h1 := val_laurentVariable_zpow 2
  have h2 := val_laurentVariable_zpow (-2)
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast] at h1
  rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast] at h2
  exact ⟨h1, h2⟩

/-- Value. The Kirby colouring written out: `ω_r = ∑_{i=0}^{r-2} ⟨e_i⟩ e_i`, where `⟨e_i⟩` is
the value of `e_i` at the Laurent polynomial `-A² - A⁻²`. -/
theorem kirbyColoring_eq_sum :
    ∀ r : ℕ, kirbyColoring r = ∑ i ∈ Finset.range (r - 1),
      C ((Chebyshev.S ℤ[T;T⁻¹] i).eval (-T 2 - T (-2))) * Chebyshev.S ℤ[T;T⁻¹] i := by
  intro r
  unfold kirbyColoring kirbyColor
  rw [val_laurentVariable_sq.1, val_laurentVariable_sq.2]

/-- Degenerate case. At the levels `0` and `1` the sum is empty and the Kirby colouring is
`0`. -/
theorem kirbyColoring_zero_one : kirbyColoring 0 = 0 ∧ kirbyColoring 1 = 0 := by
  constructor <;> simp [kirbyColoring_eq_sum]

/-- Value. `ω_2 = 1`: at level `2` only `e_0 = 1` occurs. -/
theorem kirbyColoring_two : kirbyColoring 2 = 1 := by
  simp [kirbyColoring_eq_sum]

/-- Value. `ω_3 = 1 + (-A² - A⁻²) z`. -/
theorem kirbyColoring_three : kirbyColoring 3 = 1 + C (-T 2 - T (-2)) * X := by
  simp [kirbyColoring_eq_sum, Finset.sum_range_succ]

/-- Value. `ω_4 = 1 + (-A² - A⁻²) z + (A⁴ + 1 + A⁻⁴)(z² - 1)`. -/
theorem kirbyColoring_four :
    kirbyColoring 4 = 1 + C (-T 2 - T (-2)) * X + C (T 4 + 1 + T (-4)) * (X ^ 2 - 1) := by
  have h2 : Chebyshev.S ℤ[T;T⁻¹] ((2 : ℕ) : ℤ) = X ^ 2 - 1 := by
    simpa using Chebyshev.S_two ℤ[T;T⁻¹]
  have h1 : Chebyshev.S ℤ[T;T⁻¹] ((1 : ℕ) : ℤ) = X := by simp
  have h0 : Chebyshev.S ℤ[T;T⁻¹] ((0 : ℕ) : ℤ) = 1 := by simp
  have e : (-T 2 - T (-2) : ℤ[T;T⁻¹]) ^ 2 - 1 = T 4 + 1 + T (-4) := by
    have a : (T 2 : ℤ[T;T⁻¹]) * T 2 = T 4 := by rw [← T_add]; norm_num
    have b : (T 2 : ℤ[T;T⁻¹]) * T (-2) = 1 := by rw [← T_add]; simp
    have c : (T (-2) : ℤ[T;T⁻¹]) * T (-2) = T (-4) := by rw [← T_add]; norm_num
    linear_combination a + 2 * b + c
  simp only [kirbyColoring_eq_sum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    show 4 - 1 = 3 from rfl, h0, h1, h2]
  simp only [eval_one, eval_X, eval_sub, eval_pow, e]
  simp

/-- The bracket of the unknot coloured by `e_i` over the Laurent polynomials is `(-1)^i [i+1]`,
the quantum integer taken at `A²`: `(A² - A⁻²) ⟨e_i⟩ = (-1)^i (A^(2i+2) - A^(-2i-2))`. -/
theorem eval_chebyshevS_loop (i : ℕ) :
    (T 2 - T (-2)) * (Chebyshev.S ℤ[T;T⁻¹] i).eval (-T 2 - T (-2))
      = (-1) ^ i * (T (2 * (i : ℤ) + 2) - T (-(2 * (i : ℤ) + 2))) := by
  have h := eval_S_neg_qInt_two (laurentVariable ^ 2) i
  have hq := QuantumGroup.sub_inv_mul_qInt (laurentVariable ^ 2) ((i : ℤ) + 1)
  have hv : ∀ n : ℤ, (((laurentVariable ^ 2) ^ n : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = T (2 * n) := by
    intro n
    rw [← zpow_natCast, ← zpow_mul, val_laurentVariable_zpow]
    rfl
  rw [val_laurentVariable_sq.1, val_laurentVariable_sq.2] at h hq
  rw [hv, hv] at hq
  rw [h, show 2 * (i : ℤ) + 2 = 2 * ((i : ℤ) + 1) by ring,
    show -(2 * ((i : ℤ) + 1)) = 2 * -((i : ℤ) + 1) by ring]
  linear_combination ((-1 : ℤ[T;T⁻¹]) ^ i) * hq

/-- Property. The coefficient `⟨e_r⟩` of `e_r` is `(-1)^r [r+1]`, the quantum integer taken at
`A²`, that is `(A² - A⁻²) ⟨e_r⟩ = (-1)^r (A^(2r+2) - A^(-2r-2))`; and passing from level `r + 1`
to level `r + 2` adds the term `⟨e_r⟩ e_r`. -/
theorem kirbyColoring_succ :
    ∀ r : ℕ, ∃ c : ℤ[T;T⁻¹],
      (T 2 - T (-2)) * c = (-1) ^ r * (T (2 * (r : ℤ) + 2) - T (-(2 * (r : ℤ) + 2))) ∧
      kirbyColoring (r + 2) = kirbyColoring (r + 1) + C c * Chebyshev.S ℤ[T;T⁻¹] r := by
  intro r
  refine ⟨(Chebyshev.S ℤ[T;T⁻¹] r).eval (-T 2 - T (-2)), eval_chebyshevS_loop r, ?_⟩
  simp only [kirbyColoring_eq_sum, show r + 2 - 1 = r + 1 from rfl,
    show r + 1 - 1 = r from rfl, Finset.sum_range_succ]

/-- Property. The Kauffman bracket of the unknot coloured by the Kirby colouring, the value of
`ω_r` at `-A² - A⁻²`, is `∑_{i=0}^{r-2} [i+1]²`:
`(A² - A⁻²)² ⟨ω_r⟩ = ∑_{i=0}^{r-2} (A^(2i+2) - A^(-2i-2))²`. -/
theorem eval_kirbyColoring_loop :
    ∀ r : ℕ, (T 2 - T (-2)) ^ 2 * (kirbyColoring r).eval (-T 2 - T (-2))
      = ∑ i ∈ Finset.range (r - 1), (T (2 * (i : ℤ) + 2) - T (-(2 * (i : ℤ) + 2))) ^ 2 := by
  intro r
  rw [kirbyColoring_eq_sum, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc := eval_chebyshevS_loop i
  rw [eval_mul, eval_C]
  have hsq : ((-1 : ℤ[T;T⁻¹]) ^ i) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  linear_combination ((T 2 - T (-2)) * (Chebyshev.S ℤ[T;T⁻¹] i).eval (-T 2 - T (-2))
    + (-1) ^ i * (T (2 * (i : ℤ) + 2) - T (-(2 * (i : ℤ) + 2)))) * hc
    + (T (2 * (i : ℤ) + 2) - T (-(2 * (i : ℤ) + 2))) ^ 2 * hsq

/-! ### Sending the variable to a unit of a ring -/

/-- Property (the colouring in a ring with a unit `A`). The homomorphism `ℤ[A, A⁻¹] → R` that
sends the variable to a unit `A` of a commutative ring `R` takes the Kirby colouring to the Kirby
colour `WRT.kirbyColor A r` of `R`. -/
theorem map_kirbyColoring :
    ∀ (R : Type) [CommRing R] (A : Rˣ) (r : ℕ),
      (kirbyColoring r).map (LaurentPolynomial.eval₂ (Int.castRingHom R) A) = kirbyColor A r := by
  intro R _ A r
  have key : ∀ (i : ℕ) (x : ℤ[T;T⁻¹]),
      LaurentPolynomial.eval₂ (Int.castRingHom R) A ((Chebyshev.S ℤ[T;T⁻¹] i).eval x)
        = (Chebyshev.S R i).eval (LaurentPolynomial.eval₂ (Int.castRingHom R) A x) := by
    intro i x
    rw [← Chebyshev.map_S (LaurentPolynomial.eval₂ (Int.castRingHom R) A), eval_map,
      eval₂_at_apply]
  have hx : LaurentPolynomial.eval₂ (Int.castRingHom R) A (-T 2 - T (-2))
      = -((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ) := by
    rw [map_sub, map_neg, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T]
    simp
  rw [kirbyColoring_eq_sum]
  unfold kirbyColor
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_mul, map_C, Chebyshev.map_S, key, hx]

/-- Link with the surgery formula. In a ring with a unit `A` the Kirby colouring becomes the
colour `∑_{i=0}^{r-2} ⟨e_i⟩ e_i` without twists, `WRT.twistedColor A (Finset.range (r - 1)) 0`,
which the invariant `WRT.bracket` puts on a component of a surgery diagram whose framing is the
writhe. -/
theorem map_kirbyColoring_eq_twistedColor :
    ∀ (R : Type) [CommRing R] (A : Rˣ) (r : ℕ),
      (kirbyColoring r).map (LaurentPolynomial.eval₂ (Int.castRingHom R) A)
        = twistedColor A (Finset.range (r - 1)) 0 := by
  intro R _ A r
  rw [map_kirbyColoring]
  unfold kirbyColor twistedColor
  simp

/-! ### At a root of unity -/

/-- Property (the Kirby colouring kills the non-trivial colours). Let `A` be a primitive `4r`-th
root of unity in a domain and `1 ≤ j ≤ r - 2`.  Encircling a strand coloured by `e_j` with a loop
multiplies the bracket by `-A^(2j+2) - A^(-2j-2)`; the Kirby colouring `ω_r`, with its variable
sent to `A`, vanishes at this value. -/
theorem eval₂_kirbyColoring_eq_zero :
    ∀ (R : Type) [CommRing R] [IsDomain R] (A : Rˣ) (r j : ℕ),
      IsPrimitiveRoot (A : R) (4 * r) → 1 ≤ j → j + 2 ≤ r →
        (kirbyColoring r).eval₂ (LaurentPolynomial.eval₂ (Int.castRingHom R) A)
          (-((A ^ (2 * j + 2) : Rˣ) : R) - ((A ^ (2 * j + 2))⁻¹ : Rˣ)) = 0 := by
  intro R _ _ A r j hA hj hjr
  have hAB : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  have h := sum_eval_S_mul_eval_S_eq_zero hA hAB hj hjr
  rw [← eval_map, map_kirbyColoring]
  simp only [kirbyColor, eval_finsetSum, eval_mul, eval_C]
  have e1 : (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) = -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 := by
    simp
  have e2 : (-((A ^ (2 * j + 2) : Rˣ) : R) - ((A ^ (2 * j + 2))⁻¹ : Rˣ))
      = -(A : R) ^ (2 * j + 2) - ((A⁻¹ : Rˣ) : R) ^ (2 * j + 2) := by
    simp
  rw [e1, e2]
  exact h

/-- Property (value on the unknot at a root of unity). For a primitive `4r`-th root of unity `A`
in a domain, `r ≥ 2`, the bracket `⟨ω_r⟩` of the unknot coloured by the Kirby colouring, with its
variable sent to `A`, satisfies `(A² - A⁻²)² ⟨ω_r⟩ = -2r`. -/
theorem sq_mul_eval₂_kirbyColoring_loop :
    ∀ (R : Type) [CommRing R] [IsDomain R] (A : Rˣ) (r : ℕ),
      IsPrimitiveRoot (A : R) (4 * r) → 2 ≤ r →
        (((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) ^ 2
          * (kirbyColoring r).eval₂ (LaurentPolynomial.eval₂ (Int.castRingHom R) A)
              (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) = -2 * (r : R) := by
  intro R _ _ A r hA hr
  have hAB : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  have h := sq_mul_sum_eval_S_sq hA hAB hr
  rw [← eval_map, map_kirbyColoring]
  simp only [kirbyColor, eval_finsetSum, eval_mul, eval_C]
  have e1 : (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) = -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 := by
    simp
  have e3 : (((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) = (A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 := by
    simp
  rw [e1, e3]
  simpa only [sq] using h

open Complex Real in
/-- Example (a root of unity of order `2r`, `r` odd). Let `r ≥ 3` be odd and `A = exp(π i / r)`,
a primitive `2r`-th root of unity.  The bracket `⟨ω_r⟩` of the unknot coloured by the Kirby
colouring, with its variable sent to `A`, is `r / (2 sin²(2π/r))`. -/
theorem eval₂_kirbyColoring_loop_of_exp :
    ∀ (r : ℕ), Odd r → 3 ≤ r → ∀ A : ℂˣ, (A : ℂ) = cexp (π * I / r) →
      (kirbyColoring r).eval₂ (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) A)
          (-((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ))
        = ((r / (2 * Real.sin (2 * π / r) ^ 2) : ℝ) : ℂ) := by
  intro r hr h3 A hA
  have hk : (kirbyColoring r).eval₂ (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) A)
        (-((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ))
      = colouredStabilizer A (Finset.range (r - 1)) 0 := by
    rw [← eval_map, map_kirbyColoring_eq_twistedColor]
    rfl
  have h0 := mu_mul_colouredStabilizer_zero hr h3 A hA
  have hs := sin_two_pi_div_pos h3
  have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hsq : (0 : ℝ) < Real.sqrt (r : ℝ) := Real.sqrt_pos.2 hr0
  rw [hk]
  have hsC : ((Real.sin (2 * π / (r : ℝ)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hqC : ((Real.sqrt (r : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsq.ne'
  have hmul : ((Real.sqrt (r : ℝ) : ℝ) : ℂ) * ((Real.sqrt (r : ℝ) : ℝ) : ℂ) = ((r : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr0.le]
  push_cast at h0 hmul hsC hqC ⊢
  field_simp at h0 ⊢
  linear_combination h0 + hmul

open Complex Real in
/-- Example (a root of unity of order `4r`). For `r ≥ 2` and `A = exp(2π i / 4r)`, a primitive
`4r`-th root of unity, the bracket `⟨ω_r⟩` of the unknot coloured by the Kirby colouring, with
its variable sent to `A`, satisfies `(A² - A⁻²)² ⟨ω_r⟩ = -2r`. -/
theorem sq_mul_eval₂_kirbyColoring_loop_of_exp :
    ∀ (r : ℕ), 2 ≤ r → ∀ A : ℂˣ, (A : ℂ) = cexp (2 * π * I / (4 * r : ℕ)) →
      (((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ)) ^ 2
        * (kirbyColoring r).eval₂ (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) A)
            (-((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ)) = -2 * (r : ℂ) := by
  intro r hr A hA
  refine sq_mul_eval₂_kirbyColoring_loop ℂ A r ?_ hr
  rw [hA]
  exact Complex.isPrimitiveRoot_exp (4 * r) (by omega)

/-- At a primitive twelfth root of unity `A` of a domain a loop has the value
`-A² - A⁻² = -1`. -/
theorem loopValue_of_isPrimitiveRoot_twelve {R : Type} [CommRing R] [IsDomain R] (A : Rˣ)
    (hA : IsPrimitiveRoot (A : R) 12) : -((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ) = -1 := by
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
  have e : -((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)
      = -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 := by simp
  rw [e]
  have hB2 : (A : R) ^ 2 * ((A⁻¹ : Rˣ) : R) ^ 2 = 1 := by rw [← mul_pow, hAB, one_pow]
  linear_combination (-((A⁻¹ : Rˣ) : R) ^ 2) * hcyc + ((A : R) ^ 2 - 1) * hB2

/-- Example. Over the complex numbers with `A = exp(2π i / 12)`, a primitive twelfth root of
unity, a loop has the value `-1` and the Kirby colouring of level `3` becomes `1 - z`. -/
theorem map_kirbyColoring_three_complex :
    (kirbyColoring 3).map (LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 12)) (Complex.exp_ne_zero _)))
      = 1 - X := by
  have hA : IsPrimitiveRoot (((Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 12))
      (Complex.exp_ne_zero _) : ℂˣ)) : ℂ) 12 := by
    have h := Complex.isPrimitiveRoot_exp 12 (by norm_num)
    simpa using h
  have hloop := loopValue_of_isPrimitiveRoot_twelve _ hA
  rw [map_kirbyColoring]
  unfold kirbyColor
  rw [hloop]
  simp [Finset.sum_range_succ, sub_eq_add_neg]

/-- Non-example. Away from the roots of unity the Kirby colouring does not kill: when the
variable is sent to `1` in `ℚ`, a loop has the value `-2`, and `ω_3 = 1 - 2z` takes the value `5`
there. -/
theorem eval₂_kirbyColoring_three_one :
    (kirbyColoring 3).eval₂ (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) 1) (-2) = 5 := by
  rw [kirbyColoring_three]
  simp [LaurentPolynomial.eval₂_T]
  norm_num

/-! ### The terms of even index -/

/-- Property. At an odd level `r = 2m + 1` the Kirby colouring `ω_r` is the sum of the element
`ω'_r = ∑_{i=0}^{m-1} ⟨e_{2i}⟩ e_{2i}`, made of its terms of even index, and of the terms
`⟨e_j⟩ e_j` with `j` odd. -/
theorem kirbyColoring_eq_even_add_odd :
    ∀ m : ℕ, kirbyColoring (2 * m + 1)
      = ∑ i ∈ Finset.range m, C ((Chebyshev.S ℤ[T;T⁻¹] (2 * i : ℕ)).eval (-T 2 - T (-2)))
          * Chebyshev.S ℤ[T;T⁻¹] (2 * i : ℕ)
        + ∑ i ∈ Finset.range m, C ((Chebyshev.S ℤ[T;T⁻¹] (2 * i + 1 : ℕ)).eval (-T 2 - T (-2)))
          * Chebyshev.S ℤ[T;T⁻¹] (2 * i + 1 : ℕ) := by
  intro m
  rw [kirbyColoring_eq_sum, show 2 * m + 1 - 1 = 2 * m by omega]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ring

/-- Non-example. The element `ω'_r` of an odd level is not the Kirby colouring: at level `5` the
sum `ω'_5 = ⟨e_0⟩ e_0 + ⟨e_2⟩ e_2` differs from `ω_5`; when the variable is sent to `1` in `ℚ`,
the first takes the value `1` at `z = 1` and the second the value `3`. -/
theorem kirbyColoring_five_ne_even_sum :
    kirbyColoring 5 ≠ ∑ i ∈ Finset.range 2,
      C ((Chebyshev.S ℤ[T;T⁻¹] (2 * i : ℕ)).eval (-T 2 - T (-2)))
        * Chebyshev.S ℤ[T;T⁻¹] (2 * i : ℕ) := by
  intro h
  have h1 := congrArg
    (Polynomial.eval₂ (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) 1) (1 : ℚ)) h
  rw [kirbyColoring_eq_even_add_odd 2] at h1
  have h3 : Chebyshev.S ℤ[T;T⁻¹] ((3 : ℕ) : ℤ) = X * (X ^ 2 - 1) - X := by
    have := Chebyshev.S_add_two ℤ[T;T⁻¹] 1
    simpa [Chebyshev.S_two] using this
  have h1' : Chebyshev.S ℤ[T;T⁻¹] ((1 : ℕ) : ℤ) = X := by simp
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_zero, mul_one,
    show 2 * 1 + 1 = 3 from rfl, show 0 + 1 = 1 from rfl, h3, h1'] at h1
  simp [LaurentPolynomial.eval₂_T] at h1
  norm_num at h1

end WRT.KirbyColoringSanity

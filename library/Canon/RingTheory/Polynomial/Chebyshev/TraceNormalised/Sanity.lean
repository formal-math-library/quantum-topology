import Canon.RingTheory.Polynomial.Chebyshev.TraceNormalised
import Canon.Lemmas.Skein.Chebyshev
import Mathlib.Algebra.Polynomial.Laurent

namespace Polynomial.Chebyshev

/-- The first initial value: `T₀ = 2`, not the `1` of the `cos`-normalisation. -/
theorem traceT_zero : traceT 0 = 2 :=
  C_zero ℤ

/-- The second initial value: `T₁ = X`. -/
theorem traceT_one : traceT 1 = X :=
  C_one ℤ

/-- The three-term recurrence holds at every integer `n`, negative ones included. -/
theorem traceT_eq_X_mul_sub (n : ℤ) : traceT n = X * traceT (n - 1) - traceT (n - 2) :=
  C_eq ℤ n

/-- The two initial values and the recurrence determine the family: any family of integer
polynomials indexed by `ℤ` with `f 0 = 2`, `f 1 = X` and `f n = X f (n - 1) - f (n - 2)` for
every integer `n` is `traceT`. -/
theorem eq_traceT_of_recurrence (f : ℤ → ℤ[X]) (h0 : f 0 = 2) (h1 : f 1 = X)
    (hrec : ∀ n : ℤ, f n = X * f (n - 1) - f (n - 2)) (k : ℤ) : f k = traceT k := by
  have hnat : ∀ m : ℕ, f m = traceT m ∧ f (m + 1) = traceT (m + 1) := by
    intro m
    induction m with
    | zero => exact ⟨by simpa [traceT_zero] using h0, by simpa [traceT_one] using h1⟩
    | succ m ih =>
      refine ⟨by exact_mod_cast ih.2, ?_⟩
      have e1 := hrec ((m : ℤ) + 1 + 1)
      have e2 := traceT_eq_X_mul_sub ((m : ℤ) + 1 + 1)
      rw [show (m : ℤ) + 1 + 1 - 1 = m + 1 by ring, show (m : ℤ) + 1 + 1 - 2 = m by ring] at e1 e2
      push_cast
      rw [e1, e2, ih.1, ih.2]
  have hneg : ∀ m : ℕ,
      f (-(m : ℤ)) = traceT (-(m : ℤ)) ∧ f (-(m : ℤ) + 1) = traceT (-(m : ℤ) + 1) := by
    intro m
    induction m with
    | zero => exact ⟨by simpa [traceT_zero] using h0, by simpa [traceT_one] using h1⟩
    | succ m ih =>
      refine ⟨?_, by
        rw [show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; ring]; exact ih.1⟩
      have e1 := hrec (-(m : ℤ) + 1)
      have e2 := traceT_eq_X_mul_sub (-(m : ℤ) + 1)
      rw [show -(m : ℤ) + 1 - 1 = -(m : ℤ) by ring,
        show -(m : ℤ) + 1 - 2 = -((m + 1 : ℕ) : ℤ) by push_cast; ring] at e1 e2
      have e3 : f (-((m + 1 : ℕ) : ℤ)) = X * f (-(m : ℤ)) - f (-(m : ℤ) + 1) := by
        rw [e1]; ring
      have e4 : traceT (-((m + 1 : ℕ) : ℤ)) = X * traceT (-(m : ℤ)) - traceT (-(m : ℤ) + 1) := by
        rw [e2]; ring
      rw [e3, e4, ih.1, ih.2]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact (hnat m).1
  · exact (hneg m).1

/-- The values `T₂ = X² - 2` and `T₃ = X³ - 3X`. -/
theorem traceT_two_three : traceT 2 = X ^ 2 - 2 ∧ traceT 3 = X ^ 3 - 3 * X := by
  refine ⟨C_two ℤ, ?_⟩
  have h := traceT_eq_X_mul_sub 3
  rw [show (3 : ℤ) - 1 = 2 by norm_num, show (3 : ℤ) - 2 = 1 by norm_num] at h
  rw [h, show traceT 2 = X ^ 2 - 2 from C_two ℤ, traceT_one]
  ring

/-- Run backwards, the recurrence gives `T₋₁ = X` and `T₋₂ = X² - 2`. -/
theorem traceT_neg_one_neg_two : traceT (-1) = X ∧ traceT (-2) = X ^ 2 - 2 :=
  ⟨C_neg_one ℤ, C_neg_two ℤ⟩

/-- The family is even in its index: `T₋ₖ = Tₖ`. -/
theorem traceT_neg (k : ℤ) : traceT (-k) = traceT k :=
  C_neg ℤ k

/-- The defining property of the normalisation: `T_k (X + X⁻¹) = X ^ k + X ^ (-k)` in the ring
of Laurent polynomials `ℤ[X, X⁻¹]`, for every integer `k`. -/
theorem aeval_traceT_T_add_T_inv (k : ℤ) :
    aeval (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) (traceT k) =
      LaurentPolynomial.T k + LaurentPolynomial.T (-k) := by
  have hu : (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) * LaurentPolynomial.T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add]; simp
  have hv : (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) * LaurentPolynomial.T 1 = 1 := by
    rw [← LaurentPolynomial.T_add]; simp
  have key : ∀ m : ℕ,
      aeval (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) (C ℤ m) =
        LaurentPolynomial.T (m : ℤ) + LaurentPolynomial.T (-(m : ℤ)) := by
    intro m
    rw [aeval_C_add_of_mul_eq_one hu hv m, LaurentPolynomial.T_pow, LaurentPolynomial.T_pow]
    simp
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact key m
  · rw [traceT, C_neg, key m, neg_neg, add_comm]

/-- Comparison with the `cos`-normalised Chebyshev polynomials `Polynomial.Chebyshev.T` (those
with `T 0 = 1`): `T_k (2X) = 2 T k`. -/
theorem traceT_comp_two_mul_X (k : ℤ) : (traceT k).comp (2 * X) = 2 * T ℤ k :=
  C_comp_two_mul_X ℤ k

/-- The normalisation matters: already at index `0` and at index `2` the family differs from
the `cos`-normalised one, whose members are `1` and `2X² - 1`. -/
theorem traceT_ne_T : traceT 0 ≠ T ℤ 0 ∧ traceT 2 ≠ T ℤ 2 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := congrArg (eval 0) h
    simp [traceT] at this
  · have := congrArg (eval 0) h
    simp [traceT, C_two, T_two] at this

/-- The cos-normalised polynomial `2X² - 1` fails the Laurent identity that singles out the
normalisation `T₀ = 2`: its value at `X + X⁻¹` is not `X² + X⁻²`. -/
theorem aeval_T_two_ne :
    aeval (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) (T ℤ 2) ≠
      LaurentPolynomial.T 2 + LaurentPolynomial.T (-2) := by
  intro h
  have h2 := aeval_traceT_T_add_T_inv 2
  rw [show traceT 2 = X ^ 2 - 2 from C_two ℤ] at h2
  rw [T_two] at h
  simp only [map_sub, map_mul, map_pow, aeval_X, map_ofNat, map_one] at h h2
  have h4 : (LaurentPolynomial.T 2 + LaurentPolynomial.T (-2) : LaurentPolynomial ℤ) =
      LaurentPolynomial.C (-3) := by
    have e : (LaurentPolynomial.C (-3) : LaurentPolynomial ℤ) = -3 := by simp
    rw [e]
    linear_combination h - 2 * h2
  have h5 := congrArg (fun p : LaurentPolynomial ℤ => p.coeff 2) h4
  simp [LaurentPolynomial.T_apply] at h5

end Polynomial.Chebyshev

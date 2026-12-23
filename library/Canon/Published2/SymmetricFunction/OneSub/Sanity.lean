/-
Tests for the plethystic substitution of (1 - q) X.
-/
import Canon.Lemmas.Links2.SymmetricFunction.OneSub
import Canon.Published2.SymmetricFunction.OneSub
import Canon.SymmetricFunction.ModifiedMacdonald.Sanity

/-!
# Tests for the plethystic substitution of `(1 - q) X`

The factor of each power sum, which fixes the substitution over a field of characteristic zero, the
first values, the cases `q = 0` and `q = 1`, and the characterisation of the extension to power
series by its values on the symmetric functions and at `q`.
-/

namespace Published2.SymmetricFunction.OneSubSanity

open PowerSeries Finset

/-- Property. The substitution multiplies the power sum `p_k` by `1 - q^k`. -/
theorem oneSub_powerSum {R S : Type*} [CommRing R] [CommRing S] [Algebra (MvPolynomial ℕ R) S]
    (q : S) (k : ℕ) : oneSub R q (SymmetricFunction.powerSum R k) =
      (1 - q ^ k) * algebraMap (MvPolynomial ℕ R) S (SymmetricFunction.powerSum R k) :=
  SymmetricFunction.oneSub_powerSum q k

/-- Property. Over a field of characteristic zero it is the library's scaling of the power sums by
`1 - q^k`. -/
theorem oneSub_eq_powerSumScaling {K : Type*} [Field K] [CharZero K] (q : K) :
    oneSub K (MvPolynomial.C q : MvPolynomial ℕ K) =
      (_root_.SymmetricFunction.powerSumScaling fun k => 1 - q ^ k : _ →ₐ[K] _) := by
  let φ : MvPolynomial ℕ K →ₐ[K] MvPolynomial ℕ K :=
    { oneSub K (MvPolynomial.C q : MvPolynomial ℕ K) with
      commutes' := fun c => MvPolynomial.eval₂_C _ _ c }
  refine congrArg AlgHom.toRingHom
    (SymmetricFunction.ModifiedMacdonaldTests.eq_powerSumScaling (fun k => 1 - q ^ k) φ
      fun k _ => ?_)
  refine (oneSub_powerSum _ k).trans ?_
  rw [MvPolynomial.smul_eq_C_mul, map_sub, map_one, map_pow]
  rfl

/-- Values. The images of `h₁` and `h₂` with an indeterminate for `q`. -/
theorem oneSub_values :
    oneSub ℤ (Polynomial.X : Polynomial (MvPolynomial ℕ ℤ)) (MvPolynomial.X 0) =
        (1 - Polynomial.X) * Polynomial.C (MvPolynomial.X 0) ∧
      oneSub ℤ (Polynomial.X : Polynomial (MvPolynomial ℕ ℤ)) (MvPolynomial.X 1) =
        Polynomial.C (MvPolynomial.X 1) - Polynomial.X * Polynomial.C (MvPolynomial.X 0 ^ 2) +
          Polynomial.X ^ 2 * Polynomial.C (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1) := by
  constructor
  · simp [oneSub, sum_range_succ, elementary, SymmetricFunction.complete]
    ring
  · simp [oneSub, sum_range_succ, elementary, SymmetricFunction.complete, Matrix.det_fin_two]
    ring

/-- Value. For `q = 0` nothing changes. -/
theorem oneSub_zero (R : Type*) [CommRing R] :
    oneSub R (0 : MvPolynomial ℕ R) = RingHom.id _ := by
  refine MvPolynomial.ringHom_ext (fun c => by simp [oneSub]) fun m => ?_
  rw [oneSub, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, sum_range_succ']
  simp [SymmetricFunction.complete, elementary, show ¬ (m : ℤ) + 1 < 0 by lia,
    show ¬ (m : ℤ) + 1 = 0 by lia]

/-- Value. For `q = 1` only the constant term is left. -/
theorem oneSub_one (R : Type*) [CommRing R] :
    oneSub R (1 : MvPolynomial ℕ R) = MvPolynomial.C.comp MvPolynomial.constantCoeff := by
  refine MvPolynomial.ringHom_ext (fun c => by simp [oneSub]) fun m => ?_
  have h := oneSub_complete (R := R) (1 : MvPolynomial ℕ R) (m + 1)
  have h' := sum_elementary_mul_complete R (m + 1)
  rw [if_neg m.succ_ne_zero] at h'
  rw [SymmetricFunction.complete, if_neg (by lia), if_neg (by lia)] at h
  simpa [← h', mul_assoc] using h

/-- Value. On a constant series the extension is the substitution for the variable `q`. -/
theorem oneSubSeries_C {R : Type*} [CommRing R] (f : MvPolynomial ℕ R) :
    oneSubSeries R (C f) = oneSub R X f :=
  SymmetricFunction.oneSubSeries_C f

/-- Value. The extension fixes the variable `q`. -/
theorem oneSubSeries_X (R : Type*) [CommRing R] : oneSubSeries R X = X :=
  SymmetricFunction.oneSubSeries_X R

/-- Value. The series `h₁ + h₁ q` goes to `h₁ - h₁ q²`. -/
theorem oneSubSeries_value :
    oneSubSeries ℤ (C (MvPolynomial.X 0) + C (MvPolynomial.X 0) * X) =
      C (MvPolynomial.X 0) - C (MvPolynomial.X 0) * X ^ 2 := by
  rw [map_add, map_mul, oneSubSeries_X, oneSubSeries_C]
  simp [oneSub, sum_range_succ, elementary, SymmetricFunction.complete]
  ring

/-- Property. The extension is the only homomorphism with these values. -/
theorem oneSubSeries_unique {R : Type*} [CommRing R]
    (ψ : PowerSeries (MvPolynomial ℕ R) →+* PowerSeries (MvPolynomial ℕ R))
    (hC : ∀ f, ψ (C f) = oneSub R X f) (hX : ψ X = X) : ψ = oneSubSeries R :=
  eq_oneSubSeries hC hX

end Published2.SymmetricFunction.OneSubSanity

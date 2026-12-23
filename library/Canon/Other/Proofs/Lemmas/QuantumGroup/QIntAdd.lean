import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The addition formula for quantum integers
-/

namespace Canon

variable {R : Type*} [CommRing R]

/-- `[m + n] = q^n [m] + q^(-m) [n]`, for every unit of every commutative ring. -/
theorem qInt_add (q : Rˣ) (m n : ℤ) : qInt q (m + n) =
    ((q ^ n : Rˣ) : R) * qInt q m + ((q ^ (-m) : Rˣ) : R) * qInt q n := by
  let u : (LaurentPolynomial ℤ)ˣ := (LaurentPolynomial.isUnit_T 1).unit
  have hu : ∀ k : ℤ, ((u ^ k : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
      LaurentPolynomial.T k := fun k => by
    induction k using Int.induction_on with
    | zero => simp
    | succ k hk => rw [zpow_add_one, Units.val_mul, hk, LaurentPolynomial.T_add]; rfl
    | pred k hk =>
      rw [zpow_sub_one, Units.val_mul, hk, sub_eq_add_neg, LaurentPolynomial.T_add]
      congr 1
      exact Units.inv_eq_of_mul_eq_one_right (by
        rw [show ((u : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = .T 1 from rfl,
          ← LaurentPolynomial.T_add]; simp)
  have hne : (u : LaurentPolynomial ℤ) - ((u⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)
      ≠ 0 := by
    rw [← zpow_one u, ← zpow_neg, hu, hu, sub_ne_zero]
    exact fun h => absurd ((AddMonoidAlgebra.single_left_inj one_ne_zero).1 h) (by decide)
  have hsub : ∀ k : ℤ, ((u : LaurentPolynomial ℤ) -
      ((u⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ))
      * qInt u k = LaurentPolynomial.T k - LaurentPolynomial.T (-k) := fun k => by
    obtain ⟨l, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · rw [qInt_natCast, sub_inv_mul_qNat, hu, hu]
    · rw [qInt_neg, qInt_natCast, mul_neg, sub_inv_mul_qNat, neg_sub, neg_neg, hu, hu]
  have key : qInt u (m + n) =
      ((u ^ n : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) * qInt u m +
        ((u ^ (-m) : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) * qInt u n := by
    refine mul_left_cancel₀ hne ?_
    simp only [mul_add, mul_left_comm (_ - _), hsub, hu, mul_sub, ← LaurentPolynomial.T_add]
    rw [show n + m = m + n by ring, show n + -m = -m + n by ring,
      show -m + -n = -(m + n) by ring]
    ring
  let φ : LaurentPolynomial ℤ →+* R := LaurentPolynomial.eval₂ (Int.castRingHom R) q
  have hq : Units.map (φ : LaurentPolynomial ℤ →* R) u = q :=
    Units.ext ((LaurentPolynomial.eval₂_T _ _ 1).trans (by simp))
  have := congrArg φ key
  simp only [hu] at this
  simp only [map_qInt, hq, map_add, map_mul, φ, LaurentPolynomial.eval₂_T] at this
  exact this

/-- `[m] [l + 1] + [l - m] = [m + 1] [l]`. -/
theorem qInt_mul_add_qInt_sub (q : Rˣ) (m l : ℤ) :
    qInt q m * qInt q (l + 1) + qInt q (l - m) = qInt q (m + 1) * qInt q l := by
  have one : qInt q 1 = 1 := by simp [qInt, qNat]
  rw [sub_eq_add_neg, qInt_add q l 1, qInt_add q m 1, qInt_add q l (-m), qInt_neg, one]
  ring

/-- `[m] [l - 1] + [l + m] = [m + 1] [l]`. -/
theorem qInt_mul_add_qInt_add (q : Rˣ) (m l : ℤ) :
    qInt q m * qInt q (l - 1) + qInt q (l + m) = qInt q (m + 1) * qInt q l := by
  have h := qInt_mul_add_qInt_sub q m (-l)
  rw [show -l + 1 = -(l - 1) by ring, show -l - m = -(l + m) by ring, qInt_neg, qInt_neg,
    qInt_neg] at h
  linear_combination -h

end Canon

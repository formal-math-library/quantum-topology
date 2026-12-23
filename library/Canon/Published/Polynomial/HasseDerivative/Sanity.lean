import Canon.Published.Polynomial.HasseDerivative
import Mathlib

/-!
# Tests for the Hasse derivatives in several variables

* The Hasse derivatives of a polynomial are the coefficients of its Taylor expansion, and they
  satisfy the Leibniz rule.
* The derivative of multi-index `0` is the identity, those of degree one are the partial
  derivatives, and `n !` times the derivative of order `n` in one variable is the `n`-th iterate of
  the partial derivative.
* For one variable they are the Hasse derivatives of `Polynomial`.
* In characteristic two the derivative of order two of `X ^ 2` is `1`, while the second partial
  derivative vanishes.
-/

namespace Published.Polynomial.HasseDerivativeSanity

open MvPolynomial

variable {σ R : Type*} [CommSemiring R]

/-- The value on a monomial. -/
theorem mvHasseDeriv_monomial (i j : σ →₀ ℕ) (a : R) :
    mvHasseDeriv i (monomial j a) =
      monomial (j - i) (a * ((i.prod fun h n => (j h).choose n : ℕ) : R)) := by
  have h : monomial j a = a • basisMonomials σ R j := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, mvHasseDeriv, Module.Basis.constr_basis, smul_monomial, smul_eq_mul]

/-- The Hasse derivative of multi-index `0` is the identity. -/
theorem mvHasseDeriv_zero (f : MvPolynomial σ R) : mvHasseDeriv 0 f = f := by
  induction f using MvPolynomial.induction_on' with
  | monomial j a => simp [mvHasseDeriv_monomial]
  | add f g hf hg => rw [map_add, hf, hg]

/-- The Hasse derivatives of degree one are the partial derivatives. -/
theorem mvHasseDeriv_single_one (h : σ) (f : MvPolynomial σ R) :
    mvHasseDeriv (Finsupp.single h 1) f = pderiv h f := by
  induction f using MvPolynomial.induction_on' with
  | monomial j a => simp [mvHasseDeriv_monomial, pderiv_monomial, Finsupp.prod_single_index]
  | add f g hf hg => rw [map_add, map_add, hf, hg]

open Classical in
/-- The Hasse derivative of the product of a variable with a polynomial. -/
theorem mvHasseDeriv_X_mul (i : σ →₀ ℕ) (h : σ) (f : MvPolynomial σ R) :
    mvHasseDeriv i (X h * f) = X h * mvHasseDeriv i f +
      if h ∈ i.support then mvHasseDeriv (i - Finsupp.single h 1) f else 0 := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg =>
    rw [mul_add, map_add, hf, hg, map_add, mul_add]
    split_ifs
    · rw [map_add]
      abel
    · abel
  | monomial j a =>
    have hX (k : σ →₀ ℕ) (b : R) : X h * monomial k b = monomial (Finsupp.single h 1 + k) b := by
      rw [X, monomial_mul, one_mul]
    let F (j : σ →₀ ℕ) (g : σ) (n : ℕ) : ℕ := (j g).choose n
    have hD (k l : σ →₀ ℕ) : mvHasseDeriv k (monomial l a) =
        monomial (l - k) (a * ((k.prod (F l) : ℕ) : R)) := mvHasseDeriv_monomial k l a
    rw [hX, hD, hD, hD, hX]
    have hF (j : σ →₀ ℕ) (g : σ) : F j g 0 = 1 := Nat.choose_zero_right _
    have herase : (i.erase h).prod (F (Finsupp.single h 1 + j)) = (i.erase h).prod (F j) := by
      refine Finsupp.prod_congr fun g hg => ?_
      have hgh : h ≠ g := fun e => by simp [← e] at hg
      simp only [F, Finsupp.add_apply, Finsupp.single_eq_of_ne' hgh, zero_add]
    have h1 := Finsupp.mul_prod_erase' i h (F (Finsupp.single h 1 + j)) (hF _)
    have h2 := Finsupp.mul_prod_erase' i h (F j) (hF _)
    split_ifs with hi
    · have h3 := Finsupp.mul_prod_erase' (i - Finsupp.single h 1) h (F j) (hF _)
      have he : (i - Finsupp.single h 1).erase h = i.erase h := by
        ext g
        by_cases hg : g = h
        · simp [hg]
        · simp [Finsupp.erase_ne hg, Finsupp.single_eq_of_ne hg]
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.1 hi)
      have hP : i.prod (F (Finsupp.single h 1 + j)) =
          i.prod (F j) + (i - Finsupp.single h 1).prod (F j) := by
        rw [← h1, ← h2, ← h3, he, herase]
        simp only [F, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.tsub_apply, hn,
          Nat.succ_eq_add_one, Nat.add_sub_cancel, add_comm 1 (j h), Nat.choose_succ_succ']
        ring
      have e1 : j - (i - Finsupp.single h 1) = Finsupp.single h 1 + j - i := by
        ext g
        by_cases hg : g = h
        · subst hg
          simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same]
          omega
        · simp [Finsupp.single_eq_of_ne hg]
      rw [e1, hP, Nat.cast_add, mul_add, map_add]
      congr 1
      by_cases hj : i h ≤ j h
      · congr 2
        ext g
        by_cases hg : g = h
        · subst hg
          simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same]
          omega
        · simp [Finsupp.single_eq_of_ne hg]
      · have h0 : i.prod (F j) = 0 := by
          rw [← h2]
          simp only [F, Nat.choose_eq_zero_of_lt (not_le.1 hj), zero_mul]
        simp [h0]
    · have hi0 : i h = 0 := Finsupp.notMem_support_iff.1 hi
      have hP : i.prod (F (Finsupp.single h 1 + j)) = i.prod (F j) := by
        rw [← h1, ← h2, herase]
        simp [F, hi0]
      rw [hP, add_zero]
      congr 2
      ext g
      by_cases hg : g = h
      · subst hg
        simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same, hi0]
        omega
      · simp [Finsupp.single_eq_of_ne hg]

/-- The Hasse derivatives of a constant of positive order vanish. -/
theorem mvHasseDeriv_C [DecidableEq σ] (i : σ →₀ ℕ) (a : R) :
    mvHasseDeriv i (C a) = if 0 = i then C a else 0 := by
  split_ifs with h
  · rw [← h, mvHasseDeriv_zero]
  · obtain ⟨g, hg⟩ := Finsupp.ne_iff.1 h
    rw [← monomial_zero', mvHasseDeriv_monomial, Finsupp.prod,
      Finset.prod_eq_zero (Finsupp.mem_support_iff.2 (Ne.symm hg))]
    · simp
    · exact Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero (Ne.symm hg))

/-- **Taylor's formula.** The Hasse derivative of multi-index `i` of `f` is the coefficient of
`Z ^ i` in `f (X + Z)`. -/
theorem coeff_taylor (i : σ →₀ ℕ) (f : MvPolynomial σ R) :
    coeff i (aeval (fun h => C (X h) + X h : σ → MvPolynomial σ (MvPolynomial σ R)) f) =
      mvHasseDeriv i f := by
  classical
  induction f using MvPolynomial.induction_on generalizing i with
  | C a => rw [mvHasseDeriv_C, aeval_C, MvPolynomial.algebraMap_apply, coeff_C]; rfl
  | add f g hf hg => rw [map_add, coeff_add, hf, hg, map_add]
  | mul_X f h hf =>
    rw [mul_comm f, map_mul, aeval_X, mvHasseDeriv_X_mul, add_mul, coeff_add, coeff_C_mul, hf,
      coeff_X_mul', hf]

/-- **The Leibniz rule.** -/
theorem mvHasseDeriv_mul [DecidableEq σ] (i : σ →₀ ℕ) (f g : MvPolynomial σ R) :
    mvHasseDeriv i (f * g) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, mvHasseDeriv p.1 f * mvHasseDeriv p.2 g := by
  rw [← coeff_taylor, map_mul, coeff_mul]
  exact Finset.sum_congr rfl fun p _ => by rw [coeff_taylor, coeff_taylor]

/-- The Hasse derivative of order `n` in one variable is the `n`-th iterate of the partial
derivative, divided by `n !`. -/
theorem factorial_smul_mvHasseDeriv (h : σ) (n : ℕ) (f : MvPolynomial σ R) :
    n.factorial • mvHasseDeriv (Finsupp.single h n) f = (pderiv h)^[n] f := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [map_add, smul_add, hf, hg, iterate_map_add]
  | monomial j a =>
    have h0 (n : ℕ) : ((Finsupp.single h n).prod fun g m => (j g).choose m) = (j h).choose n :=
      Finsupp.prod_single_index (h := fun g m => (j g).choose m) (Nat.choose_zero_right _)
    rw [mvHasseDeriv_monomial, h0]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← ih, map_nsmul, pderiv_monomial, ← map_nsmul,
        ← map_nsmul, tsub_tsub, ← Finsupp.single_add]
      congr 1
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, nsmul_eq_mul]
      have e : (((j h).choose (n + 1) : ℕ) : R) * ((n + 1 : ℕ) : R) =
          ((j h).choose n : ℕ) * ((j h - n : ℕ) : R) := by
        rw [← Nat.cast_mul, Nat.choose_succ_right_eq, Nat.cast_mul]
      calc ((n + 1).factorial : R) * (a * ((j h).choose (n + 1) : ℕ)) =
          n.factorial * a * (((j h).choose (n + 1) : ℕ) * ((n + 1 : ℕ) : R)) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
            ring
        _ = n.factorial * (a * ((j h).choose n : ℕ) * ((j h - n : ℕ) : R)) := by
            rw [e]
            ring


/-- For one variable the Hasse derivatives are those of `Polynomial`. -/
theorem uniqueAlgEquiv_mvHasseDeriv [Unique σ] (n : ℕ) (f : MvPolynomial σ R) :
    uniqueAlgEquiv R σ (mvHasseDeriv (Finsupp.single default n) f) =
      _root_.Polynomial.hasseDeriv n (uniqueAlgEquiv R σ f) := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | monomial j a =>
    have h0 : ((Finsupp.single default n).prod fun g m => (j g).choose m) =
        (j default).choose n :=
      Finsupp.prod_single_index (h := fun g m => (j g).choose m) (Nat.choose_zero_right _)
    rw [mvHasseDeriv_monomial, h0, uniqueAlgEquiv_monomial, uniqueAlgEquiv_monomial,
      _root_.Polynomial.hasseDeriv_monomial, mul_comm]
    simp

/-- In characteristic two the Hasse derivative of order two of `X ^ 2` is `1`. -/
theorem mvHasseDeriv_two_X_sq :
    mvHasseDeriv (Finsupp.single 0 2) (X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 2)) = 1 := by
  rw [X_pow_eq_monomial, mvHasseDeriv_monomial]
  simp [Finsupp.prod_single_index]

/-- In characteristic two the second partial derivative of `X ^ 2` is `0`. -/
theorem pderiv_pderiv_X_sq :
    pderiv 0 (pderiv 0 (X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 2))) = 0 := by
  rw [X_pow_eq_monomial, pderiv_monomial, pderiv_monomial]
  simp only [Finsupp.single_eq_same, Nat.cast_ofNat, show (2 : ZMod 2) = 0 from rfl, mul_zero,
    zero_mul, map_zero]

/-- The Hasse derivative of multi-index `(1, 2)` of `X ^ 3 Y ^ 4` is `18 X ^ 2 Y ^ 2`. -/
theorem mvHasseDeriv_X_pow_mul_Y_pow :
    mvHasseDeriv (Finsupp.single 0 1 + Finsupp.single 1 2)
      (X 0 ^ 3 * X 1 ^ 4 : MvPolynomial (Fin 2) ℤ) = C 18 * X 0 ^ 2 * X 1 ^ 2 := by
  have e : (X 0 ^ 3 * X 1 ^ 4 : MvPolynomial (Fin 2) ℤ) =
      monomial (Finsupp.single 0 3 + Finsupp.single 1 4) 1 := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]
  have e' : (C 18 * X 0 ^ 2 * X 1 ^ 2 : MvPolynomial (Fin 2) ℤ) =
      monomial (Finsupp.single 0 2 + Finsupp.single 1 2) 18 := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, monomial_mul, mul_one, mul_one]
  rw [e, e', mvHasseDeriv_monomial, Finsupp.prod_fintype _ _ fun _ => Nat.choose_zero_right _,
    Fin.prod_univ_two]
  congr 1
  · congr 1
    ext k
    fin_cases k <;> simp
  · simp [Nat.choose]


end Published.Polynomial.HasseDerivativeSanity

/-
Tests of the skew polynomial ring.
-/
import Canon.Published3.Algebra.SkewPolynomialRing.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Tests of the skew polynomial ring

* Products and coefficients of monomials, and a case that is not commutative.
* Homomorphisms from the ring are determined by the constants and the variable, and for the identity
  the ring is that of the ordinary polynomials.
-/

namespace Published3

namespace SkewPolynomialBasicSanity

open SkewPolynomialRing

universe u v

variable {R : Type u} [Ring R] {σ : R →+* R}

/-! ### The ring -/

/-- **The product of two monomials**: `(a xⁱ) (b xʲ) = a σⁱ(b) xⁱ⁺ʲ`. -/
theorem monomial_mul_monomial (a b : R) (i j : ℕ) :
    C σ a * X σ ^ i * (C σ b * X σ ^ j) = C σ (a * (σ ^ i) b) * X σ ^ (i + j) := by
  rw [mul_assoc, ← mul_assoc (X σ ^ i), pow_mul_comm (C σ) (X σ) X_mul_C, map_mul, pow_add]
  simp only [mul_assoc]

/-- The coefficients of a monomial. -/
theorem coeff_monomial (a : R) (i n : ℕ) :
    coeff (C σ a * X σ ^ i) n = if i = n then a else 0 :=
  letI := σ.iterateMulSemiringAction
  (congrArg (fun p => SkewPolynomial.coeff p n)
    (SkewPolynomial.C_mul_X_pow_eq_monomial (a := a) (n := i))).trans SkewPolynomial.coeff_monomial

/-- A skew polynomial is determined by its coefficients. -/
theorem ext_coeff {p q : SkewPolynomialRing σ} (h : ∀ n, coeff p n = coeff q n) : p = q :=
  SkewPolynomial.ext_iff.2 h

/-- An induction principle: what holds for monomials and for sums holds for all skew polynomials. -/
theorem induction_on {P : SkewPolynomialRing σ → Prop} (p : SkewPolynomialRing σ)
    (hm : ∀ a n, P (C σ a * X σ ^ n)) (ha : ∀ p q, P p → P q → P (p + q)) : P p :=
  have h₀ : C σ 0 * X σ ^ 0 = 0 := by rw [map_zero, zero_mul]
  letI := σ.iterateMulSemiringAction
  SkewPolynomial.induction p (h₀ ▸ hm 0 0 : P (0 : SkewPolynomialRing σ)) fun n a q _ _ hq =>
    ha _ q ((SkewPolynomial.C_mul_X_pow_eq_monomial (a := a) (n := n)) ▸ hm a n) hq

/-- The variable and the constants do not commute when `σ` is not the identity; for instance when it
exchanges the two components of `ℤ × ℤ`. -/
theorem X_mul_C_ne : X (RingEquiv.prodComm (R := ℤ) (S := ℤ)).toRingHom * C _ (1, 0) ≠
    C _ (1, 0) * X (RingEquiv.prodComm (R := ℤ) (S := ℤ)).toRingHom := by
  intro h
  have h := congrArg (fun p => coeff p 1) h
  have h₁ := coeff_monomial (σ := (RingEquiv.prodComm (R := ℤ) (S := ℤ)).toRingHom) (0, 1) 1 1
  have h₂ := coeff_monomial (σ := (RingEquiv.prodComm (R := ℤ) (S := ℤ)).toRingHom) (1, 0) 1 1
  rw [pow_one] at h₁ h₂
  rw [X_mul_C] at h
  exact absurd (h₁.symm.trans (h.trans h₂)) (by decide)

/-! ### Homomorphisms -/

/-- A ring homomorphism from the skew polynomial ring is determined by its values at the constants
and at the variable. -/
theorem hom_ext {T : Type v} [Semiring T] {f g : SkewPolynomialRing σ →+* T}
    (hC : ∀ a, f (C σ a) = g (C σ a)) (hX : f (X σ) = g (X σ)) : f = g :=
  RingHom.ext fun p => by
    induction p using induction_on with
    | hm a n => rw [map_mul, map_mul, map_pow, map_pow, hC, hX]
    | ha p q hp hq => rw [map_add, map_add, hp, hq]

/-- **For the identity the skew polynomials are the ordinary ones.** -/
theorem exists_equiv_polynomial (R : Type u) [Ring R] :
    ∃ e : SkewPolynomialRing (RingHom.id R) ≃+* Polynomial R,
      (∀ a, e (C _ a) = Polynomial.C a) ∧ e (X _) = Polynomial.X := by
  have h : ∀ a : R, Polynomial.X * Polynomial.C a = Polynomial.C (RingHom.id R a) * Polynomial.X :=
    fun a => Polynomial.X_mul_C a
  have h' : ∀ a : R, Commute (C (RingHom.id R) a) (X (RingHom.id R)) := fun a => (X_mul_C a).symm
  refine ⟨RingEquiv.ofRingHom (lift Polynomial.C Polynomial.X h)
    (Polynomial.eval₂RingHom' (C (RingHom.id R)) (X (RingHom.id R)) h') ?_ ?_,
    lift_C _ _ h, lift_X _ _ h⟩
  · refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · exact (congrArg _ (Polynomial.eval₂_C _ _)).trans (lift_C _ _ h a)
    · exact (congrArg _ (Polynomial.eval₂_X _ _)).trans (lift_X _ _ h)
  · refine hom_ext (fun a => ?_) ?_
    · exact (congrArg _ (lift_C _ _ h a)).trans (Polynomial.eval₂_C _ _)
    · exact (congrArg _ (lift_X _ _ h)).trans (Polynomial.eval₂_X _ _)

end SkewPolynomialBasicSanity

end Published3

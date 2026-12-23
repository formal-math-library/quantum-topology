import Canon.Algebra.Lie.Restricted
import Canon.Lemmas.RingTheory.SkewPolynomialOre
import Canon.Published3.Algebra.EndomorphismAction
import Mathlib.Data.Complex.Basic

/-!
# Tests for the action of the natural numbers by the powers of an endomorphism

With this action the skew polynomials are the ring `R[X; φ]`. Two classical examples are the complex
numbers with complex conjugation, and the field `𝔽₂(t)` with the Frobenius endomorphism `a ↦ a²`: as
`t` is not a square, `X` and `t X` have no common right multiple but zero, though they have nonzero
common left multiples.
-/

namespace Published3.EndomorphismActionSanity

open Multiplicative

section General

variable {R : Type*} [Semiring R] (φ : R →+* R)

/-- The number `n` acts by `n` applications of the endomorphism. -/
theorem ofAdd_smul (n : ℕ) (a : R) :
    letI := endomorphismAction φ
    ofAdd n • a = φ^[n] a := by
  change (powersHom (R →+* R) φ (ofAdd n)) a = _
  rw [powersHom_apply, toAdd_ofAdd, RingHom.coe_pow]

/-- In the ring of skew polynomials the variable moves past a coefficient by the rule
`X a = φ(a) X`. -/
theorem X_mul_C (a : R) :
    letI := endomorphismAction φ
    (SkewPolynomial.X * SkewPolynomial.C a : SkewPolynomial R) =
      SkewPolynomial.C (φ a) * SkewPolynomial.X := by
  let _ := endomorphismAction φ
  have h : (ofAdd 1 • a : R) = φ a := ofAdd_smul φ 1 a
  rw [SkewPolynomial.C_mul_X_eq_monomial, ← h, ← SkewPolynomial.monomial_zero_left,
    SkewPolynomial.X_mul_monomial]
  rfl

/-- The identity gives the trivial action, so that the variable commutes with the coefficients. -/
theorem id_smul (m : Multiplicative ℕ) (a : R) :
    letI := endomorphismAction (RingHom.id R)
    m • a = a := by
  obtain ⟨n, rfl⟩ := ofAdd.surjective m
  rw [ofAdd_smul, RingHom.coe_id, Function.iterate_id, id]

end General

/-- Over the complex numbers with complex conjugation, the variable and the imaginary unit
anticommute. -/
theorem X_mul_C_I :
    letI := endomorphismAction (starRingEnd ℂ)
    (SkewPolynomial.X * SkewPolynomial.C Complex.I : SkewPolynomial ℂ) =
      SkewPolynomial.C (-Complex.I) * SkewPolynomial.X := by
  rw [X_mul_C, Complex.conj_I]

/-- The action behind the Frobenius-twisted polynomials is that of the Frobenius endomorphism. -/
theorem endomorphismAction_frobenius (R : Type*) [CommRing R] (p : ℕ) [ExpChar R p] :
    endomorphismAction (frobenius R p) = FrobeniusTwistedPolynomial.frobeniusAction R p :=
  rfl

section Frobenius

/-- Over `𝔽₂(t)` with the Frobenius endomorphism, `X` and `t X` have no common right multiple but
zero. -/
theorem eq_zero_of_X_mul_eq :
    letI := endomorphismAction (frobenius (RatFunc (ZMod 2)) 2)
    ∀ c d : SkewPolynomial (RatFunc (ZMod 2)),
      SkewPolynomial.X * c = SkewPolynomial.monomial 1 RatFunc.X * d → c = 0 ∧ d = 0 := by
  let _ := endomorphismAction (frobenius (RatFunc (ZMod 2)) 2)
  intro c d h
  refine SkewPolynomial.eq_zero_of_X_mul_eq_monomial_mul (fun a ha => ?_) h
  rw [ofAdd_smul, Function.iterate_one, frobenius_def] at ha
  exact RatFunc.sq_ne_X a ha

/-- But they have a nonzero common left multiple. -/
theorem exists_mul_X_eq :
    letI := endomorphismAction (frobenius (RatFunc (ZMod 2)) 2)
    ∃ c d : SkewPolynomial (RatFunc (ZMod 2)),
      c * SkewPolynomial.X = d * SkewPolynomial.monomial 1 RatFunc.X ∧
        c * SkewPolynomial.X ≠ 0 := by
  let _ := endomorphismAction (frobenius (RatFunc (ZMod 2)) 2)
  refine SkewPolynomial.exists_left_common_multiple ?_ ?_
  · rw [← SkewPolynomial.monomial_one_one_eq_X, Ne, SkewPolynomial.monomial_eq_zero_iff]
    exact one_ne_zero
  · rw [Ne, SkewPolynomial.monomial_eq_zero_iff]
    exact RatFunc.X_ne_zero

end Frobenius

end Published3.EndomorphismActionSanity

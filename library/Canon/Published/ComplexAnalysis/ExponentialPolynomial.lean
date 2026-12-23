/-
Exponential polynomials: finite sums of polynomials times exponentials.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring

/-!
# Exponential polynomials

An *exponential polynomial*, or quasipolynomial, is a function `ℂ → ℂ` of the form
`z ↦ p₁(z) e^(α₁ z) + ⋯ + pₙ(z) e^(αₙ z)` with polynomials `pᵢ` and complex numbers `αᵢ`, the
frequencies.

The data of such an expression, the polynomial at each frequency, are an element of the monoid
algebra `ℂ[X][ℂ]` of the additive monoid `ℂ` over the ring of polynomials, in which the monomial
`single α p` stands for `p(z) e^(α z)`.  The product of the monoid algebra is that of functions.

* `Published.ComplexAnalysis.exponentialPolynomial`: the homomorphism of algebras which sends the data of an
  exponential polynomial to the function.
-/

open AddMonoidAlgebra Polynomial

namespace Published.ComplexAnalysis

/-- The *exponential polynomial* with the polynomial coefficients `P`: the function
`z ↦ ∑ α, P α (z) * exp (α * z)` on the complex plane, where `P` gives a polynomial `P α` at each
complex frequency `α`, nonzero for finitely many `α`.  As a map from the monoid algebra of the
frequencies over the polynomials to the functions on the plane it is a homomorphism of algebras.

See more: standard textbooks -/
noncomputable def exponentialPolynomial : ℂ[X][ℂ] →ₐ[ℂ] (ℂ → ℂ) :=
  liftNCAlgHom (aeval fun z => z)
    { toFun := fun α z => Complex.exp (α.toAdd * z)
      map_one' := by
        funext z
        simp
      map_mul' := fun α β => by
        funext z
        rw [Pi.mul_apply, ← Complex.exp_add, toAdd_mul]
        ring_nf }
    fun _ _ => Commute.all _ _

end Published.ComplexAnalysis

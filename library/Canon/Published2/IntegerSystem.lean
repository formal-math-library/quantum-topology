/-
Certificates that a system of linear equations has no solution in integers.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Field.Rat

/-!
# Systems of linear equations without integer solutions

A system `A x = b` of linear equations with rational coefficients is hard to refute by search, but
whenever it has no solution in integers there is a short reason: a combination of the equations,
with rational weights, in which all coefficients are integers while the right side is not.

## Main definitions

* `Published2.IntegerSystem.IsCertificate A b y`: the weights `y` give such a reason.
-/

namespace Published2.IntegerSystem

open Matrix

/-- The rational row vector `y` is a *certificate* that the system `A x = b` of linear equations
with rational coefficients has no solution in integers: all entries of the row `y A` are integers,
and the number `y b` is not.

Original citation: Schrijver, Theory of Linear and Integer Programming.
See more: Shmonin, Integer Points in Polyhedra: Hermite normal form, computation and applications
(2009), Theorem 2
Convention: one weight for each equation, finitely many equations; with a common denominator `d` the weights are `y i / d` for integers `y i`. -/
def IsCertificate {m n : Type*} [Fintype m] (A : Matrix m n ℚ) (b y : m → ℚ) : Prop :=
  (∀ j, ∃ k : ℤ, (y ᵥ* A) j = k) ∧ ¬ ∃ k : ℤ, y ⬝ᵥ b = k

end Published2.IntegerSystem

/-
Evaluation of the elements of a Chekhov–Fock algebra at the square roots of shear coordinates.
-/
import Canon.Lemmas.Skein.QuantumTorus
import Canon.Skein.ChekhovFock
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Evaluation at shear coordinates

The generators `Z i` of the square root Chekhov–Fock algebra of an ideal triangulation stand
for the square roots of the shear coordinates `x i` of a hyperbolic metric along the edges.
When the parameter of the algebra is `1` the algebra is commutative, its elements are Laurent
polynomials in the `Z i`, and such a polynomial has a value at the metric: the number obtained
by the substitution `Z i = √(x i)`.

## Main definitions

* `Teichmuller.shearEval ω side x`: the linear form on the Chekhov–Fock algebra that sends the
  monomial with exponents `k` to the product of the numbers `√(x i) ^ k i`.
-/

open Complex

namespace Teichmuller

variable {F E : Type*} [Fintype F] [Fintype E]

/-- The evaluation of the elements of the Chekhov–Fock algebra of a labelling
`side : F → Fin 3 → E` at the numbers `x i`, one for every edge, read as shear coordinates: the
linear form that sends the monomial with exponents `k : E → ℤ`, a vector of the basis of the
algebra, to the product over the edges of the powers `√(x i) ^ k i` of the positive square
roots.

For the parameter `ω = 1` and positive numbers `x i` this is the algebra homomorphism from the
commutative algebra of Laurent polynomials in the generators `Z i` given by the substitution
`Z i = √(x i)`.  For another parameter it is the same substitution in every Weyl ordered
monomial, and it need not be multiplicative.

Shear coordinates are positive.  Outside this domain the value is a default: the square root of
a negative number is `0`, as for `Real.sqrt`, and a negative power of `0` is `0`. -/
noncomputable def shearEval (ω : ℂˣ) (side : F → Fin 3 → E) (x : E → ℝ) :
    Skein.ChekhovFock ℂ ω side →ₗ[ℂ] ℂ :=
  (Skein.QuantumTorus.basis ω (Surface.edgeForm side)).constr ℂ
    fun k => ∏ i, ((Real.sqrt (x i) : ℝ) : ℂ) ^ k i

end Teichmuller

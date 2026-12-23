/-
Pointed rational functions.
-/
import Canon.Published3.Cluster.BipartiteSeed
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Pointed rational functions

By the separation formula of Fomin and Zelevinsky every cluster variable is, in every seed, a
monomial in the variables of the seed times a polynomial with constant term `1` in the monomials
`ŷ_j`.  The exponent of the monomial is the extended `g`-vector, and the rational functions of this
form are called pointed.

## Main definition

* `Published3.Cluster.IsPointed R x B g f`: the rational function `f` is pointed at `g`.
-/

namespace Published3.Cluster

open MvPolynomial

/-- The rational function `f` is **pointed** at the exponent `g`, for the seed with the extended
cluster `x` and the exchange matrix `B`: it is a combination of finitely many Laurent monomials
`x ^ (g + B n)` with `n ≥ 0` in which `x ^ g` has the coefficient `1`.  In other words it is the
product of `x ^ g` and a polynomial with constant term `1` in the monomials `ŷ_j = ∏ x_i ^ b_ij`.

See more: standard notion (Qin, Triangular bases in quantum cluster algebras and monoidal categorification conjectures, Section 3)
Convention: the classical case, with coefficients in the ring `R`. Only finite sums are allowed; exponents on the frozen variables are part of `g`. -/
def IsPointed (R : Type*) [CommRing R] {F : Type*} [Field F] [Algebra R F] {ι κ : Type*} [Fintype ι]
    (x : ι → F) (B : Matrix ι κ ℤ) (g : ι → ℤ) (f : F) : Prop :=
  ∃ P : MvPolynomial κ R, constantCoeff P = 1 ∧ f = (∏ i, x i ^ g i) * aeval (yHat x B) P

end Published3.Cluster

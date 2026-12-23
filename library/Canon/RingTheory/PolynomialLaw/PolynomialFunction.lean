import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open MvPolynomial

namespace Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A function `f : V → K` on a vector space `V` over a field `K` is a *polynomial function*
if for every finite linearly independent family `e : Fin n → V` there is a polynomial
`P : MvPolynomial (Fin n) K` with `f (∑ i, x i • e i) = P (x)` for every `x : Fin n → K`. The
polynomial may depend on the family, and its degree is not bounded. Over a finite field every
function on a finite-dimensional space is a polynomial function.

Original citation: Milne, Abelian Varieties, §10.
See more: Wikipedia, Ring of polynomial functions.
Catalogue: nt-def-polynomial-function. -/
def IsPolynomialFunction (f : V → K) : Prop :=
  ∀ (n : ℕ) (e : Fin n → V), LinearIndependent K e →
    ∃ P : MvPolynomial (Fin n) K, ∀ x : Fin n → K, f (∑ i, x i • e i) = eval x P

/-- A function `f : V → K` on a vector space `V` over a field `K` is a *polynomial function of
degree at most `d`* if for every finite linearly independent family `e : Fin n → V` there is a
polynomial `P : MvPolynomial (Fin n) K` of total degree at most `d` with
`f (∑ i, x i • e i) = P (x)` for every `x : Fin n → K`. Milne's "of degree `d`" is read as this
upper bound: read as an exact degree it would fail for every `d > 0` already on the empty family.

Original citation: Milne, Abelian Varieties, §10.
See more: Wikipedia, Ring of polynomial functions.
Catalogue: nt-def-polynomial-function. -/
def IsPolynomialFunctionOfDegreeLE (f : V → K) (d : ℕ) : Prop :=
  ∀ (n : ℕ) (e : Fin n → V), LinearIndependent K e →
    ∃ P : MvPolynomial (Fin n) K,
      P.totalDegree ≤ d ∧ ∀ x : Fin n → K, f (∑ i, x i • e i) = eval x P

/-- A function `f : V → K` on a vector space `V` over a field `K` is a *homogeneous polynomial
function of degree `d`* if for every finite linearly independent family `e : Fin n → V` there is
a polynomial `P : MvPolynomial (Fin n) K`, homogeneous of degree `d` (`MvPolynomial.IsHomogeneous`;
the zero polynomial qualifies), with `f (∑ i, x i • e i) = P (x)` for every `x : Fin n → K`. The
zero function is homogeneous of every degree; for `d > 0` such a function vanishes at `0`.

Original citation: Milne, Abelian Varieties, §10.
See more: Wikipedia, Ring of polynomial functions.
Catalogue: nt-def-polynomial-function. -/
def IsHomogeneousPolynomialFunction (f : V → K) (d : ℕ) : Prop :=
  ∀ (n : ℕ) (e : Fin n → V), LinearIndependent K e →
    ∃ P : MvPolynomial (Fin n) K,
      P.IsHomogeneous d ∧ ∀ x : Fin n → K, f (∑ i, x i • e i) = eval x P

end Module

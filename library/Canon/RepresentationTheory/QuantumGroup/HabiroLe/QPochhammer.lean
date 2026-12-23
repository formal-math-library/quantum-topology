import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# The `q`-Pochhammer symbol in an algebra over `ℤ[q]`

For an element `x` of an algebra over the polynomial ring `ℤ[q]` and a natural number `n`, the
`q`-Pochhammer symbol is `(x; q)_n = (1 - x) (1 - x q) ⋯ (1 - x q ^ (n - 1))`. The algebra need
not be commutative: the symbol is used inside quantum groups. The powers of `q` are central, so
the factors commute with one another and the product does not depend on their order.

## Main definitions

* `Algebra.qPochhammer x n`: the symbol `(x; q)_n` in an algebra over `ℤ[X]`, where the variable
  `X` plays the role of `q`.
* `qPochhammerSymbol x q n`: the same product in an algebra over any commutative ring `R`
  with a chosen element `q` of `R`.
-/

open Polynomial

/-- The `q`-Pochhammer symbol `(x; q)_n` of an element `x` of an algebra `R` over the polynomial
ring `ℤ[X]`, whose variable `X` is written `q`: the product over `j = 0, 1, …, n - 1` of the
factors `1 - x * q ^ j`, where `q ^ j` stands for the image of `X ^ j` in `R`. For `n = 0` the
product is empty and the symbol is `1`. The factors are multiplied in increasing order of `j`;
they commute with one another, since the image of `ℤ[X]` is central in `R`.

See more: habiro-le-unified-simple-lie p.37 -/
noncomputable def Algebra.qPochhammer {R : Type*} [Ring R] [Algebra ℤ[X] R] (x : R) (n : ℕ) : R :=
  ((List.range n).map fun j => 1 - x * algebraMap ℤ[X] R (X ^ j)).prod

/-- The `q`-Pochhammer symbol `(x; q)_n` of an element `x` of an algebra `B` over a commutative
ring `R`, for an element `q` of `R`: the product over `j = 0, 1, …, n - 1` of the factors
`1 - q ^ j • x`, multiplied in increasing order of `j`. For `n = 0` it is `1`.

See more: habiro-le-unified-simple-lie p.37 -/
def qPochhammerSymbol {R B : Type*} [CommRing R] [Ring B] [Algebra R B] (x : B) (q : R)
    (n : ℕ) : B :=
  ((List.range n).map fun j => 1 - q ^ j • x).prod

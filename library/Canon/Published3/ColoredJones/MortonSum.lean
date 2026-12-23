/-
Morton's formula for the coloured Jones polynomials of the torus knots.
-/
import Canon.ColoredJones.Braid

/-!
# Morton's sum

The coloured Jones polynomials of the torus knot `T(p, q)` are given by a finite sum of
Rosso–Jones and Morton.  It is written here in the variable `A` of the Kauffman bracket, as an
element of `ℤ[A;A⁻¹]`, for the `N`-dimensional representation and in the normalisation in which
the unknot has the value `[N] = (A ^ (2 N) - A ^ (-2 N)) / (A ^ 2 - A ^ (-2))`.

## Main definitions

* `Published3.mortonSum p q N`: the sum.
-/

open LaurentPolynomial

namespace Published3

/-- Morton's sum for the torus knot `T(p, q)`, `p` and `q` coprime, and the colour `N`, the
dimension of the representation:

`A ^ (p q (1 - N ^ 2)) ∑ (A ^ (a m) - A ^ (b m)) / (A ^ 2 - A ^ (-2))`,

where `m` runs through `1 - N, 3 - N, …, N - 1`, the doubles of the summation index of the source,
and `a m = p q m ^ 2 - 2 (p + q) m + 2`, `b m = p q m ^ 2 - 2 (p - q) m - 2`.  Each quotient is the
monomial `A ^ (p q m ^ 2 - 2 p m)` times the quantum integer `[1 - q m]` at `A ^ 2`, and this is
how it is written here, with `A` the variable `T 1` of the Laurent polynomials.

See more: detcherry-kalfagianni-yang-tv-volume p.21
See more: garoufalidis-jones-slopes p.17
Convention: the `t` of the first source's formula is the bracket variable `A`, and the second source's `q` is `A ^ (-4)`, its colour `N - 1` and its value ours divided by `[N]`; the knot is the right-handed one for `p, q > 0`. -/
noncomputable def mortonSum (p q : ℤ) (N : ℕ) : LaurentPolynomial ℤ :=
  T (p * q * (1 - (N : ℤ) ^ 2)) *
    ∑ j ∈ Finset.range N,
      T (p * q * (2 * (j : ℤ) + 1 - N) ^ 2 - 2 * p * (2 * (j : ℤ) + 1 - N)) *
        QuantumGroup.qInt ColoredJones.v (1 - q * (2 * (j : ℤ) + 1 - N))

end Published3

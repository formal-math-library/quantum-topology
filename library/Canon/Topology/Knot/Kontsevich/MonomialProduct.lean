import Mathlib.Algebra.Free

/-!
# The product of non-associative monomials

A non-associative monomial of degree `n` in one variable `x` is a way of bracketing a product of
`n` copies of `x`: an element of length `n` of the free magma on one generator, with
`FreeMagma.of ()` for `x`. The product of two monomials is their product in the free magma.
-/

namespace NonAssocMonomial

/-- The product `u · v` of two non-associative monomials in one variable `x`. A monomial of
degree `n` is an element of length `n` of the free magma on one generator, `FreeMagma.of ()`
standing for `x`; the product is the monomial whose outermost multiplication has the factors
`u` and `v`. In writing, it is `u` followed by `v`, each of them in an extra pair of parentheses
unless it is `x` itself, so `x · x = xx` and `xx · xx = (xx)(xx)`. This is the multiplication of
Mathlib's `FreeMagma Unit`.
See more: cdm-vassiliev-book p.298
See more: cdm-vassiliev-book p.300
See more: cdm-vassiliev-book p.298 -/
def product (u v : FreeMagma Unit) : FreeMagma Unit :=
  u * v

end NonAssocMonomial

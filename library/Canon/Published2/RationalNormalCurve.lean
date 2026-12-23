/-
The rational normal curve.
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Fin.Rev

/-!
# The rational normal curve

The Veronese map of degree `d` sends a point of the projective line to the point of the projective
space of dimension `d` with the monomials of degree `d` as homogeneous coordinates.  Its image is
the rational normal curve, for `d = 2` a conic.

## Main definition

* `Published2.RationalNormalCurve.veronese d`: the Veronese map of degree `d` in homogeneous
  coordinates.
-/

namespace Published2.RationalNormalCurve

/-- The *Veronese map* of degree `d` of the line, in homogeneous coordinates:
`(x₀, x₁) ↦ (x₀ᵈ, x₀ᵈ⁻¹ x₁, …, x₁ᵈ)`.  It parametrises the rational normal curve.

For `d = 2` it sends the fraction `p / q`, as the point `(q, p)` of the projective line, to the
point `(q², q p, p²)` of the conic `y₀ y₂ = y₁²`.

See more: standard textbooks
Convention: the map is given on vectors, over any commutative ring; the monomials are ordered by the exponent of the second coordinate, and have no binomial coefficients. -/
def veronese {R : Type*} [CommRing R] (d : ℕ) (x : Fin 2 → R) (i : Fin (d + 1)) : R :=
  x 0 ^ (i.rev : ℕ) * x 1 ^ (i : ℕ)

end Published2.RationalNormalCurve

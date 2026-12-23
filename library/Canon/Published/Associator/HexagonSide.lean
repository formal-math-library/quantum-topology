import Canon.Associator.Drinfeld

/-!
# The right-hand side of the hexagon relation

The right-hand sides of Drinfeld's two hexagon relations for a series `φ` in two noncommuting
variables contain inverses of values of `φ`.  The two-cycle relation `φ(X, Y) φ(Y, X) = 1` turns
these inverses into values of `φ`, and both sides then have the same shape.

## Main definitions

* `Published.Associator.hexagonSide μ φ a b c`: the common expression, at three elements.
-/

open Associator

namespace Published.Associator

variable {k : Type*} [CommRing k] [Algebra ℚ k] {S : Type*} [Ring S] [Algebra k S]

/-- The right-hand side
`φ(c, a) exp(μ c / 2) φ(b, c) exp(μ b / 2) φ(a, b)`
of the hexagon relation for a series `φ` in two noncommuting variables and a scalar `μ`, at three
elements `a`, `b`, `c` of an algebra.  It is the side of the first relation, with the factor
`φ(c, b)⁻¹` replaced by `φ(b, c)`, for `a = t₁₂`, `b = t₂₃`, `c = t₁₃`; exchanging `a` and `b`
gives the side of the second relation, rewritten in the same way.  The three-cycle relation says
that for `a + b + c = 0` it is inverse to `exp(μ a / 2)`.

See more: furusho-pentagon-hexagon-equations p.7, furusho-pentagon-hexagon-equations p.2, furusho-pentagon-hexagon-equations p.6
Convention: a power series in a central variable, whose term of degree `d` collects the products of `d` of the elements `a`, `b`, `c`; any series `φ` is allowed, not only a group-like one. -/
noncomputable def hexagonSide (μ : k) (φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2)))
    (a b c : S) : PowerSeries S :=
  eval φ c a * expSeries ((2⁻¹ : ℚ) • μ) c * eval φ b c * expSeries ((2⁻¹ : ℚ) • μ) b * eval φ a b

end Published.Associator

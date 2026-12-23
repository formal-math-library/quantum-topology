/-
Valuations with one-dimensional leaves.
-/
import Mathlib.RingTheory.Valuation.Basic

/-!
# Valuations with one-dimensional leaves

A valuation of an algebra over a field measures the leading term of an element.  It has
one-dimensional leaves when elements with the same value have proportional leading terms, as for the
degree of polynomials in one variable.

## Main definitions

* `Published3.HasOneDimensionalLeaves k v`: the valuation `v` of a `k`-algebra has one-dimensional
  leaves.
-/

namespace Published3

variable {A Γ₀ : Type*} [Ring A] [LinearOrderedCommMonoidWithZero Γ₀]

/-- The valuation `v` of the algebra `A` over the field `k` *has one-dimensional leaves*: it does
not see scalars, `v c = 1` for every `c ≠ 0` in `k`, and any two nonzero elements `f` and `g` with
the same value have proportional leading terms, which means that `g - c f` has a smaller value for
some scalar `c`.

So for every value `γ` the elements of value at most `γ`, modulo those of value less than `γ`, form
a space of dimension at most one over `k`, the leaf at `γ`; and only `0` has the value `0`.

See more: standard notion (Kaveh and Khovanskii, Newton–Okounkov bodies, semigroups of integral points, graded algebras and intersection theory, Part II)
Convention: Mathlib's valuations are written multiplicatively and the leading term has the largest value, as for the degree; the source writes its values additively and the leading term has the smallest value, which is the same notion for the opposite order. The algebra need not be commutative. -/
structure HasOneDimensionalLeaves (k : Type*) [Field k] [Algebra k A] (v : Valuation A Γ₀) :
    Prop extends v.IsTrivialOn k where
  exists_lt : ∀ f g, f ≠ 0 → v f = v g → ∃ c : k, v (g - c • f) < v g

end Published3

import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs

/-!
# The truncated `q`-exponential

The universal R-matrix of quantum `sl₂` is, up to its Cartan part, the `q`-exponential of a multiple
of `E ⊗ F`. On a finite-dimensional module only finitely many powers of `E ⊗ F` are not zero, and at
a root of unity only finitely many terms are defined, so that a finite part of the series is used.

## Main definitions

* `Published3.truncatedQExp t N x`: the sum of the first `N` terms of the `q`-exponential.
-/

namespace Published3

/-- The **truncated `q`-exponential** with base `t` of an element `x` of an algebra over a field:
the sum `∑ x ^ m / (m)_t!` of the terms with `m < N` of the `q`-exponential, where
`(m)_t! = (1)_t (2)_t ⋯ (m)_t` and `(j)_t = 1 + t + ⋯ + t ^ (j - 1)`.

See more: standard notion (the sum in the R-matrix of quantum `sl₂` at a root of unity)
Convention: a term with `(m)_t! = 0`, which occurs only at a root of unity, is zero. -/
def truncatedQExp {k A : Type*} [Field k] [Ring A] [Algebra k A] (t : k) (N : ℕ) (x : A) : A :=
  ∑ m ∈ Finset.range N, (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), t ^ l)⁻¹ • x ^ m

end Published3

import Mathlib.Algebra.Notation.Defs
import Mathlib.Order.Defs.Unbundled

/-!
# Strict Monge arrays

An array of numbers is a Monge array when in every pair of rows and pair of columns the sum over
the diagonal is at most the sum over the antidiagonal.  It is strictly Monge when the diagonal sum
is always smaller; then the identity is the only permutation of least weight.

## Main definitions

* `Published3.IsStrictMonge`: an array is strictly Monge.
-/

namespace Published3

/-- The array `φ`, with rows indexed by `ι` and columns by `κ`, is **strictly Monge**: for any two
rows `i < i'` and any two columns `j < j'` the sum of the entries at `(i, j)` and `(i', j')` is less
than the sum of those at `(i, j')` and `(i', j)`.

See more: standard textbooks
Convention: the Monge property is that of minimisation, the diagonal sum being the smaller one. -/
def IsStrictMonge {ι κ α : Type*} [LT ι] [LT κ] [Add α] [LT α] (φ : ι → κ → α) : Prop :=
  ∀ ⦃i i' : ι⦄, i < i' → ∀ ⦃j j' : κ⦄, j < j' → φ i j + φ i' j' < φ i j' + φ i' j

end Published3

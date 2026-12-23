import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.List.OfFn

/-!
# The product of the chain relation

The Dehn twists about a chain of simple closed curves on a surface satisfy the chain relation: a
power of their product is the twist, or the product of the twists, about the boundary of a
neighbourhood of the chain.

## Main definitions

* `Published3.chainProduct t`: the power of the product of `t 0, …, t (k - 1)` in that relation.
-/

namespace Published3

/-- The left side of the **chain relation** for `k` elements `t₁, …, t_k` of a monoid:
`(t₁ t₂ ⋯ t_k) ^ (2 k + 2)` if `k` is even and `(t₁ t₂ ⋯ t_k) ^ (k + 1)` if `k` is odd. If the
`t_i` are the Dehn twists about a chain of `k` simple closed curves, it is the twist about the
boundary curve of a neighbourhood of the chain for even `k`, and the product of the twists about the
two boundary curves for odd `k`. So `(t₁ t₂) ^ 6` and `(t₁ t₂ t₃ t₄) ^ 10` are the twists about the
boundary of a subsurface with one handle and with two handles.

See more: ozsvath-szabo-heegaard-floer-homologies p.23 ; korkmaz-low-dimensional-homology p.2
Convention: the sources print the cases of two and three curves; the general one is standard (Farb–Margalit, A Primer on Mapping Class Groups, Proposition 4.12). -/
def chainProduct {M : Type*} [Monoid M] {k : ℕ} (t : Fin k → M) : M :=
  (List.ofFn t).prod ^ (if Even k then 2 * k + 2 else k + 1)

end Published3

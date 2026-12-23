/-
Split reductive Lie algebras.
-/
import Canon.Lie.Reductive
import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.Algebra.Lie.Weights.Basic

/-!
# Split reductive Lie algebras

A Cartan subalgebra of a reductive Lie algebra is splitting when all eigenvalues of its elements on
the Lie algebra lie in the ground field.  The Lie algebra of a split reductive group is split by the
Lie algebra of a split maximal torus, and over an algebraically closed field every Cartan subalgebra
is splitting.

## Main definitions

* `Published2.IsSplitReductive h`: the subalgebra `h` makes a Lie algebra split reductive.
-/

namespace Published2

/-- The pair of a Lie algebra `g` over a field `k` of characteristic zero and a subalgebra `h` is a
**split reductive Lie algebra**: `g` is reductive, and `h` is a splitting Cartan subalgebra of `g`,
that is, a Cartan subalgebra for which all endomorphisms `ad x` of `g` with `x ∈ h` are
triangularizable over `k`.

Original citation: Bourbaki, Lie Groups and Lie Algebras.
See more: standard notion (Wikipedia, Split Lie algebra) -/
structure IsSplitReductive {k g : Type*} [Field k] [CharZero k] [LieRing g] [LieAlgebra k g]
    (h : LieSubalgebra k g) : Prop where
  /-- The Lie algebra is reductive. -/
  isReductive : LieAlgebra.IsReductive k g
  /-- The subalgebra is a Cartan subalgebra. -/
  isCartanSubalgebra : h.IsCartanSubalgebra
  /-- The elements of the subalgebra act by triangularizable endomorphisms. -/
  isTriangularizable : LieModule.IsTriangularizable k h g

end Published2

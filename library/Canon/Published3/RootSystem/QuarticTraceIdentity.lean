/-
The quartic trace identity of a root system.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# The quartic trace identity

Let `X` be an element of a simple Lie algebra in a representation.  For the exceptional Lie algebras
and for `A₁` and `A₂`, which have no independent invariant of degree four, `Tr X⁴` is a fixed
multiple of `(Tr X²)²`.  On a Cartan subalgebra both traces are sums over the weights of the
representation.

## Main definitions

* `Published3.HasQuarticTraceIdentity φ c`: this identity for the weights `φ`, with the constant
  `c`.
-/

namespace Published3

/-- The **quartic trace identity** with the constant `c` for a finite family `φ` of linear forms,
such as the roots of a root system: the sum of the fourth powers of their values at any `x` is `c`
times the square of the sum of the squares of these values.  If `φ` lists the weights of a
representation of a semisimple Lie algebra, each as often as its multiplicity, this is Okubo's
identity `Tr X⁴ = c (Tr X²)²` for `X` in the Cartan subalgebra; the roots give the adjoint
representation.

See more: Chayet, Garibaldi, A class of continuous non-associative algebras arising from algebraic
groups including E8, arXiv:2005.07618, §10, Lemma 10.1 and the paragraph before it (after Okubo,
1979)
Convention: stated for the values on a Cartan subalgebra, and for any finite family of linear forms over a commutative ring. -/
def HasQuarticTraceIdentity {ι R N : Type*} [Fintype ι] [CommRing R] [AddCommGroup N] [Module R N]
    (φ : ι → Module.Dual R N) (c : R) : Prop :=
  ∀ x, ∑ i, φ i x ^ 4 = c * (∑ i, φ i x ^ 2) ^ 2

end Published3

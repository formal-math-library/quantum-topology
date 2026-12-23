import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

/-!
# The reduced Euler characteristic

The reduced Euler characteristic of a simplicial complex counts the simplices with signs, the empty
one included.  For the order complex of an open interval of a partially ordered set it is a value of
the Möbius function.

## Main definitions

* `Published2.reducedEulerChar K`: the reduced Euler characteristic of `K`.
-/

namespace Published2

/-- The *reduced Euler characteristic* of a finite simplicial complex `K`: the sum of `(-1) ^ dim s`
over the simplices `s` of `K` and the empty set, which has dimension `-1`.  So it is the Euler
characteristic minus one.

See more: standard textbooks
Convention: a simplex is its finite set of vertices, so `dim s` is one less than their number, and the exponent below is `dim s + 2`; for a complex with infinitely many simplices the value is zero. -/
noncomputable def reducedEulerChar {V : Type*} (K : PreAbstractSimplicialComplex V) : ℤ :=
  ∑ᶠ s ∈ insert ∅ K.faces, (-1) ^ (s.card + 1)

end Published2

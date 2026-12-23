/-
The crossing of two blocks of strands in the Hecke algebra of type A.
-/
import Canon.Published2.HeckeA.StandardBasis
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The crossing of two blocks of strands

Each permutation has an element in the Hecke algebra, the vector of the standard basis.  For the
permutation that moves a block of `m` strands across a block of `n` strands this element is the
crossing of the two blocks.

## Main definition

* `Published3.Hecke.blockCrossing a b m n`: the element of the exchange of two blocks.
-/

namespace Published3.Hecke

/-- The **crossing of two blocks of strands** in the Hecke algebra on `m + n` strands: the element
`g_π` of the permutation `π` that moves the first `m` points, in their order, behind the last `n`
points.  It is the product of the `m n` crossings of a strand of the first block with one of the
second.

See more: jordans-sl-n-type p.7
Convention: points are numbered from 0; any quadratic relation `g² = a g + b`, where the source has `a = q - 1`, `b = q`. -/
noncomputable def blockCrossing {R : Type*} [CommRing R] (a b : R) (m n : ℕ) :
    HeckeAlgebraB R a b (m + n) :=
  Published2.HeckeA.standardBasis a b (m + n) (finAddFlip.trans (finCongr (Nat.add_comm n m)))

end Published3.Hecke

/-
The words in the presentation of the group of a double twist knot.
-/
import Mathlib.Algebra.Group.Int.Even
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The groups of double twist knots

The double twist knot `J(k, 2 n)` has a band of `k` half twists and a band of `n` full twists at
right angles.  Its group has two generators `a` and `b` and the single relation `wⁿ a = b wⁿ`, where
the word `w` depends only on the band of `k` half twists.

## Main definition

* `Published3.doubleTwistWord k`: the word `w`.
-/

namespace Published3

open FreeGroup (of)

/-- The word `w` in the presentation `⟨a, b | wⁿ a = b wⁿ⟩` of the group of the double twist knot
`J(k, 2 n)`, where `a = of 0` and `b = of 1` are meridians.  It is `(b a⁻¹)ᵐ (b⁻¹ a)ᵐ` for an even
number `k = 2 m` of half twists and `(b a⁻¹)ᵐ b a (b⁻¹ a)ᵐ` for an odd number `k = 2 m + 1`.  Here
`J(2, -2)` is the figure-eight knot and `J(2, 2)` is a trefoil.

See more: Tran, Volumes of double twist knot cone-manifolds, arXiv:1512.08165, Section 3.1 (after Hoste,
Shanahan, 2004)
See more: detcherry-kalfagianni-sikora-small-manifolds p.25
Convention: the relation is written `wⁿ a = b wⁿ`, as for Schubert's words of two-bridge knots; with the two letters exchanged it reads `a wⁿ = wⁿ b`. -/
def doubleTwistWord (k : ℤ) : FreeGroup (Fin 2) :=
  (of 1 * (of 0)⁻¹) ^ (k / 2) * (if Even k then 1 else of 1 * of 0) * ((of 1)⁻¹ * of 0) ^ (k / 2)

end Published3

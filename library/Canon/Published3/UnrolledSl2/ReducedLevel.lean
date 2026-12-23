/-
The integer `r'` that belongs to the level `r` of the unrolled quantum group of `sl(2)`.
-/
import Mathlib.Algebra.Ring.Parity

/-!
# The integer `r'`

The invariants of 3-manifolds from the unrolled quantum group of `sl(2)` at `q = exp (π i / r)`
depend on the parity of the level `r`: in place of `r` they often have the integer `r'` of this
file, the order of `q ^ 4`.

## Main definitions

* `Published3.UnrolledSl2.reducedLevel r`: the integer `r'`.
-/

namespace Published3.UnrolledSl2

/-- The integer `r'` of the unrolled quantum group of `sl(2)` at level `r`: it is `r` for odd `r`
and `r / 2` for even `r`.

See more: bcgp-non-semisimple-tqft p.6
Convention: the same formula is kept for the levels `0`, `1` and those divisible by `4`, which the source leaves out. -/
def reducedLevel (r : ℕ) : ℕ :=
  if Even r then r / 2 else r

end Published3.UnrolledSl2

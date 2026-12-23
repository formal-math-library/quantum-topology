/-
The scalar of the twist on the typical modules of the unrolled quantum group of `sl(2)`.
-/
import Canon.CGP.Scalars

/-!
# The scalar `θ_α` of a framing twist

Let `q = exp (π i / r)`.  The twist of the weight modules of the unrolled quantum group of `sl(2)`
acts on the module `V_α`, of dimension `r` and highest weight `α + r - 1`, by a scalar.  A framed
strand coloured `α` is multiplied by the same scalar when its framing grows by one.

## Main definitions

* `Published3.UnrolledSl2.twistScalar r α`: the number `q ^ ((α ^ 2 - (r - 1) ^ 2) / 2)`.
-/

namespace Published3

namespace UnrolledSl2

/-- The scalar `θ_α = q ^ ((α ^ 2 - (r - 1) ^ 2) / 2)`, for `q = exp (π i / r)` and a complex
number `α`: the factor of one positive full twist in the framing of a strand coloured by the
module `V_α` of the unrolled quantum group of `sl(2)`.

See more: costantino-geer-patureau-surgery-non-semisimple p.18
See more: costantino-geer-patureau-surgery-non-semisimple p.8
See more: bcgp-non-semisimple-tqft p.46
Convention: the sources take `r ≥ 2` and `α` outside `ℤ ∖ r ℤ`; the same formula is kept for the other values, and for `r = 0` the value is `1`. -/
noncomputable def twistScalar (r : ℕ) (α : ℂ) : ℂ :=
  CGP.qPow r ((α ^ 2 - ((r : ℂ) - 1) ^ 2) / 2)

end UnrolledSl2

end Published3

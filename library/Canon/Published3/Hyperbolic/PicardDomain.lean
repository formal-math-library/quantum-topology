/-
The standard fundamental domain of the Picard group.
-/
import Canon.Hyperbolic.UpperHalfSpace

/-!
# The fundamental domain of the Picard group

The Picard group `PSL(2, ℤ[i])` is the group of the Möbius transformations whose coefficients are
Gaussian integers.  It acts on hyperbolic 3-space, the upper half-space, as a discrete group of
isometries.

## Main definition

* `Published3.Hyperbolic.picardDomain`: the standard fundamental domain of the Picard group.
-/

namespace Published3.Hyperbolic

open _root_.Hyperbolic

/-- The **standard fundamental domain of the Picard group** `PSL(2, ℤ[i])` in the upper half-space:
the points `(z, t)` over the rectangle `|Re z| ≤ 1/2`, `0 ≤ Im z ≤ 1/2` that lie on or above the
unit hemisphere `|z|² + t² = 1`.

See more: standard textbooks
See more: thurston-gt3m-notes p.181 -/
def picardDomain : Set UpperHalfSpace :=
  {p | |p.z.re| ≤ 1 / 2 ∧ 0 ≤ p.z.im ∧ p.z.im ≤ 1 / 2 ∧ 1 ≤ Complex.normSq p.z + p.t ^ 2}

end Published3.Hyperbolic

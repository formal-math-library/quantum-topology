/-
The families of points in which exactly the points of one set of indices coincide.
-/
import Mathlib.Data.Set.Basic

/-!
# The open diagonals of a power of a space

In the power `M ^ A` of a space `M`, the diagonal of a set `S` of indices consists of the families
in which the points with indices in `S` coincide.  Its open part is the stratum on which these
points have come together and no others.

## Main definitions

* `Published3.IsOnOpenDiagonal S c`: in the family `c` exactly the points with indices in `S`
  coincide.
-/

namespace Published3

/-- The family `c` of points lies on the **open diagonal** of the set `S` of indices: two points
with different indices coincide if and only if both indices belong to `S`. So it is a configuration
of distinct points whose indices form the set `A/S`, that is, `A` with the elements of `S`
identified. In space these families are the limits of configurations of distinct points of which
just those in the one subset `S` approach the same point.

See more: thurston-integral-expressions-vassiliev p.6
See more: thurston-integral-expressions-vassiliev p.7
Convention: the configuration is a map on `A`, where the source writes one on `A/S`; a set `S` with at most one element is allowed, and its open diagonal consists of the families of distinct points. -/
def IsOnOpenDiagonal {A M : Type*} (S : Set A) (c : A → M) : Prop :=
  ∀ a b, c a = c b ↔ a = b ∨ (a ∈ S ∧ b ∈ S)

end Published3

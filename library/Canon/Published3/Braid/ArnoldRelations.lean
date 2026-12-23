import Canon.Braid.Arnold

/-!
# Arnold's relations

The generators of Arnold's algebra are indexed by the unordered pairs of different points; they
anticommute, have square zero, and satisfy one relation with three terms for each triple of
different points.  Here the same relations are stated for any family of elements of a ring.

## Main definitions

* `Published3.IsArnoldFamily ω`: the elements `ω i j` of a ring satisfy Arnold's relations.
-/

namespace Published3

/-- The elements `ω i j` of a ring, one for each pair of points of `ι`, satisfy **Arnold's
relations**: `ω i j = ω j i`, they anticommute and have square zero, and
`ω i j * ω j k + ω j k * ω k i + ω k i * ω i j = 0` for any three different points.

See more: standard textbooks
Convention: the family is also given at equal points, where there is no generator and it has to be `0`; the ring need not be commutative. -/
structure IsArnoldFamily {ι A : Type*} [Ring A] (ω : ι → ι → A) : Prop where
  /-- The order of the two points does not matter. -/
  symm : ∀ i j : ι, ω i j = ω j i
  /-- There is no element for a point and itself. -/
  diag : ∀ i : ι, ω i i = 0
  /-- Squares vanish. -/
  sq : ∀ i j : ι, ω i j * ω i j = 0
  /-- The elements anticommute. -/
  anticomm : ∀ i j k l : ι, ω i j * ω k l = -(ω k l * ω i j)
  /-- The relation with three terms, for three different points. -/
  threeTerm : ∀ i j k : ι, i ≠ j → j ≠ k → k ≠ i →
    ω i j * ω j k + ω j k * ω k i + ω k i * ω i j = 0

end Published3

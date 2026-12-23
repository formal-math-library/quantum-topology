import Mathlib.Data.PNat.Basic

/-!
# The set of labels of a planar network

In Jones's planar algebras the boxes of a planar network carry labels.  The labels come as a
family of sets `L i`, one for each positive integer `i`, the labels of the boxes of size `i`,
and the set of labels is the disjoint union of the family.

## Main definitions

* `PlanarAlgebraB.LabelSet L`: the disjoint union `∐_{i ≥ 1} L i` of a family of sets indexed
  by the positive integers.
-/

universe u

namespace PlanarAlgebraB

/-- The set of labels `L = ∐_{i ≥ 1} L_i` of a family of sets `L_i` indexed by the positive
integers `i = 1, 2, 3, …`: the disjoint union of the family, in which `⟨i, x⟩` is the element `x`
of the `i`-th component `L_i`.

See more: jones-planar-algebras-i p.13
See more: jones-planar-algebras-i p.13 -/
def LabelSet (L : ℕ+ → Type u) : Type u :=
  Σ i, L i

end PlanarAlgebraB

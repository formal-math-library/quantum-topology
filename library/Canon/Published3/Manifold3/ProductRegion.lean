/-
The product region between two parallel surfaces.
-/
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.UnitInterval

/-!
# Product regions

Two disjoint closed surfaces in a 3-manifold are parallel when they are the two ends of an embedded
copy of `S × [0, 1]`, the product region between them.

## Main definitions

* `Published3.IsProductRegion W S S'`: the set `W` is a product region between `S` and `S'`.
-/

namespace Published3

/-- The set `W` is a **product region** between the subsets `S` and `S'` of a space `M`, in practice
two closed surfaces in a 3-manifold: it is an embedded copy of `S × [0, 1]` whose end `S × {0}` is
`S` and whose end `S × {1}` is `S'`.  Surfaces with a product region between them are parallel.
The region is part of the data, for there can be several: two level tori of the 3-torus bound one
on either side.

See more: standard notion (the product region between two parallel surfaces)
See more: lackenby-certification-knottedness p.16
Convention: the parametrisation starts at the inclusion of `S`; the interior of `W` may meet other surfaces. -/
def IsProductRegion {M : Type*} [TopologicalSpace M] (W S S' : Set M) : Prop :=
  ∃ h : S × unitInterval → M, Topology.IsEmbedding h ∧ (∀ s : S, h (s, 0) = s) ∧
    Set.range (fun s => h (s, 1)) = S' ∧ Set.range h = W

end Published3

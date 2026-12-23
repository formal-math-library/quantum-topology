/-
The closed product neighbourhood of a two-sided surface.
-/
import Canon.Topology.ThreeManifold.TwoSided

/-!
# The closed product neighbourhood of a two-sided surface

A two-sided surface `F` of a 3-manifold `M` has a bicollar, that is, an open product neighbourhood
`F × ℝ`.  The part `F × [-1, 1]` of it is a closed product neighbourhood of the surface, bounded by
two parallel copies `F × {-1}` and `F × {1}` of the surface.

## Main definition

* `Published2.TwoSidedSurface.closedNeighbourhood C`: the closed product neighbourhood given by the
  bicollar `C`.
-/

open Set

namespace Published2.TwoSidedSurface

variable {F M : Type*} [TopologicalSpace F] [TopologicalSpace M] {f : C(F, M)}

/-- The **closed product neighbourhood** `F × [-1, 1]` of the two-sided surface `F` of `M`, the part
of the bicollar `C : F × ℝ → M` between the levels `-1` and `1`.

See more: hara-kitayama-character-varieties-splittings p.10
Convention: `F` and `M` are any spaces, as for bicollars; the neighbourhood is a closed subset when `F` is compact and `M` is Hausdorff, as in the source. -/
def closedNeighbourhood (C : f.Bicollar) : Set M :=
  C.toFun '' (univ ×ˢ Icc (-1) 1)

end Published2.TwoSidedSurface

/-
The map to the circle that is dual to a two-sided hypersurface.
-/
import Canon.Topology.ThreeManifold.TwoSided

/-!
# Collapse maps of bicollars

A closed hypersurface with a collar on both sides has a map to the circle that runs once round the
circle across the collar and is constant outside it.  On a manifold this map represents the class in
first cohomology that is Poincaré dual to the hypersurface.

## Main definition

* `Published3.IsCollapseMap C u`: the map `u` to the circle is the collapse map of the bicollar `C`.
-/

namespace Published3

variable {F M : Type*} [TopologicalSpace F] [TopologicalSpace M] {f : C(F, M)}

/-- The map `u : M → S¹` is the **collapse map** of the bicollar `C` of the map `f : F → M`, an open
embedding of `F × ℝ` that is `f` on `F × {0}`.  On the collar `F × [-1, 1]` it is
`(x, t) ↦ -exp (π i t)`, so it runs once round the circle, counterclockwise, with the value `-1` on
the image of `f`; outside the collar it is `1`.

See more: standard textbooks -/
def IsCollapseMap (C : f.Bicollar) (u : C(M, Circle)) : Prop :=
  C.IsCollapse u

end Published3

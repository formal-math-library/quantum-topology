import Canon.CombinatorialMap.Surface

/-!
# Surfaces whose components are tori

A closed connected oriented surface is a torus when its Euler characteristic is zero.

## Main definitions

* `Published3.CombinatorialMap.IsUnionOfTori`: all components of the surface of a map are tori.
-/

namespace Published3.CombinatorialMap

/-- The surface of the combinatorial map `M` is a disjoint union of tori: each of its connected
components has Euler characteristic zero. If all faces are triangles, this says that each component
has half as many vertices as triangles. The empty surface is included.

See more: standard textbooks -/
def IsUnionOfTori {D V E F : Type*} [Finite D] (M : CombinatorialMapB D V E F) : Prop :=
  ∀ c : M.Component, M.componentEulerChar c = 0

end Published3.CombinatorialMap

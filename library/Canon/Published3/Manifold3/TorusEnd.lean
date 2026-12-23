import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Torus ends

A non-compact 3-manifold may have an end that is the product of a torus and a ray, such as the end
of a knot complement along the knot or a rank two cusp of a hyperbolic 3-manifold.

## Main definition

* `Published3.Manifold3.IsTorusEnd e`: the map `e` from the product of the torus and the ray
  `[0, ∞)` parametrises an end.
-/

open Topology

open scoped NNReal

namespace Published3.Manifold3

/-- The map `e` parametrises a **torus end** of the space `X`, an end that is homeomorphic to
`T² × [0, ∞)`: it is a homeomorphism of `T² × [0, ∞)` onto a closed subset of `X` and maps
`T² × (0, ∞)` onto an open one. Going to infinity along the ray one leaves every compact subset of
`X`, and the torus `T² × {0}` separates the end from the rest of `X`.

See more: thurston-gt3m-notes p.114
Convention: the torus is the product of two unit circles; `X` is any topological space, in the source a 3-manifold, and may have other ends. -/
def IsTorusEnd {X : Type*} [TopologicalSpace X] (e : (Circle × Circle) × ℝ≥0 → X) : Prop :=
  IsClosedEmbedding e ∧ IsOpen (e '' {p | 0 < p.2})

end Published3.Manifold3

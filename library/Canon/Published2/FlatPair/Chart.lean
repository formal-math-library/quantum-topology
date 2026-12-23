/-
Charts of a space that flatten a subset.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-!
# Flat charts of a subset

A flat chart of a subset `D` of a space `X` is a chart of `X` in which the pair `(X, D)` is the pair
`(V × H, {0} × H)`.  Here `V` is a real normed space, the space of the directions normal to `D`,
whose dimension is the codimension of `D`, and `H` is the model of `D`: the space `ℝᵏ`, or a
half-space at a point where `D` meets the boundary of `X`.

A submanifold `D` of a manifold `X` (`TopManifold.IsSubmanifold`) may also have boundary points in
the interior of `X`, like a disc in `ℝ⁴`.  It has no flat chart at these points.

## Main definition

* `Published2.FlatPair.IsFlatChart D e`: the chart `e` of `X` with values in `V × H` straightens
  `D`.
-/

open Set

namespace Published2.FlatPair

/-- The chart `e` of the space `X`, a homeomorphism from an open subset `U` of `X` onto an open
subset of `V × H`, is a **flat chart** of the pair `(X, D)`: a point of `U` lies in `D` exactly when
its image lies in the slice `{0} × H`.

See more: fnop-foundations-four-manifolds p.10
Convention: the submanifold charts of types (α) and (β), not those of type (γ), at boundary points of `D` inside `X`; the slice is a factor of a product, in the source `V = ℝⁿ⁻ᵏ` and `H = ℝᵏ` or a half-space of `ℝᵏ`; the chart carries `D` onto the whole slice of its image, as the source's inclusion is meant. -/
def IsFlatChart {X : Type*} [TopologicalSpace X] {V H : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [TopologicalSpace H] (D : Set X) (e : OpenPartialHomeomorph X (V × H)) :
    Prop :=
  e.IsImage D ({0} ×ˢ univ)

end Published2.FlatPair

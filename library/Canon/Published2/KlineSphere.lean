/-
Spaces that are separated by each of their simple closed curves.
-/
import Canon.Surface.Curve

/-!
# The separation property of the sphere

The Kline sphere characterization, proved by Bing, says that a locally connected compact metric
continuum with more than one point is a 2-sphere if it is separated by each of its simple closed
curves, but by no pair of its points.  This file gives the first of these properties.

## Main definitions

* `Published2.KlineSphere.SeparatedByCurves X`: every simple closed curve separates `X`.
-/

namespace Published2.KlineSphere

/-- The space `X` is *separated by each of its simple closed curves*: the complement of every simple
closed curve in `X` is disconnected, that is, the union of two disjoint non-empty sets which are
open in it.

See more: Bing, The Kline sphere characterization problem
Convention: a subset of a larger space is taken as a space of its own, with the subspace topology. -/
def SeparatedByCurves (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ C : Set X, Surface.IsSimpleClosedCurve C → ¬ IsPreconnected Cᶜ

end Published2.KlineSphere

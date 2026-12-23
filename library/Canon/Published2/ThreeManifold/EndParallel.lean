/-
Surfaces in 3-manifolds that are parallel to an end.
-/
import Mathlib.Data.NNReal.Defs
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Surfaces parallel to an end

A non-compact 3-manifold, such as the complement of a knot, has no boundary at its ends.  A surface
that cuts off a product neighbourhood of an end plays the role there of a boundary-parallel
surface; when the end is a cusp, the surface is said to be parallel to the cusp.

## Main definition

* `Published2.ThreeManifold.IsEndParallel S`: the surface `S` is parallel to an end.
-/

namespace Published2.ThreeManifold

variable {M : Type*} [TopologicalSpace M]

/-- The closed surface `S` in the 3-manifold `M` is *parallel to an end* of `M`, or to a *cusp* if
the end is one: some closed subset of `M` is a product `S × [0, ∞)` whose bottom `S × {0}` is `S`
itself.  The product region leaves every compact subset of `M`.

See more: purcell-hyperbolic-knot-theory p.165
Convention: the region is the image of a closed embedding of S × [0, ∞) that restricts to the inclusion of S; the half-line is NNReal. The predicate is stated for any subset S of a space M, and the empty set satisfies it. -/
def IsEndParallel (S : Set M) : Prop :=
  ∃ e : S × NNReal → M, Topology.IsClosedEmbedding e ∧ ∀ s, e (s, 0) = s

end Published2.ThreeManifold

import Canon.Published2.ManifoldSpace.Family
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Continuous families of submanifolds that are proper over a vector space

The manifolds with a proper map to `ℝ^k` form a subspace of the space of all closed submanifolds,
compact or not, of a euclidean space.  For `k = 1` it is a model for the classifying space of the
cobordism category.  The map is the projection to some of the coordinates.

## Main definition

* `Published2.ManifoldSpace.IsProperFamily n d q M`: the sets `M p` are a continuous family of
  `d`-dimensional closed submanifolds whose projection along `q` is proper.
-/

open Set

namespace Published2.ManifoldSpace

variable {P V B : Type*} [TopologicalSpace P] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The sets `M p`, for `p` in the topological space `P`, form a **continuous family of
`d`-dimensional submanifolds of `V` that is proper over `B`**, for a continuous linear map
`q : V → B`.  They are a continuous family of closed submanifolds, compact or not, and the map
`(p, x) ↦ (p, q x)` from the total space of the family, the set of pairs with `x ∈ M p`, to `P × B`
is proper.  So each member is proper over `B`, and this uniformly in the parameter: no part of the
members over a bounded set of `B` moves off to infinity.

See more: gmtw-homotopy-type-cobordism p.14
See more: bokstedt-madsen-cobordism-category-waldhausen p.9
Convention: `q` is any linear map to a vector space `B`, for the sources the projection of `ℝ^N` to `ℝ` or `ℝ^k`; the families are continuous over any topological space `P`, not only smooth over manifolds; derivatives are controlled up to the order `n`. -/
structure IsProperFamily (n : ℕ∞) (d : ℕ) (q : V →L[ℝ] B) (M : P → Set V) : Prop extends
    IsContinuousFamily n d univ M where
  /-- The projection of the total space is proper. -/
  isProperMap : IsProperMap fun z : {z : P × V // z.2 ∈ M z.1} => (z.1.1, q z.1.2)

end Published2.ManifoldSpace

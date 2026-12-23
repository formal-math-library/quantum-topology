/-
Starlike, starlike-equivalent and recursively starlike-equivalent sets; null collections.
-/
import Canon.Lemmas.Topology.Collapse
import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Shapes of the elements of a shrinkable decomposition

The decompositions that are shrunk in the proof of the disc embedding theorem have null
collections of recursively starlike-equivalent sets as their elements.

## Main definitions

* `TopologicalFour.Decomposition.IsStarlike s`: a compact subset of a normed space that contains
  with each point the segment to one of its points.
* `TopologicalFour.Decomposition.IsStarlikeEquivalent V K`: a set that some chart with values in
  `V` carries to a starlike set.
* `TopologicalFour.Decomposition.IsRecursivelyStarlikeEquivalent V K`: a set with a finite
  filtration from a point, each stage starlike-equivalent after collapsing the one before.
* `TopologicalFour.Decomposition.IsNullCollection D`: a collection of bounded sets of which only
  finitely many have diameter above any positive bound.
-/

open Set

namespace TopologicalFour.Decomposition

universe u v

/-- The set `s` is **starlike**: it is compact and has a point `c`, an origin, such that the
segment from `c` to each point of `s` lies in `s`.  Then every ray from `c` meets `s` in a closed
segment that begins at `c`.

See more: Behrens, Kalmár, Kim, Powell, Ray (editors), The disc embedding theorem, starlike sets
Convention: any real normed space in place of ℝⁿ; the radial function of the origin, upper semicontinuous, is recorded as compactness. -/
def IsStarlike {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (s : Set V) : Prop :=
  IsCompact s ∧ ∃ c ∈ s, StarConvex ℝ c s

/-- The subset `K` of `X` is **starlike-equivalent** in the model `V`: a homeomorphism of an open
neighbourhood of `K` onto an open subset of `V` carries `K` to a starlike set.

See more: Behrens, Kalmár, Kim, Powell, Ray (editors), The disc embedding theorem, starlike-equivalent sets
Convention: the chart is any open neighbourhood of K onto an open subset of the model, in place of a neighbourhood onto a ball; so K misses the boundary of a manifold of the dimension of V. -/
def IsStarlikeEquivalent {X : Type*} [TopologicalSpace X] (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] (K : Set X) : Prop :=
  ∃ e : OpenPartialHomeomorph X V, K ⊆ e.source ∧ IsStarlike (e '' K)

/-- The subset `K` of `X` is **recursively starlike-equivalent** in the model `V`: there are
closed sets `{x} = F 0 ⊆ F 1 ⊆ ⋯ ⊆ F k = K` such that, for each `i < k`, the image of `F (i + 1)`
in the space `X / F i` with `F i` collapsed to a point is starlike-equivalent in `V`.

See more: Behrens, Kalmár, Kim, Powell, Ray (editors), The disc embedding theorem, recursively starlike-equivalent sets
Convention: the space X / F i is any quotient map identifying exactly the points of F i; it is not asked to be homeomorphic to X, which is a theorem; length zero, a single point, is allowed. -/
def IsRecursivelyStarlikeEquivalent {X : Type u} [TopologicalSpace X] (V : Type v)
    [NormedAddCommGroup V] [NormedSpace ℝ V] (K : Set X) : Prop :=
  ∃ (k : ℕ) (F : ℕ → Set X), (∃ x, F 0 = {x}) ∧ F k = K ∧ (∀ i ≤ k, IsClosed (F i)) ∧
    ∀ i < k, F i ⊆ F (i + 1) ∧ ∃ (Y : Type u) (_ : TopologicalSpace Y) (q : X → Y),
      Topology.IsCollapse (F i) q ∧ IsStarlikeEquivalent V (q '' F (i + 1))

/-- The collection `D` of subsets of the metric space `X` is **null**: its members are bounded and
for each `ε > 0` only finitely many of them have diameter greater than `ε`.

See more: Behrens, Kalmár, Kim, Powell, Ray (editors), The disc embedding theorem, null collections
Convention: boundedness is required, as an unbounded set has no diameter; nothing is asked about disjointness. -/
def IsNullCollection {X : Type*} [PseudoMetricSpace X] (D : Set (Set X)) : Prop :=
  (∀ B ∈ D, Bornology.IsBounded B) ∧ ∀ ε > (0 : ℝ), {B ∈ D | ε < Metric.diam B}.Finite

end TopologicalFour.Decomposition

/-
Countably rectifiable subsets of a smooth manifold.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Smoothly rectifiable sets

A subset of a smooth manifold that is covered by countably many smooth images of open subsets of a
Euclidean space of dimension `k` is small from the point of view of higher dimensions: a generic map
of low dimension avoids it.

## Main definition

* `Published3.IsSmoothlyRectifiable I k s`: the set `s` is countably `k`-rectifiable by smooth maps.
-/

open scoped Manifold ContDiff

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The subset `s` of a smooth manifold is **countably `k`-rectifiable by smooth maps**, or of
**dimension at most `k`**: it is contained in the image of a smooth map from a manifold of dimension
`k` with a countable basis. Such a manifold is covered by countably many open subsets of `ℝᵏ`, so
the set is contained in the union of the images of countably many smooth maps, each defined on an
open subset of `ℝᵏ`.

Original citation: McDuff, Salamon, J-holomorphic Curves and Symplectic Topology.
See more: standard notion (subsets of dimension at most `k`; Zinger, Pseudocycles and integral homology,
arXiv:math/0605535, Section 1.1)
Convention: the manifold is given by countably many open subsets of `ℝᵏ`. -/
def IsSmoothlyRectifiable (k : ℕ) (s : Set M) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (U : ι → Set (EuclideanSpace ℝ (Fin k)))
    (f : ι → EuclideanSpace ℝ (Fin k) → M),
    (∀ i, IsOpen (U i) ∧ ContMDiffOn (𝓡 k) I ∞ (f i) (U i)) ∧ s ⊆ ⋃ i, f i '' U i

end Published3

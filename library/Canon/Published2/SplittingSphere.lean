/-
Parts of a link that are separated from each other by a 2-sphere in the complement of the link.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.PathConnected

/-!
# Splitting spheres

A 2-sphere in the complement of a link of `ℝ³` or of the 3-sphere has two sides.  Two components of
the link that lie on different sides are split from each other.

## Main definitions

* `Published2.SplittingSphere.AreSeparated L A B`: the parts `A` and `B` of the link `L` are
  separated from each other by a 2-sphere that misses `L`.
-/

open Set Topology

namespace Published2.SplittingSphere

/-- The parts `A` and `B` of the link `L`, for instance two of its components, are **separated from
each other by a 2-sphere** in the complement of `L`: a 2-sphere `S` is embedded in the ambient space
such that `S` does not meet `L`, and every path from a point of `A` to a point of `B` meets `S`, so
that `A` and `B` lie on different sides of `S`.

See more: hass-lagarias-pippenger-complexity p.26
See more: kindred-geometric-flyping p.4
Convention: the 2-sphere has a bicollar, as a smooth or polyhedral one has: it is the image of `S² × {0}` under an open embedding of `S² × ℝ`; any ambient space is allowed; `A` and `B` are meant to be subsets of `L`, as for others a point on the sphere counts as separated from all points. -/
def AreSeparated {X : Type*} [TopologicalSpace X] (L A B : Set X) : Prop :=
  ∃ c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → X, IsOpenEmbedding c ∧
    Disjoint (range fun x => c (x, 0)) L ∧
      ∀ a ∈ A, ∀ b ∈ B, ¬ JoinedIn (range fun x => c (x, 0))ᶜ a b

end Published2.SplittingSphere

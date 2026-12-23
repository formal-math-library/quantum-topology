/-
Split links as subsets of a three-manifold.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.PathConnected

/-!
# Split links

A link is split when a 2-sphere that it does not meet has components of the link on both sides.
Here a link is a subset of the ambient space, such as a union of closed polygons in `ℝ³`.

## Main definitions

* `Published3.IsSplitLink L`: the link `L` is split.
-/

namespace Published3

/-- The link `L` in the space `M` is split: some embedded 2-sphere that does not meet `L` has
components of `L` on both of its sides.  The sphere is the middle level `c (S² × {0})` of a bicollar
`c`.  Points of the link are on different sides of it when they cannot be joined by a path in its
complement.

See more: cdm-vassiliev-book p.64
See more: kindred-geometric-flyping p.4
Convention: links are subsets of any space, in the second source they are tame links in the 3-sphere; spheres are taken with a bicollar, as tame spheres have one. -/
def IsSplitLink {M : Type*} [TopologicalSpace M] (L : Set M) : Prop :=
  ∃ c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M, Topology.IsOpenEmbedding c ∧
    Disjoint L (Set.range fun x => c (x, 0)) ∧
      ∃ x ∈ L, ∃ y ∈ L, ¬ JoinedIn (Set.range fun x => c (x, 0))ᶜ x y

end Published3

/-
Connected sums of two spaces at several points.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# Connected sums at several points

The connected sum of two manifolds is glued from the two manifolds without a point, along the
punctured balls around these points.  If this is done with several pairs of points at once, the
result is the connected sum at several points.

## Main definition

* `Published3.IsSumAtPoints i₁ i₂ j₁ j₂`: the maps `j₁` and `j₂` present a space as a connected sum
  of two others at the centres of the balls `i₁` and `i₂`.
-/

open Set Topology

namespace Published3

/-- The maps `j₁` and `j₂` present the space `P` as a **connected sum of the spaces `M` and `N` at
several points**, the centres `i₁ k 0` of disjoint balls of `M` and the centres `i₂ k 0` of disjoint
balls of `N`.  Each ball is the image of `ℝⁿ`.  The two maps are open embeddings of `M` and of `N`
without the centres, and their images cover `P`.  These images meet in the punctured balls, which
are identified by the inversion `v ↦ v / ‖v‖²`.  So `P` is `M` and `N`, each without the open unit
balls, glued along the boundary spheres by `i₁ k v ↦ i₂ k v`.

See more: standard textbooks
Convention: the sum of Kervaire and Milnor at one point is the case of one ball; nothing is said of smooth structures and orientations, and there may be any number of points. -/
structure IsSumAtPoints {n : ℕ} {ι M N P : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace P] (i₁ : ι → EuclideanSpace ℝ (Fin n) → M)
    (i₂ : ι → EuclideanSpace ℝ (Fin n) → N) (j₁ : {x // ∀ k, x ≠ i₁ k 0} → P)
    (j₂ : {y // ∀ k, y ≠ i₂ k 0} → P) : Prop where
  /-- The balls of `M` are open. -/
  isOpenEmbedding_left (k : ι) : IsOpenEmbedding (i₁ k)
  /-- The balls of `N` are open. -/
  isOpenEmbedding_right (k : ι) : IsOpenEmbedding (i₂ k)
  /-- The balls of `M` are disjoint. -/
  disjoint_left (k l : ι) (h : k ≠ l) : Disjoint (range (i₁ k)) (range (i₁ l))
  /-- The balls of `N` are disjoint. -/
  disjoint_right (k l : ι) (h : k ≠ l) : Disjoint (range (i₂ k)) (range (i₂ l))
  /-- The first space, without the centres, is an open part of the sum. -/
  isOpenEmbedding_inl : IsOpenEmbedding j₁
  /-- The second space, without the centres, is an open part of the sum. -/
  isOpenEmbedding_inr : IsOpenEmbedding j₂
  /-- The two parts cover the sum. -/
  union_range : range j₁ ∪ range j₂ = univ
  /-- The two parts meet in the punctured balls, identified by inversion. -/
  eq_iff (x : {x // ∀ k, x ≠ i₁ k 0}) (y : {y // ∀ k, y ≠ i₂ k 0}) : j₁ x = j₂ y ↔
    ∃ (k : ι) (v : EuclideanSpace ℝ (Fin n)),
      x = i₁ k v ∧ y = i₂ k (EuclideanGeometry.inversion 0 1 v)

end Published3

import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Boundary slice charts

A submanifold with boundary of a smooth manifold is, near each of its boundary points and in a
suitable chart, a half-slice: the set where one coordinate is not negative and some others vanish.

## Main definitions

* `Published2.Submanifold.IsBoundarySliceChart e S j A`: in the chart `e` the subset `S` is the
  half-slice on which the coordinate `j` is not negative and the coordinates in `A` vanish.
* `Published2.Submanifold.IsBoundarySliceChartOfPair e S B j A`: moreover the subset `B` is the
  boundary of this half-slice.
-/

open scoped ContDiff Manifold

namespace Published2.Submanifold

/-- The smooth chart `e` of the manifold `M` of dimension `n` is a *boundary slice chart* for the
subset `S` of `M`: the part of `S` in its domain is the half-slice on which the coordinate with the
index `j` is not negative and the coordinates with an index in `A` vanish.  If `A` has `n - k`
elements then `S` has the dimension `k` there; for a domain in `M` the set `A` is empty.

Original citation: Lee, Introduction to Smooth Manifolds.
See more: standard notion (Friedl, Algebraic topology I–VI, §6.4, definition of submanifold, chart of type (γ),
and §6.6)
Convention: the constant values of the coordinates in `A` are zero, and any coordinates may take the roles of the last ones of the half-slice. -/
structure IsBoundarySliceChart {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (S : Set M) (j : Fin n)
    (A : Set (Fin n)) : Prop where
  /-- The chart belongs to the smooth structure of the manifold. -/
  mem_maximalAtlas : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M
  /-- The coordinate that bounds the half-slice is not one of those that vanish on it. -/
  notMem : j ∉ A
  /-- In the domain of the chart the subset is the half-slice. -/
  mem_iff : ∀ x ∈ e.source, x ∈ S ↔ 0 ≤ e x j ∧ ∀ i ∈ A, e x i = 0

/-- The smooth chart `e` of the manifold `M` is a *boundary slice chart for the submanifold `S` with
the boundary `B`*: it is a boundary slice chart for `S`, and the part of `B` in its domain is the
boundary of the half-slice, where the coordinate with the index `j` vanishes too.  For a surface in
a 3-manifold it sends the surface to a closed half-plane and the boundary curve to the line that
bounds it.

See more: standard notion (Friedl, Algebraic topology I-VI, §6.4; Cohen, Bundles, Manifolds, and Homotopy,
boundary slice charts)
Convention: as for `IsBoundarySliceChart`. -/
structure IsBoundarySliceChartOfPair {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (S B : Set M) (j : Fin n)
    (A : Set (Fin n)) : Prop extends IsBoundarySliceChart e S j A where
  /-- In the domain of the chart the boundary is the edge of the half-slice. -/
  mem_boundary_iff : ∀ x ∈ e.source, x ∈ B ↔ x ∈ S ∧ e x j = 0

end Published2.Submanifold

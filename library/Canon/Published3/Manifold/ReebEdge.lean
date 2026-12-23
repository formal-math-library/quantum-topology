/-
Edges of the Reeb graph of a function.
-/
import Canon.Manifold.Morse

/-!
# Edges of the Reeb graph

The Reeb graph of a function on a manifold has a point for each connected component of a level set;
between the critical levels these components form the edges of the graph.  Here an edge is given by
the open subset of the manifold over it.

## Main definitions

* `Published3.IsReebEdge I f p q A`: the set `A` is an edge from the critical point `p` up to the
  critical point `q`.
-/

open scoped Manifold

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The subset `A` of the manifold `M` is an **edge of the Reeb graph** of the function `f`, from
the critical point `p` up to the critical point `q`: a connected component of the part of `M`
between the levels of `p` and `q` that contains no critical point and that comes arbitrarily close
to both `p` and `q`.  Two critical points joined by an edge are adjacent.

See more: schultens-additivity-bridge p.4 ; G. Reeb, Sur les points singuliers d'une forme de Pfaff complètement intégrable ou d'une fonction numérique (1946)
Convention: `M` is closed, or `f` at least proper; the edge is the union of the level components that are its points, without its two ends, and it counts for every critical point that it reaches. -/
structure IsReebEdge (f : M → ℝ) (p q : M) (A : Set M) : Prop where
  /-- The lower end is a critical point. -/
  isCriticalPoint_lower : Manifold.IsCriticalPoint I f p
  /-- The upper end is a critical point. -/
  isCriticalPoint_upper : Manifold.IsCriticalPoint I f q
  /-- The edge is a component of the part of the manifold between the two levels. -/
  isComponent : ∃ x ∈ {y | f p < f y ∧ f y < f q},
    A = connectedComponentIn {y | f p < f y ∧ f y < f q} x
  /-- There is no critical point on the edge. -/
  not_isCriticalPoint : ∀ x ∈ A, ¬ Manifold.IsCriticalPoint I f x
  /-- The edge reaches the lower end. -/
  lower_mem_closure : p ∈ closure A
  /-- The edge reaches the upper end. -/
  upper_mem_closure : q ∈ closure A

end Published3

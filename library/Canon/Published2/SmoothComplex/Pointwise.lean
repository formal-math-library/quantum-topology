/-
Nondegeneracy at a point of maps from simplicial complexes to manifolds.
-/
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Nondegenerate points

A map from a simplicial complex to a manifold that is smooth on the simplices near a point has there
one differential for each simplex through the point.  The map is nondegenerate at the point when all
these differentials are injective.

## Main definition

* `Published2.SmoothComplex.IsNondegenerateAt I r K f x`: the map `f` from the complex `K` is
  nondegenerate of class `C^r` at the point `x`.
-/

namespace Published2.SmoothComplex

open Geometry Topology
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type*} [NormedAddCommGroup G]
  [NormedSpace ℝ G] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ G H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The map `f` from the simplicial complex `K` to the manifold `M` is **nondegenerate of class
`C^r` at the point `x`** of `K`, where `r ≥ 1`: on each closed simplex through `x` it is of class
`C^r` near `x`, and the differential at `x` of its restriction to the simplex is injective, so that
its rank is the dimension of the simplex.

Original citation: Munkres, Elementary Differential Topology.
See more: Saucan, A note on a theorem of Munkres, arXiv:math/0403055, Definition 2.8, footnote 4
Convention: the map is a function on the ambient vector space, of which only the values on the simplices matter; differentiability on a closed simplex is differentiability within this convex set. -/
def IsNondegenerateAt (r : WithTop ℕ∞) [IsManifold I r M] (K : SimplicialComplex ℝ E) (f : E → M)
    (x : K.space) : Prop :=
  1 ≤ r ∧ ∀ s ∈ K.faces, x.1 ∈ convexHull ℝ (s : Set E) →
    (∃ U ∈ 𝓝 x.1, ContMDiffOn 𝓘(ℝ, E) I r f (convexHull ℝ (s : Set E) ∩ U)) ∧
      ∀ L, HasMFDerivWithinAt 𝓘(ℝ, E) I f (convexHull ℝ (s : Set E)) x.1 L →
        ∀ v ∈ vectorSpan ℝ (s : Set E), L v = 0 → v = 0

end Published2.SmoothComplex

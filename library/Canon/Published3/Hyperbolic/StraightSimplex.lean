/-
Straight simplices of hyperbolic space.
-/
import Canon.AlgebraicTopology.SingularHomology.GromovNorm
import Canon.Lemmas.FurtherNotions.WeightFiltration.Descent.Cone
import Canon.Published3.Hyperbolic.RayPoint

/-!
# Straight simplices of hyperbolic space

Hyperbolic space `Hⁿ` is the upper sheet `Hyperboloid.sheet n` of the hyperboloid
`-x₀² + x₁² + ⋯ + xₙ² = -1` in `ℝⁿ⁺¹`. An affine simplex of `ℝⁿ⁺¹` with its vertices in `Hⁿ` lies
in the future cone, and the central projection carries it to a simplex of `Hⁿ`, the straight
simplex with the same vertices.

## Main definitions

* `Published3.Hyperbolic.straightSimplex`: the straight simplex with given vertices.
* `Published3.Hyperbolic.straighten`: the straightening of a singular simplex.
* `Published3.Hyperbolic.geodesicCone`: the geodesic cone on a singular simplex.
* `Published3.Hyperbolic.IsConvex`: convex subsets of hyperbolic space.
-/

noncomputable section

open Hyperboloid FurtherNotions.WeightFiltration

namespace Published3.Hyperbolic

variable {n k : ℕ}

/-- The **straight simplex** with the vertices `v₀, …, v_k` in hyperbolic space: the map from the
standard simplex that sends the point with the barycentric coordinates `t₀, …, t_k` to the central
projection of `t₀ v₀ + ⋯ + t_k v_k` to the hyperboloid.

See more: standard textbooks
See more: thurston-gt3m-notes p.137 -/
def straightSimplex (v : Fin (k + 1) → sheet n) : C(stdSimplex ℝ (Fin (k + 1)), sheet n) :=
  Hyperboloid.straightSimplex v

/-- The **straightening** of a singular simplex `σ` of hyperbolic space: the straight simplex with
the same vertices as `σ`.

See more: thurston-gt3m-notes p.137 -/
def straighten (σ : C(stdSimplex ℝ (Fin (k + 1)), sheet n)) :
    C(stdSimplex ℝ (Fin (k + 1)), sheet n) :=
  straightSimplex fun i => σ (stdSimplex.vertex i)

/-- The **geodesic cone** with the vertex `b` on a singular simplex `σ` of hyperbolic space. It
sends the vertex `0` of the standard simplex to `b`, is `σ` on the opposite face, and carries the
segment from the vertex to a point of this face to the geodesic segment from `b` to the value of
`σ`: its value is the central projection to the hyperboloid of the affine cone on `σ` in `ℝⁿ⁺¹`.

Original citation: Benedetti, Petronio, Lectures on Hyperbolic Geometry.
See more: Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, 13.2.5 -/
def geodesicCone (b : sheet n) (σ : C(stdSimplex ℝ (Fin (k + 1)), sheet n)) :
    C(stdSimplex ℝ (Fin (k + 2)), sheet n) :=
  centralProjection.comp
    ⟨fun t => ⟨coneMap (b : Fin (n + 1) → ℝ) (ContinuousMap.comp ⟨(↑), continuous_subtype_val⟩ σ) t,
      coneMap_mem convex_futureCone (sheet_subset_futureCone b.2)
        (fun s => sheet_subset_futureCone (σ s).2) t⟩,
      (ContinuousMap.continuous _).subtype_mk _⟩

/-- A subset `C` of hyperbolic space is **convex** if it contains the geodesic segment between any
two of its points. The segment between `x` and `y` is the image of the straight simplex with the
vertices `x` and `y`.

Original citation: Ratcliffe, Foundations of Hyperbolic Manifolds.
See more: Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, Section 3.2.1 (after
Definition 3.2.1); Lyubich, Conformal Geometry and Dynamics of Quadratic Polynomials, vol I-II,
2.4.6; Alexander, Kapovitch, Petrunin, Alexandrov geometry, arXiv:1903.08539 -/
def IsConvex (C : Set (sheet n)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, Set.range (straightSimplex ![x, y]) ⊆ C

end Published3.Hyperbolic

end

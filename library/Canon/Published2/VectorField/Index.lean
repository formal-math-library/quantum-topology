/-
The index of a vector field at an isolated zero.
-/
import Canon.Published2.SingularHomology.ChartDegree
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# The index of a vector field at an isolated zero

The index of a vector field on `ℝⁿ` at an isolated zero `p` is the degree of its direction on the
boundary of a small simplex, or on a small sphere, around `p`.  For a vector field on a manifold the
index is read in a chart.

## Main definitions

* `Published2.VectorField.HasIndexAt v p k`: the vector field `v` on `ℝⁿ` has index `k` at `p`.
* `Published2.VectorField.index I V p`: the index at `p` of the vector field `V` on a manifold.
-/

open CategoryTheory Simplicial Opposite
open Published2.SingularHomology
open scoped Manifold

namespace Published2.VectorField

variable {n : ℕ}

/-- The vector field `v` on `ℝⁿ` has **index** `k` at the point `p`, its only zero nearby: for some
positively oriented affine simplex `τ : Δⁿ → ℝⁿ` around `p` on which `v` is continuous and has no
zeros other than `p`, the singular simplex `v ∘ τ` has local degree `k` at the origin. This local
degree is the degree of the map `v / ‖v‖` from the boundary of `τ` to the unit sphere.

See more: standard textbooks
Convention: `p` itself need not be a zero; if it is none the index is zero. Nothing is asked of `v` off the simplex. -/
def HasIndexAt (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n)) (k : ℤ) : Prop :=
  ∃ τ w : C(stdSimplex ℝ (Fin (n + 1)), EuclideanSpace ℝ (Fin n)),
    IsPositiveSimplex (OpenPartialHomeomorph.refl _) p τ ∧
    (∀ t, w t = v (τ t)) ∧ (∀ t, w t = 0 → τ t = p) ∧
      HasChartDegree (OpenPartialHomeomorph.refl _) 0
        (Finsupp.single ((TopCat.toSSetObjEquiv (TopCat.of _) (op ⦋n⦌)).symm w) 1) k

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

open Classical in
/-- The **index** at the point `p` of a vector field `V` on the `n`-dimensional manifold `M`, where
`p` is an isolated zero of `V` in the interior of `M`: the index of the vector field on `ℝⁿ` which
represents `V` in the chart around `p`. It does not depend on the chart, nor on an orientation.

See more: standard textbooks
Convention: the preferred chart at `p` is used. The value is zero when `V` has no index at `p`, as for a zero which is not isolated, and it has no meaning at the points of the boundary of `M`. -/
noncomputable def index (V : ∀ x : M, TangentSpace I x) (p : M) : ℤ :=
  if h : ∃ k, HasIndexAt (VectorField.mpullbackWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I
      (extChartAt I p).symm V (Set.range I)) (extChartAt I p p) k then h.choose else 0

end Published2.VectorField

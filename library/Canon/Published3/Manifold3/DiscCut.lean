/-
Cutting a 3-manifold along a properly embedded disc.
-/
import Canon.Published3.Manifold.GluedIn
import Canon.Published3.Topology.ProductNeighbourhood
import Mathlib.Analysis.Complex.Norm
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Cutting a 3-manifold along a disc

A 3-manifold with boundary is cut along a properly embedded disc, for instance a handlebody along a
meridian disc.  The boundary of the result contains two copies of the disc, with corners along their
edges.  To have a smooth manifold again, each copy is shrunk to a point of the boundary: the disc
has the half `D² × (0, ∞)` of a product neighbourhood on each side, which is a half-space without
the origin.

## Main definitions

* `Published3.Manifold3.direction`: the direction of a point of the half-space as a point of the
  closed disc.
* `Published3.Manifold3.IsCutAlongDisc d f j`: the manifold `Q` is `P` cut along the middle disc of
  `d`.
-/

open Metric Set
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Manifold3

/-- The **direction** of a point of the half-space as a point of the closed unit disc: the point
`x / ‖x‖` of the upper half of the unit sphere is projected to the equatorial disc from the opposite
pole `(-1, 0, 0)`. -/
def direction (x : EuclideanHalfSpace 3) : closedBall (0 : ℂ) 1 :=
  ⟨⟨x.1 1, x.1 2⟩ / (‖x.1‖ + x.1 0 : ℝ), by
    have h0 : 0 ≤ ‖x.1‖ + x.1 0 := add_nonneg (norm_nonneg _) x.2
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_of_nonneg h0]
    refine div_le_one_of_le₀ (le_add_of_le_of_nonneg ?_ x.2) h0
    rw [Complex.norm_eq_sqrt_sq_add_sq, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    refine Real.sqrt_le_sqrt ?_
    simp only [Real.norm_eq_abs, sq_abs, add_assoc]
    exact le_add_of_nonneg_left (sq_nonneg _)⟩

/-- The smooth 3-manifold `Q` is obtained from the smooth 3-manifold `P` with boundary by
**cutting along a disc** that is properly embedded in `P`.  The disc is the middle of the product
neighbourhood `d`, the complement of the disc is embedded in `Q` by the map `f`, and the two maps
`j` of half-spaces to `Q` cover the two ends of this complement: the point of the first half-space
at the distance `r > 0` from the origin in the direction `z` is the image of `d (z, r)`, that of the
second one is the image of `d (z, -r)`.

See more: dfkls-jones-polynomial-graphs p.5
Convention: the two copies of the disc in the boundary of the result are shrunk to points, the origins of the half-spaces, which rounds the corners and leaves the manifold the same up to a homeomorphism; the disc need not be smooth, only its product neighbourhood on either side; `P` is any 3-manifold. -/
structure IsCutAlongDisc {P Q : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 3) P]
    [TopologicalSpace Q] [ChartedSpace (EuclideanHalfSpace 3) Q] (d : closedBall (0 : ℂ) 1 × ℝ → P)
    (f : P → Q) (j : EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3 → Q) : Prop where
  /-- The disc is properly embedded, with a product neighbourhood. -/
  isProductNeighbourhood : IsProductNeighbourhood {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}
    ((𝓡∂ 3).boundary P) (fun z => d (z, 0)) d
  /-- The disc is removed, and the two half-spaces are glued in. -/
  isGluedIn : IsGluedIn (𝓡∂ 3) (𝓡∂ 3) (𝓡∂ 3) (range fun z => d (z, 0)) {.inl 0, .inr 0}
    (Sum.elim (fun x => d (direction x, ‖x.1‖)) fun x => d (direction x, -‖x.1‖)) f j

end Published3.Manifold3

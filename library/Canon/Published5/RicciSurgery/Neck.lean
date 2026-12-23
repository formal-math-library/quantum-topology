/-
Necks in Riemannian three-manifolds.
-/
import Canon.Published5.RicciSurgery.Close
import Canon.Published5.RicciSurgery.ScalarCurvature

/-!
# Necks in Riemannian three-manifolds

* `Published5.RicciSurgery.cylinder`: the round cylinder of scalar curvature one, as a metric on
  `ℝ³` without the origin.
* `Published5.RicciSurgery.IsNeck ε g x e`: the domain of the coordinates `e` is an `ε`-neck with
  centre `x`.

The product of the two-sphere and the line is `ℝ³` without the origin, by `y = exp (z / √2) ω` for a
unit vector `ω` and a real number `z`.
-/

open scoped Manifold ContDiff
open Metric

namespace Published5.RicciSurgery

open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

/-- The product of the line and the round two-sphere of scalar curvature one, in the coordinates
`y = exp (z / √2) ω` on `ℝ³` without the origin: `dz² + 2 dω² = 2 |dy|² / |y|²`. -/
noncomputable def cylinder (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (2 / ‖y‖ ^ 2) • innerSL ℝ

/-- The norm of the points at the height `1 / ε` on the cylinder. -/
noncomputable def neckRadius (ε : ℝ) : ℝ := Real.exp (ε⁻¹ / √2)

/-- The domain of the coordinates `e` is an `ε`-neck of the Riemannian three-manifold with metric
`g`, and `x` is a centre of it: it is the product of the two-sphere and the interval from `-1 / ε` to
`1 / ε`, with `x` on the middle sphere, and after scaling by the scalar curvature at `x` the metric is
within `ε` of that of the round cylinder.

See more: Morgan, Tian (2007), Ricci Flow and the Poincaré Conjecture, 2.2
Convention: the cylinder is given as ℝ³ without the origin, so the neck is the shell between two spheres of inverse radii. -/
structure IsNeck {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (ε : ℝ) (g : RiemannianMetric 3 M) (x : M)
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) : Prop where
  /-- The coordinates are smooth. -/
  mem_maximalAtlas : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M
  /-- The neck is the product of the two-sphere and an interval of length `2 / ε`. -/
  target_eq : e.target = ball 0 (neckRadius ε) \ closedBall 0 (neckRadius ε)⁻¹
  /-- The centre lies in the neck, … -/
  mem_source : x ∈ e.source
  /-- … on its middle sphere. -/
  norm_eq_one : ‖e x‖ = 1
  /-- The scalar curvature at the centre is positive. -/
  scalarCurvature_pos : 0 < scalarCurvature g x
  /-- Scaled by its scalar curvature at the centre the metric is within `ε` of the cylinder. -/
  isCloseOn : IsCloseOn ε cylinder (fun y => scalarCurvature g x • chartMetric g.inner e y) e.target

end Published5.RicciSurgery

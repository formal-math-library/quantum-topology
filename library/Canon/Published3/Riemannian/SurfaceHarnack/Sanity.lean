import Canon.Lemmas.Links3.Riemannian.ConformalPlane
import Canon.Lemmas.Links3.Riemannian.ConstantScalarCurvature
import Canon.Lemmas.Links3.Riemannian.RoundSphere
import Canon.Published3.Riemannian.LaplaceBeltrami.Sanity
import Canon.Published3.Riemannian.PerelmanPotential.Sanity
import Canon.Published3.Riemannian.SurfaceHarnack

/-!
# Tests for the Harnack quantity of a surface

* In constant curvature the quantity is the scalar curvature, so it is `2` on the unit sphere.
* It vanishes on the cigar soliton, whose curvature is not constant.
* The right-hand side `ΔR + R²` of the evolution equation of the scalar curvature under the Ricci
  flow is `R (Q + |∇ log R|²)`.
* The quantity at a point of a surface may be computed in the preferred chart.
-/

namespace Published3.Riemannian.SurfaceHarnackSanity

open Bundle Set
open scoped ContDiff Manifold Topology
open _root_.Riemannian (HasConstantCurvature IsMetricOn centralMetric)
open _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

/-! ### Metrics in coordinates -/

/-- The unit sphere has the Harnack quantity `2`. -/
theorem surfaceHarnack_sphere (y : EuclideanSpace ℝ (Fin 2)) :
    surfaceHarnack (centralMetric 1) y = 2 := by
  simp only [surfaceHarnack, RoundSphere.scalarCurvature_eq, FlatMetric.laplacian_const]
  norm_num

/-- The Harnack quantity of the cigar soliton `(dx² + dy²) / (1 + x² + y²)` vanishes. -/
theorem surfaceHarnack_cigar (y : EuclideanSpace ℝ (Fin 2)) :
    surfaceHarnack (conformalMetric (fun _ => innerSL ℝ)
      fun x => -(1 / 2) * Real.log (1 + ‖x‖ ^ 2)) y = 0 := by
  have h := ConformalPlane.laplacian_log_scalarCurvature_cigar y
  rw [surfaceHarnack, ConformalPlane.scalarCurvature_cigar]
  exact (congrArg (· + 4 / (1 + ‖y‖ ^ 2)) h).trans (by ring)

/-- Under the Ricci flow on a surface the scalar curvature `R > 0` changes at the rate `ΔR + R²`,
and so `log R` at the rate `Q + |∇ log R|²`. -/
theorem laplacian_add_sq {g : EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} {y : EuclideanSpace ℝ (Fin 2)} (hg : IsMetricOn g U)
    (hy : y ∈ U) (hR : ContDiffAt ℝ 2 (scalarCurvature g) y) (hpos : 0 < scalarCurvature g y) :
    laplacian g (scalarCurvature g) y + scalarCurvature g y ^ 2 =
      scalarCurvature g y * (surfaceHarnack g y +
        g y (gradient g (fun z => Real.log (scalarCurvature g z)) y)
          (gradient g (fun z => Real.log (scalarCurvature g z)) y)) := by
  set L : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => -Real.log (scalarCurvature g z)
  have hL : ContDiffAt ℝ 2 L y := (hR.log hpos.ne').neg
  have h1 : scalarCurvature g =ᶠ[𝓝 y] fun z => 1 * Real.exp (-L z) := by
    filter_upwards [hR.continuousAt.eventually (lt_mem_nhds hpos)] with z hz
    simp [L, Real.exp_log hz]
  have h2 : (fun z => Real.log (scalarCurvature g z)) = -L := by
    funext z
    simp [L]
  have h3 : gradient g (-L) y = -gradient g L y := by
    simp only [gradient_eq_inverse, fderiv_neg, map_neg]
  have h4 : laplacian g (-L) y = -laplacian g L y := by
    have e : fderiv ℝ (-L) = -fderiv ℝ L := funext fun z => fderiv_neg
    simp only [laplacian, hessian, e, fderiv_neg, neg_apply, mul_sub, mul_neg,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  have h5 : Real.exp (-L y) = scalarCurvature g y := by simp [L, Real.exp_log hpos]
  rw [surfaceHarnack, LaplaceBeltramiSanity.laplacian_congr h1,
    PerelmanPotentialSanity.laplacian_exp_neg hg hy hL, h2, h3, h4, h5]
  simp
  ring

/-! ### Surfaces -/

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : M => TangentSpace (𝓡 2) x))

/-- The quantity may be computed in the preferred chart at the point. -/
theorem surfaceHarnackAt_eq (x : M) :
    surfaceHarnackAt g x = surfaceHarnack
      (chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin 2)) x))
      (chartAt (EuclideanSpace ℝ (Fin 2)) x x) := by
  set e := chartAt (EuclideanSpace ℝ (Fin 2)) x
  have he := chart_mem_atlas (EuclideanSpace ℝ (Fin 2)) x
  refine congrArg (· + scalarCurvatureAt g x) (LaplaceBeltramiSanity.laplacian_congr ?_)
  filter_upwards [e.open_target.mem_nhds (e.map_source (mem_chart_source _ x))] with z hz
  rw [Function.comp_apply,
    ScalarCurvatureSanity.scalarCurvatureAt_chart_independent he (e.map_target hz), e.right_inv hz]

/-- In constant curvature `κ` the Harnack quantity is `2 κ`. -/
theorem surfaceHarnackAt_of_constant {κ : ℝ} (h : HasConstantCurvature g κ) (x : M) :
    surfaceHarnackAt g x = 2 * κ := by
  have hs : ∀ z, scalarCurvatureAt g z = 2 * κ := fun z => by
    rw [scalarCurvatureAt_of_hasConstantCurvature h]
    norm_num
  simp only [surfaceHarnackAt, hs, laplaceBeltrami]
  exact add_eq_right.2 (FlatMetric.laplacian_const _ _ _)

end Published3.Riemannian.SurfaceHarnackSanity

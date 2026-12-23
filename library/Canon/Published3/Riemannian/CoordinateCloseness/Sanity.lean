/-
Tests for the closeness of Riemannian metrics on a region of `ℝⁿ`.
-/
import Canon.Published3.RicciFlow.Neck
import Canon.Published3.Riemannian.CoordinateCloseness
import Canon.Published3.Riemannian.MetricCloseness.Sanity

/-!
# Tests for the closeness of metrics on a region

* `isWithinOn_inner_iff`: for metrics on all of `ℝⁿ` it is the closeness of metrics on a manifold.
* `isWithinOn_smul_iff`: the multiple `c` of a metric is within `ε` of it exactly when
  `√n |c - 1| < ε`.
* `isWithinOn_warpedMetric_zero`, `isWithinOn_warpedMetric_one_iff`: where `r = 0` the metric
  `dr² + e^{2r} (dμ² + dλ²)` of hyperbolic space is the Euclidean one, but its derivatives are not.
* `not_isWithinOn_roundCylinder`: the metric of the round cylinder is no metric at the origin.
-/

namespace Published3.Riemannian.CoordinateClosenessSanity

open scoped Manifold ContDiff Topology
open Bundle Set Filter
open _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open _root_.Riemannian (flatMetric hyperbolicMetric scaleMetric warpedMetric)

variable {n k : ℕ} {ε c : ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}

/-- For metrics on all of `ℝⁿ` the notion is the closeness of metrics on a manifold. -/
theorem isWithinOn_inner_iff
    {h g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) => TangentSpace (𝓡 n) x)} :
    IsWithinOn h.inner g.inner U k ε ↔ IsMetricWithin h g U k ε := by
  let H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    h.inner
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    g.inner
  have hH (x) : chartMetric h.inner (chartAt (EuclideanSpace ℝ (Fin n)) x) = H :=
    IdentityChart.chartMetric_chartAt H x
  have hG (x) : chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin n)) x) = G :=
    IdentityChart.chartMetric_chartAt G x
  have hg : ∀ y ∈ U, ContDiffAt ℝ ∞ G y := fun y _ => by
    have h1 := _root_.Riemannian.isMetricOn_chartMetric g
      (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) y)
    rw [hG] at h1
    exact h1.contDiffAt (mem_chart_target _ y)
  have h0 (y : EuclideanSpace ℝ (Fin n)) : metricDifferenceSqAt h g k y =
      ∑ j ∈ Finset.range (k + 1),
        tensorNormSq H (iteratedCovariantDerivative H (formDifference H G) j) y := by
    have h1 : metricDifference h g (chartAt (EuclideanSpace ℝ (Fin n)) y) = formDifference H G := by
      funext I z
      rw [metricDifference, hH, hG, formDifference]
    rw [metricDifferenceSqAt, h1, hH]
    rfl
  simp only [IsMetricWithin, h0]
  exact and_iff_right hg

/-- On a region that is not empty the multiple `c` of a metric is within `ε` of it exactly when
`√n |c - 1| < ε`. -/
theorem isWithinOn_smul_iff
    {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) => TangentSpace (𝓡 n) x)} (hc : 0 < c) (hU : U.Nonempty) :
    IsWithinOn g.inner (fun x => c • g.inner x) U k ε ↔ √n * |c - 1| < ε := by
  rw [← MetricClosenessSanity.isMetricWithin_scaleMetric_iff (g := g) (k := k) hc hU,
    ← isWithinOn_inner_iff, scaleMetric, dif_pos hc]

/-- Where `r = 0` the metric `dr² + e^{2r} (dμ² + dλ²)` of hyperbolic space is the Euclidean one. -/
theorem isWithinOn_warpedMetric_zero (hε : 0 < ε) :
    IsWithinOn (fun _ => innerSL ℝ) (warpedMetric Real.exp Real.exp) {x | x 0 = 0} 0 ε := by
  refine (isWithinOn_inner_iff (h := flatMetric (EuclideanSpace ℝ (Fin 3)))
    (g := hyperbolicMetric)).2 ⟨0, ⟨le_rfl, hε⟩, fun x hx => ?_⟩
  rw [MetricClosenessSanity.metricDifferenceSqAt_hyperbolic_zero hx, sq, mul_zero]

/-- Where `r = 0` the metric `dr² + e^{2r} (dμ² + dλ²)` of hyperbolic space is the Euclidean one, but
the squared size of its first derivatives is `8`. -/
theorem isWithinOn_warpedMetric_one_iff :
    IsWithinOn (fun _ => innerSL ℝ) (warpedMetric Real.exp Real.exp) {x | x 0 = 0} 1 ε ↔ √8 < ε := by
  refine (isWithinOn_inner_iff (h := flatMetric (EuclideanSpace ℝ (Fin 3)))
    (g := hyperbolicMetric)).trans ⟨fun ⟨δ, hδ, h⟩ => ?_, fun h => ⟨√8, ⟨Real.sqrt_nonneg 8, h⟩,
      fun x hx => ?_⟩⟩
  · have h1 := h 0 rfl
    rw [MetricClosenessSanity.metricDifferenceSqAt_hyperbolic_one rfl] at h1
    exact (Real.sqrt_le_iff.2 ⟨hδ.1, h1⟩).trans_lt hδ.2
  · rw [MetricClosenessSanity.metricDifferenceSqAt_hyperbolic_one hx, Real.sq_sqrt (by norm_num)]

/-- The metric of the round cylinder is no metric at the origin of its coordinates. -/
theorem not_isWithinOn_roundCylinder {U : Set (EuclideanSpace ℝ (Fin 3))} (h0 : 0 ∈ U) :
    ¬ IsWithinOn RicciFlow.roundCylinder RicciFlow.roundCylinder U k ε := fun h => by
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he (y : EuclideanSpace ℝ (Fin 3)) : RicciFlow.roundCylinder y e e = 2 / ‖y‖ ^ 2 := by
    change 2 / ‖y‖ ^ 2 * inner ℝ e e = _
    rw [real_inner_self_eq_norm_sq]
    simp [e]
  have h1 := ((h.1 0 h0).continuousAt.clm_apply (continuousAt_const (y := e))).clm_apply
    (continuousAt_const (y := e))
  have h2 := Filter.Tendsto.eventually_lt_const (u := 1) (by simp [he]) h1
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff.1 h2
  have ht : 0 < min (r / 2) 1 := lt_min (half_pos hr) one_pos
  have hn : ‖min (r / 2) 1 • e‖ = min (r / 2) 1 := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    simp [e]
  have h4 := @h3 (min (r / 2) 1 • e) (by
    rw [dist_zero_right, hn]
    exact (min_le_left _ _).trans_lt (half_lt_self hr))
  rw [he, hn, div_lt_one (by positivity)] at h4
  nlinarith [min_le_right (r / 2) 1]

end Published3.Riemannian.CoordinateClosenessSanity

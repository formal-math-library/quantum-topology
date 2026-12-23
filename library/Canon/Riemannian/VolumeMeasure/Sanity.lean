import Canon.Lemmas.Riemannian.ConstantCurvatureRicci
import Canon.Lemmas.Riemannian.TwoChartLine
import Canon.Lemmas.Riemannian.VolumeMeasure
import Canon.Lemmas.Riemannian.Ball
import Canon.Lemmas.Riemannian.GeodesicDistance
import Canon.Lemmas.Riemannian.Global.BallVolume
import Canon.Riemannian.VolumeMeasure
import Canon.Riemannian.Witnesses

/-!
# Tests for the volume measure of a Riemannian metric

The total mass is the volume of the manifold, in each chart the measure is `∫ √(det g_ij)`, and it
is finite on compact sets and positive on non-empty open sets.
For the flat metric of `ℝⁿ` it is Lebesgue measure, so balls grow like `rⁿ`; four times the flat
metric doubles lengths; a part in two charts is counted once; each point of a manifold of
dimension zero has measure one; the horospherical metric has the density `e^{2r}`.
-/

namespace Riemannian.VolumeMeasureSanity

open scoped Manifold ContDiff ENNReal
open Bundle MeasureTheory Set
open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]

/-- The total mass is the volume of the manifold. -/
theorem univ_eq_volume [SecondCountableTopology M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) :
    Riemannian.volumeMeasure g univ = Riemannian.volume g :=
  volumeMeasure_univ

/-- In every chart of the atlas the measure is the integral of `√(det g_ij)`. -/
theorem chart_formula
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {S : Set M} (hS : MeasurableSet S)
    (hSe : S ⊆ e.source) :
    Riemannian.volumeMeasure g S = ∫⁻ y in e '' S, chartVolumeDensity g e y :=
  volumeMeasure_apply_of_subset_source he hS hSe

/-- Compact sets have finite measure and non-empty open sets have positive measure. -/
theorem finite_on_compact_pos_on_open [T2Space M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) :
    (∀ K : Set M, IsCompact K → Riemannian.volumeMeasure g K < ⊤) ∧
      ∀ W : Set M, IsOpen W → W.Nonempty → 0 < Riemannian.volumeMeasure g W :=
  ⟨fun _ hK => volumeMeasure_compact_lt_top g hK,
    fun _ hW hne => volumeMeasure_pos_of_isOpen g hW hne⟩

/-- On Euclidean space with its one chart the measure is the integral of the density. -/
theorem of_refl {k : ℕ}
    (g : ContMDiffRiemannianMetric (𝓡 k) ∞ (EuclideanSpace ℝ (Fin k))
      (fun x : EuclideanSpace ℝ (Fin k) => TangentSpace (𝓡 k) x))
    {S : Set (EuclideanSpace ℝ (Fin k))} (hS : MeasurableSet S) :
    Riemannian.volumeMeasure g S =
      ∫⁻ y in S, chartVolumeDensity g (OpenPartialHomeomorph.refl _) y := by
  rw [chart_formula g (chartedSpaceSelf_atlas.2 rfl) hS (subset_univ _)]
  simp

/-- The measure of the flat metric of `ℝⁿ` is Lebesgue measure. -/
theorem flat (k : ℕ) :
    Riemannian.volumeMeasure (flatMetric (EuclideanSpace ℝ (Fin k))) = volume := by
  ext S hS
  have hd : ∀ y, chartVolumeDensity (flatMetric (EuclideanSpace ℝ (Fin k)))
      (OpenPartialHomeomorph.refl _) y = 1 := fun y => by
    have h : (Matrix.of fun i j : Fin k =>
        chartMetric (flatMetric (EuclideanSpace ℝ (Fin k))).inner (OpenPartialHomeomorph.refl _) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) = 1 := by
      ext i j
      change chartMetric (fun _ : EuclideanSpace ℝ (Fin k) =>
        (innerSL ℝ : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ))
          (OpenPartialHomeomorph.refl _) y _ _ = _
      rw [Pinched.chartMetric_refl, innerSL_apply_apply, Matrix.one_apply]
      simp [EuclideanSpace.inner_single_left]
    rw [chartVolumeDensity, h, Matrix.det_one, Real.sqrt_one, ENNReal.ofReal_one]
  simp [of_refl _ hS, hd]

/-- A flat ball of radius `r` has `rⁿ` times the volume of the unit ball, a positive finite
number. -/
theorem flat_ball {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) {r : ℝ} (hr : 0 < r) :
    Riemannian.volumeMeasure (flatMetric (EuclideanSpace ℝ (Fin k)))
        (Riemannian.ball (flatMetric (EuclideanSpace ℝ (Fin k))) x r) =
      ENNReal.ofReal (r ^ k) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) ∧
    0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) ∧
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) < ⊤ := by
  refine ⟨?_, Metric.measure_ball_pos _ _ one_pos, measure_ball_lt_top⟩
  have h : Riemannian.ball (flatMetric (EuclideanSpace ℝ (Fin k))) x r = Metric.ball x r := by
    ext y
    change Manifold.riemannianEDist (𝓡 k) x y < _ ↔ _
    rw [show Manifold.riemannianEDist (𝓡 k) x y = edist x y from riemannianEDist_flatMetric x y,
      edist_dist, Metric.mem_ball, dist_comm y, ENNReal.ofReal_lt_ofReal_iff hr]
  rw [flat, h, Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace_fin]

/-- For the horospherical metric `dr² + e^{2r} (dμ² + dλ²)` of hyperbolic three-space the measure
is `e^{2r} dr dμ dλ`, a measure that is no multiple of Lebesgue measure. -/
theorem horospherical {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : MeasurableSet S) :
    Riemannian.volumeMeasure hyperbolicMetric S =
      ∫⁻ y in S, ENNReal.ofReal (Real.exp (2 * y 0)) := by
  rw [of_refl _ hS]
  refine setLIntegral_congr_fun hS fun y _ => ?_
  have hm : chartMetric hyperbolicMetric.inner (OpenPartialHomeomorph.refl _) y =
      warpedMetric Real.exp Real.exp y :=
    Pinched.chartMetric_refl (warpedMetric Real.exp Real.exp) y
  have h : (Matrix.of fun i j : Fin 3 =>
      chartMetric hyperbolicMetric.inner (OpenPartialHomeomorph.refl _) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      Matrix.diagonal ![1, Real.exp (y 0) ^ 2, Real.exp (y 0) ^ 2] := by
    ext i j
    rw [Matrix.of_apply, hm, warpedMetric_apply]
    fin_cases i <;> fin_cases j <;> simp
  rw [chartVolumeDensity, h, Matrix.det_diagonal, Fin.prod_univ_three]
  refine congrArg ENNReal.ofReal ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul]
  rw [Real.sqrt_mul_self (sq_nonneg _), sq, ← Real.exp_add, two_mul]

/-- Four times the flat metric of the line doubles the length of an interval. -/
theorem four_flat_line :
    ∀ g : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
        (fun x : EuclideanSpace ℝ (Fin 1) => TangentSpace (𝓡 1) x),
      (∀ x v w, g.inner x v w = 4 * @inner ℝ (EuclideanSpace ℝ (Fin 1)) _ v w) →
      Riemannian.volumeMeasure g (Metric.ball 0 1) =
        2 * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  intro g hg
  rw [of_refl g Metric.isOpen_ball.measurableSet]
  have hd : ∀ y, chartVolumeDensity g (OpenPartialHomeomorph.refl _) y = 2 := fun y => by
    rw [chartVolumeDensity, Matrix.det_fin_one, Matrix.of_apply,
      Pinched.chartMetric_refl g.inner y]
    refine (congrArg (fun a : ℝ => ENNReal.ofReal √a) (hg y _ _)).trans ?_
    simp [show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]
  simp [hd]

/-- There is a metric as in `four_flat_line`. -/
theorem exists_four_flat_line :
    ∃ g : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
        (fun x : EuclideanSpace ℝ (Fin 1) => TangentSpace (𝓡 1) x),
      ∀ x v w, g.inner x v w = 4 * @inner ℝ (EuclideanSpace ℝ (Fin 1)) _ v w :=
  ⟨scaleMetric (flatMetric _) 4, fun _ _ _ => scaleMetric_inner four_pos _ _ _⟩

/-- What lies in two charts is counted once. -/
theorem two_charts [MeasurableSpace TwoChartLine] [BorelSpace TwoChartLine] :
    Riemannian.volumeMeasure TwoChartLine.metric (TwoChartLine.idChart ⁻¹' Metric.ball 0 1) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  have hopen : IsOpen (TwoChartLine.idChart ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    Metric.isOpen_ball.preimage (Homeomorph.refl (EuclideanSpace ℝ (Fin 1))).continuous
  rw [chart_formula _ (e := TwoChartLine.idChart) (Or.inl rfl) hopen.measurableSet
    (subset_univ _)]
  have h : TwoChartLine.idChart '' (TwoChartLine.idChart ⁻¹' Metric.ball 0 1) =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    image_preimage_eq _ fun y => ⟨y, rfl⟩
  simp [h, TwoChartLine.chartVolumeDensity_eq_one (e := TwoChartLine.idChart) (Or.inl rfl)]

attribute [local instance] ChartedSpace.ofDiscreteTopology in
/-- In dimension zero each point has measure one, and three points have measure three. -/
theorem three_points [MeasurableSpace (Fin 3)] [BorelSpace (Fin 3)] :
    haveI : IsManifold (𝓡 0) ∞ (Fin 3) := IsManifold.of_discreteTopology _
    (∀ i : Fin 3, Riemannian.volumeMeasure (Pinched.zeroMetric (Fin 3)) {i} = 1) ∧
      Riemannian.volumeMeasure (Pinched.zeroMetric (Fin 3)) univ = 3 := by
  have : IsManifold (𝓡 0) ∞ (Fin 3) := IsManifold.of_discreteTopology _
  have hd : ∀ (e : OpenPartialHomeomorph (Fin 3) (EuclideanSpace ℝ (Fin 0))) y,
      chartVolumeDensity (Pinched.zeroMetric (Fin 3)) e y = 1 := fun e y => by
    simp [chartVolumeDensity]
  have h1 : ∀ i : Fin 3, Riemannian.volumeMeasure (Pinched.zeroMetric (Fin 3)) {i} = 1 := fun i => by
    rw [chart_formula _ (chart_mem_atlas _ i) (measurableSet_singleton i)
      (singleton_subset_iff.2 (mem_chart_source _ i))]
    have hu : (chartAt (EuclideanSpace ℝ (Fin 0)) i) '' {i} =
        (univ : Set (EuclideanSpace ℝ (Fin 0))) :=
      eq_univ_of_forall fun y => ⟨i, rfl, Subsingleton.elim _ _⟩
    have h0 : volume (univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
      refine le_antisymm ?_ ?_ <;>
        rw [← (EuclideanSpace.basisFun (Fin 0) ℝ).volume_parallelepiped]
      · exact measure_mono fun x _ => by
          rw [mem_parallelepiped_iff]
          exact ⟨0, by simp, Subsingleton.elim _ _⟩
      · exact measure_mono (subset_univ _)
    rw [hu]
    simp [hd, h0]
  refine ⟨h1, ?_⟩
  have := sum_measure_singleton (μ := Riemannian.volumeMeasure (Pinched.zeroMetric (Fin 3)))
    (s := Finset.univ)
  rw [Finset.coe_univ] at this
  rw [← this]
  simp [h1]

attribute [local instance] ChartedSpace.ofDiscreteTopology in
/-- Three points carry a metric for which each has measure one. -/
theorem exists_three_points [MeasurableSpace (Fin 3)] [BorelSpace (Fin 3)] :
    haveI : IsManifold (𝓡 0) ∞ (Fin 3) := IsManifold.of_discreteTopology _
    ∃ g : ContMDiffRiemannianMetric (𝓡 0) ∞ (EuclideanSpace ℝ (Fin 0))
      (fun x : Fin 3 => TangentSpace (𝓡 0) x),
      ∀ i : Fin 3, Riemannian.volumeMeasure g {i} = 1 :=
  ⟨_, three_points.1⟩

end Riemannian.VolumeMeasureSanity

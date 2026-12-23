/-
Tests for the Ricci flow of an Einstein metric.
-/
import Canon.Lemmas.Riemannian.RoundSphere
import Canon.Lemmas.Riemannian.ScaleMetric
import Canon.Lemmas.Riemannian.SmoothFamily
import Canon.Published3.RicciFlow.EinsteinSolution
import Canon.Riemannian.RicciFlow

/-!
# Tests for the Ricci flow of an Einstein metric

* If `Ric = c g`, then the family is a Ricci flow as long as `1 - 2 c t > 0`.
* If the first metric has the constant curvature `κ`, then the metric at the time `t` has the
  constant curvature `κ / (1 - 2 (n - 1) κ t)`.
* The unit sphere of dimension three flows up to the time `1 / 4`; at the time `1 / 8` its metric is
  half of the first one.
-/

namespace Published3.RicciFlow

open Bundle Set
open scoped Manifold ContDiff
open _root_.Riemannian (HasConstantCurvature IsRicciFlowOn ricciTensor scaleMetric_inner
  sphereRoundMetric)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {c : ℝ}

/-- The value of the solution on two tangent vectors. -/
theorem einsteinSolution_inner
    (hg : ∀ (x : M) (v w : TangentSpace (𝓡 n) x), ricciTensor g x v w = c * g.inner x v w) {t : ℝ}
    (ht : 0 < 1 - 2 * c * t) (x : M) (v w : TangentSpace (𝓡 n) x) :
    (einsteinSolution g hg t).inner x v w = (1 - 2 * c * t) * g.inner x v w :=
  scaleMetric_inner ht x v w

/-- The solution begins with the metric `g`. -/
theorem einsteinSolution_zero
    (hg : ∀ (x : M) (v w : TangentSpace (𝓡 n) x), ricciTensor g x v w = c * g.inner x v w) (x : M)
    (v w : TangentSpace (𝓡 n) x) :
    (einsteinSolution g hg 0).inner x v w = g.inner x v w := by
  rw [einsteinSolution_inner hg (by norm_num)]
  ring

set_option maxSynthPendingDepth 3 in
/-- The solution of an Einstein metric is a Ricci flow. -/
theorem isRicciFlowOn_einsteinSolution
    (hg : ∀ (x : M) (v w : TangentSpace (𝓡 n) x), ricciTensor g x v w = c * g.inner x v w)
    {J : Set ℝ} (hJ : J.OrdConnected) (hJ' : J.Nontrivial) (hc : ∀ t ∈ J, 0 < 1 - 2 * c * t) :
    IsRicciFlowOn (einsteinSolution g hg) J where
  ordConnected := hJ
  nontrivial := hJ'
  contDiffOn_chartMetric e he := by
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => (1 - 2 * c * p.1) •
        _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn.chartMetric g.inner e p.2)
        (J ×ˢ e.target) := by
      exact (contDiff_const.sub (contDiff_const.mul contDiff_fst)).contDiffOn.smul
        ((_root_.Riemannian.isMetricOn_chartMetric g he).contDiffOn.comp contDiffOn_snd
          fun p hp => hp.2)
    exact h1.congr fun p hp => _root_.Riemannian.chartMetric_scaleMetric (hc p.1 hp.1) e p.2
  derivWithin_inner t ht x v w := by
    have h1 : HasDerivWithinAt (fun s => (einsteinSolution g hg s).inner x v w)
        (-2 * (c * g.inner x v w)) J t := by
      have h2 : HasDerivAt (fun s => (1 - 2 * c * s) * g.inner x v w)
          (-(2 * c) * g.inner x v w) t := by
        simpa using (((hasDerivAt_id' t).const_mul (2 * c)).const_sub 1).mul_const (g.inner x v w)
      refine (h2.hasDerivWithinAt.congr (fun s hs => einsteinSolution_inner hg (hc s hs) x v w)
        (einsteinSolution_inner hg (hc t ht) x v w)).congr_deriv (by ring)
    rw [h1.derivWithin (_root_.Riemannian.uniqueDiffWithinAt_of_ordConnected hJ hJ' ht),
      einsteinSolution, _root_.Riemannian.ricciTensor_scaleMetric (hc t ht), hg]

/-- A metric of constant curvature `κ` is an Einstein metric with the constant `(n - 1) κ`. -/
theorem isRicciFlowOn_of_hasConstantCurvature {κ : ℝ} (hg : HasConstantCurvature g κ)
    {J : Set ℝ} (hJ : J.OrdConnected) (hJ' : J.Nontrivial)
    (hc : ∀ t ∈ J, 0 < 1 - 2 * ((n - 1) * κ) * t) :
    IsRicciFlowOn (einsteinSolution g fun _ => hg.ricciTensor_eq _) J :=
  isRicciFlowOn_einsteinSolution (fun _ => hg.ricciTensor_eq _) hJ hJ' hc

/-- If the initial metric has constant curvature `κ`, the metric at the time `t` has constant
curvature `κ / (1 - 2 (n - 1) κ t)`. -/
theorem hasConstantCurvature_einsteinSolution {κ t : ℝ} (hg : HasConstantCurvature g κ)
    (ht : 0 < 1 - 2 * ((n - 1) * κ) * t) :
    HasConstantCurvature (einsteinSolution g (fun _ => hg.ricciTensor_eq _) t)
      (κ / (1 - 2 * ((n - 1) * κ) * t)) :=
  hg.scaleMetric ht

/-- The unit sphere of dimension three is an Einstein manifold with the constant `2`. -/
theorem ricciTensor_sphere (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (v w : TangentSpace (𝓡 3) x) :
    ricciTensor (sphereRoundMetric 3) x v w = 2 * (sphereRoundMetric 3).inner x v w := by
  rw [(_root_.Riemannian.hasConstantCurvature_sphereRoundMetric 3).ricciTensor_eq x v w]
  norm_num

/-- The unit sphere of dimension three is the beginning of a Ricci flow up to the time `1 / 4`. -/
theorem isRicciFlowOn_sphere :
    IsRicciFlowOn (einsteinSolution (sphereRoundMetric 3) ricciTensor_sphere) (Ico 0 (1 / 4)) :=
  isRicciFlowOn_einsteinSolution ricciTensor_sphere ordConnected_Ico
    ⟨0, by norm_num, 1 / 8, by norm_num, by norm_num⟩ fun t ht => by linarith [ht.2]

/-- The unit sphere of dimension three has at the time `1 / 8` half of its first metric. -/
theorem einsteinSolution_sphere
    (h : ∀ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (v w : TangentSpace (𝓡 3) x),
      ricciTensor (sphereRoundMetric 3) x v w = 2 * (sphereRoundMetric 3).inner x v w)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (v w : TangentSpace (𝓡 3) x) :
    (einsteinSolution (sphereRoundMetric 3) h (1 / 8)).inner x v w =
      (sphereRoundMetric 3).inner x v w / 2 := by
  rw [einsteinSolution_inner h (by norm_num)]
  ring

end Published3.RicciFlow

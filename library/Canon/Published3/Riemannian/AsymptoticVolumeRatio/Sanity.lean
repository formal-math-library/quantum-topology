/-
Tests for the asymptotic volume ratio.
-/
import Canon.Lemmas.Riemannian.Global.BallVolume
import Canon.Lemmas.Riemannian.ScaleMetric
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SliceGeometry
import Canon.Published3.Riemannian.AsymptoticVolumeRatio
import Canon.Published3.Riemannian.SectionalCurvatureIn
import Canon.Riemannian.VolumeMeasure.Sanity
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Tests for the asymptotic volume ratio

* In Euclidean space it is the volume of the unit ball; for a compact manifold of positive dimension
  it is zero.
* It does not depend on the base point, and it is unchanged when the metric is multiplied by a
  constant.
* For a complete metric of nonnegative curvature it is a limit, and a lower bound of the quotients.
-/

namespace Published3.Riemannian

open scoped Manifold ContDiff ENNReal Topology
open Bundle Filter MeasureTheory Set
open _root_.Riemannian (flatMetric)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

/-- The ratio for the Borel structure that a space carries. -/
theorem asymptoticVolumeRatio_eq [m : MeasurableSpace M] [BorelSpace M] (x : M) :
    asymptoticVolumeRatio g x = liminf (fun r : ℝ =>
      _root_.Riemannian.volumeMeasure g (_root_.Riemannian.ball g x r) / ENNReal.ofReal (r ^ n))
        atTop := by
  obtain rfl : m = borel M := BorelSpace.measurable_eq
  rfl

/-- Value. In Euclidean space the ratio is the volume of the unit ball. -/
theorem asymptoticVolumeRatio_euclidean (x : EuclideanSpace ℝ (Fin n)) :
    asymptoticVolumeRatio (flatMetric (EuclideanSpace ℝ (Fin n))) x =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [asymptoticVolumeRatio_eq]
  refine Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [(_root_.Riemannian.VolumeMeasureSanity.flat_ball x hr).1, mul_comm,
    ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.2 (pow_pos hr n)).ne' ENNReal.ofReal_ne_top]

/-- Value. In Euclidean three-space the ratio is `4π/3`. -/
theorem asymptoticVolumeRatio_euclidean_three (x : EuclideanSpace ℝ (Fin 3)) :
    asymptoticVolumeRatio (flatMetric (EuclideanSpace ℝ (Fin 3))) x =
      ENNReal.ofReal (4 * Real.pi / 3) := by
  rw [asymptoticVolumeRatio_euclidean, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one,
    one_pow, one_mul]
  congr 1
  ring

/-- Value. For a compact manifold of positive dimension the ratio is zero. -/
theorem asymptoticVolumeRatio_of_compactSpace [T2Space M] [CompactSpace M] (hn : n ≠ 0) (x : M) :
    asymptoticVolumeRatio g x = 0 := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  rw [asymptoticVolumeRatio_eq]
  have hV : _root_.Riemannian.volumeMeasure g univ ≠ ⊤ :=
    (_root_.Riemannian.volumeMeasure_compact_lt_top _ isCompact_univ).ne
  have h0 : Tendsto (fun r : ℝ => _root_.Riemannian.volumeMeasure g univ / ENNReal.ofReal (r ^ n))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ n)) atTop (𝓝 ⊤) :=
      ENNReal.tendsto_ofReal_atTop.comp (tendsto_pow_atTop hn)
    simpa using ENNReal.Tendsto.const_div h1 (Or.inr hV)
  refine (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun _ => zero_le) fun r => ?_).liminf_eq
  exact ENNReal.div_le_div_right (measure_mono (subset_univ _)) _

/-- Property. The ratio is unchanged when the metric is multiplied by a positive constant. -/
theorem asymptoticVolumeRatio_scaleMetric {c : ℝ} (hc : 0 < c) (x : M) :
    asymptoticVolumeRatio (_root_.Riemannian.scaleMetric g c) x = asymptoticVolumeRatio g x := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  rw [asymptoticVolumeRatio_eq, asymptoticVolumeRatio_eq]
  have hs : 0 < √c := Real.sqrt_pos.2 hc
  conv_lhs => rw [← (OrderIso.mulLeft₀ (√c) hs).map_atTop, ← liminf_comp]
  refine liminf_congr ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  show _root_.Riemannian.volumeMeasure _ (_root_.Riemannian.ball _ x (√c * r)) /
    ENNReal.ofReal ((√c * r) ^ n) = _
  rw [_root_.Riemannian.ball_scaleMetric hc, _root_.Riemannian.volumeMeasure_scaleMetric hc,
    Measure.smul_apply, smul_eq_mul, mul_pow, ENNReal.ofReal_mul (by positivity),
    ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top]

/-- Property. On a connected manifold the ratio does not depend on the base point. -/
theorem asymptoticVolumeRatio_le_of_connected [T2Space M] [PreconnectedSpace M] (x y : M) :
    asymptoticVolumeRatio g y ≤ asymptoticVolumeRatio g x := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  rw [asymptoticVolumeRatio_eq, asymptoticVolumeRatio_eq]
  obtain ⟨m, hm, hd⟩ := _root_.Riemannian.exists_metricSpace g
  let _ : MetricSpace M := m.replaceTopology hm.symm
  have hball := _root_.Riemannian.ball_eq_metricBall (g := g) hd
  set d := dist x y
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  obtain ⟨b, hb, hbc⟩ := exists_between hc
  have h1 : Tendsto (fun r : ℝ => (r / (r - d)) ^ n) atTop (𝓝 1) := by
    have h2 : Tendsto (fun r : ℝ => 1 + d / (r - d)) atTop (𝓝 (1 + 0)) :=
      ((tendsto_atTop_add_const_right atTop (-d) tendsto_id).const_div_atTop d).const_add 1
    rw [add_zero] at h2
    have h3 := (h2.congr' (f₂ := fun r : ℝ => r / (r - d)) ?_).pow n
    · rwa [one_pow] at h3
    · filter_upwards [eventually_gt_atTop d] with r hr
      have : r - d ≠ 0 := (sub_pos.2 hr).ne'
      field_simp
      ring
  have h2 : ∀ᶠ r : ℝ in atTop, b * ENNReal.ofReal ((r / (r - d)) ^ n) < c := by
    have h3 := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h1) (Or.inr hbc.ne_top) (a := b)
    rw [ENNReal.ofReal_one, mul_one] at h3
    exact h3.eventually_lt_const hbc
  have h4 := (frequently_lt_of_liminf_lt (by isBoundedDefault) hb).and_eventually
    (h2.and ((eventually_gt_atTop d).and (eventually_gt_atTop 0)))
  refine liminf_le_of_frequently_le ((tendsto_atTop_add_const_right atTop (-d)
    tendsto_id).frequently (h4.mono fun r hr => ?_)) (by isBoundedDefault)
  obtain ⟨hr1, hr2, hr3, hr4⟩ := hr
  have hs : 0 < r - d := sub_pos.2 hr3
  refine le_trans ?_ ((mul_le_mul' hr1.le le_rfl).trans hr2.le)
  have hsub : _root_.Riemannian.ball g y (r - d) ⊆ _root_.Riemannian.ball g x r := by
    rw [hball, hball]
    exact Metric.ball_subset_ball' (by rw [dist_comm]; exact (sub_add_cancel r d).le)
  refine (ENNReal.div_le_div_right (measure_mono hsub) _).trans_eq ?_
  rw [div_pow, ENNReal.ofReal_div_of_pos (pow_pos hs n), ← mul_div_assoc,
    ENNReal.div_mul_cancel (ENNReal.ofReal_pos.2 (pow_pos hr4 n)).ne' ENNReal.ofReal_ne_top]
  rfl

/-- Property. For a complete metric of nonnegative sectional curvature the quotient of the volume
and the power of the radius does not increase with the radius, and the ratio is its limit. -/
theorem tendsto_asymptoticVolumeRatio [MeasurableSpace M] [BorelSpace M] [T2Space M]
    [PreconnectedSpace M] (hg : _root_.Riemannian.IsComplete g)
    (h : SectionalCurvatureIn g univ (Ici 0)) (x : M) :
    AntitoneOn (fun r : ℝ => _root_.Riemannian.volumeMeasure g (_root_.Riemannian.ball g x r) /
      ENNReal.ofReal (r ^ n)) (Ioi 0) ∧
    Tendsto (fun r : ℝ => _root_.Riemannian.volumeMeasure g (_root_.Riemannian.ball g x r) /
      ENNReal.ofReal (r ^ n)) atTop (𝓝 (asymptoticVolumeRatio g x)) := by
  obtain ⟨m, hm, hd⟩ := _root_.Riemannian.exists_metricSpace g
  let _ : MetricSpace M := m.replaceTopology hm.symm
  have hball := _root_.Riemannian.ball_eq_metricBall (g := g) hd
  have := _root_.Riemannian.properSpace_of_isComplete g hg hd
  have hX := _root_.Riemannian.KappaSolutions.HasNonnegSectionalCurvature.isNonnegCurved (g := g)
    (fun x u v huv => h x trivial u v huv) hg hd
  have hanti : AntitoneOn (fun r : ℝ => _root_.Riemannian.volumeMeasure g
      (_root_.Riemannian.ball g x r) / ENNReal.ofReal (r ^ n)) (Ioi 0) := by
    intro s hs r hr hsr
    have hs0 : 0 < s := hs
    have hr0 : 0 < r := hr
    have h1 := _root_.Riemannian.pow_mul_volumeMeasure_ball_le g
      (fun a b => by rw [edist_dist, hd]) hX x (div_pos hs0 hr0) ((div_le_one hr0).2 hsr) r
    rw [div_mul_cancel₀ _ hr0.ne', ← hball, ← hball, ← ENNReal.ofReal_pow (by positivity), div_pow,
      ENNReal.ofReal_div_of_pos (pow_pos hr0 n)] at h1
    show _ / _ ≤ _ / _
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 (pow_pos hs0 n)).ne')
      (Or.inl ENNReal.ofReal_ne_top)]
    refine le_of_eq_of_le ?_ h1
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  refine ⟨hanti, ?_⟩
  have h2 : Antitone fun r : ℝ => _root_.Riemannian.volumeMeasure g
      (_root_.Riemannian.ball g x (max r 1)) / ENNReal.ofReal ((max r 1) ^ n) := fun a b hab =>
    hanti (zero_lt_one.trans_le (le_max_right a 1)) (zero_lt_one.trans_le (le_max_right b 1))
      (max_le_max_right 1 hab)
  have h3 := (tendsto_atTop_iInf h2).congr' (f₂ := fun r : ℝ => _root_.Riemannian.volumeMeasure g
      (_root_.Riemannian.ball g x r) / ENNReal.ofReal (r ^ n)) (by
    filter_upwards [eventually_ge_atTop 1] with r hr
    rw [max_eq_left hr])
  rwa [asymptoticVolumeRatio_eq, h3.liminf_eq]

end Published3.Riemannian

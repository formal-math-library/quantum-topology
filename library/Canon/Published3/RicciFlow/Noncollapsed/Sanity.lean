/-
Tests for noncollapsing.
-/
import Canon.Lemmas.Links3.Riemannian.FlatTorusCurvature
import Canon.Lemmas.Manifold.FlatTorusVolumeMeasure
import Canon.Lemmas.Riemannian.Global.BallVolume
import Canon.Lemmas.Riemannian.RoundSphere
import Canon.Lemmas.Riemannian.ScaleMetric
import Canon.Published3.RicciFlow.Noncollapsed
import Canon.Riemannian.CurvatureNorm.Sanity
import Canon.Riemannian.VolumeMeasure.Sanity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Tests for noncollapsing

* Euclidean space is noncollapsed on every scale, with the volume of the unit ball as the best
  constant.
* The flat torus `ℝᵈ / ℤᵈ`, `d ≥ 1`, has volume one, so it is collapsed on large scales.
* On the unit three-sphere the curvature bound holds for balls of radius `1/2` and fails for balls
  of radius `3/5`, which therefore are noncollapsed for every constant.
* The notion is invariant under scaling, and balls of the largest radius may be left out.
-/

namespace Published3.RicciFlow.NoncollapsedSanity

open scoped Manifold ContDiff ENNReal
open Bundle MeasureTheory Set

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {κ r : ℝ} {x : M}

/-- The notion for the Borel structure that a space carries. -/
theorem iff_volumeMeasure [m : MeasurableSpace M] [BorelSpace M] :
    IsNoncollapsedAt g κ r x ↔
      ((∀ y ∈ Riemannian.ball g x r, Riemannian.curvatureNorm g y ≤ (r ^ 2)⁻¹) →
        ENNReal.ofReal (κ * r ^ n) ≤ Riemannian.volumeMeasure g (Riemannian.ball g x r)) := by
  obtain rfl : m = borel M := BorelSpace.measurable_eq
  rfl

/-- Euclidean space is `κ`-noncollapsed exactly when `κ` is at most the volume of the unit
ball, whatever the scale. -/
theorem euclidean_iff {k : ℕ} (κ : ℝ) {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin k)) :
    IsNoncollapsedAt (Riemannian.flatMetric (EuclideanSpace ℝ (Fin k))) κ r x ↔
      ENNReal.ofReal κ ≤ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) := by
  have hk : (0 : ℝ) < r ^ k := pow_pos hr k
  rw [iff_volumeMeasure, (Riemannian.VolumeMeasureSanity.flat_ball x hr).1,
    ENNReal.ofReal_mul' hk.le, mul_comm,
    ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hk).ne' ENNReal.ofReal_ne_top]
  refine ⟨fun h => h fun y _ => ?_, fun h _ => h⟩
  rw [Riemannian.CurvatureNormSanity.euclidean]
  positivity

/-- Euclidean three-space is `4`-noncollapsed on every scale and not `5`-noncollapsed on any: the
unit ball has volume `4π/3`. -/
theorem euclidean_three {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin 3)) :
    IsNoncollapsedAt (Riemannian.flatMetric (EuclideanSpace ℝ (Fin 3))) 4 r x ∧
      ¬ IsNoncollapsedAt (Riemannian.flatMetric (EuclideanSpace ℝ (Fin 3))) 5 r x := by
  have h3 := Real.pi_gt_three
  have h4 := Real.pi_lt_d2
  rw [euclidean_iff _ hr, euclidean_iff _ hr, EuclideanSpace.volume_ball_fin_three,
    ENNReal.ofReal_one, one_pow, one_mul, ENNReal.ofReal_le_ofReal_iff (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)]
  constructor <;> linarith

/-- The flat torus `ℝᵈ / ℤᵈ` is collapsed on every scale `r` with `κ rᵈ > 1`, since its volume
is one. -/
theorem flatTorus {d : ℕ} {κ r : ℝ} (h : 1 < κ * r ^ d) (q : Manifold.FlatTorus d) :
    ¬ IsNoncollapsedAt (Manifold.FlatTorus.metric d) κ r q := by
  rw [iff_volumeMeasure]
  intro hn
  have h1 := hn fun y _ => by
    rw [FlatTorus.curvatureNorm_eq_zero]
    positivity
  rw [Manifold.FlatTorus.volumeMeasure_metric] at h1
  have h2 := h1.trans prob_le_one
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at h2
  linarith

/-- The unit three-sphere has `|Rm| = √12`, which lies between `(5/3)²` and `2²`: balls of radius
`1/2` satisfy the curvature bound, so they are collapsed for large `κ`, and balls of radius `3/5`
violate it. -/
theorem sphere (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) :
    (∃ κ, ¬ IsNoncollapsedAt (Riemannian.sphereRoundMetric 3) κ (1 / 2) x) ∧
      ∀ κ, IsNoncollapsedAt (Riemannian.sphereRoundMetric 3) κ (3 / 5) x := by
  have hR : ∀ y, Riemannian.curvatureNorm (Riemannian.sphereRoundMetric 3) y = √12 := fun y => by
    rw [(Riemannian.hasConstantCurvature_sphereRoundMetric 3).curvatureNorm_eq]
    norm_num
  constructor
  · let _ : MeasurableSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) := borel _
    have : BorelSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) := ⟨rfl⟩
    have hV : Riemannian.volumeMeasure (Riemannian.sphereRoundMetric 3)
        (Riemannian.ball (Riemannian.sphereRoundMetric 3) x (1 / 2)) < ⊤ :=
      (measure_mono (subset_univ _)).trans_lt
        (Riemannian.volumeMeasure_compact_lt_top _ isCompact_univ)
    refine ⟨8 * (ENNReal.toReal (Riemannian.volumeMeasure (Riemannian.sphereRoundMetric 3)
        (Riemannian.ball (Riemannian.sphereRoundMetric 3) x (1 / 2))) + 1), fun h => ?_⟩
    have h1 := h fun y _ => by
      rw [hR, Real.sqrt_le_left (by norm_num)]
      norm_num
    refine absurd h1 (not_le.2 ?_)
    rw [ENNReal.lt_ofReal_iff_toReal_lt hV.ne]
    have : (0 : ℝ) ≤ ENNReal.toReal (Riemannian.volumeMeasure (Riemannian.sphereRoundMetric 3)
        (Riemannian.ball (Riemannian.sphereRoundMetric 3) x (1 / 2))) := ENNReal.toReal_nonneg
    linarith
  · intro κ h
    have h1 := h x (Riemannian.mem_ball_self _ x (by norm_num))
    rw [hR, Real.sqrt_le_left (by norm_num)] at h1
    norm_num at h1

/-- So the unit three-sphere is not `κ`-noncollapsed on the scale `1` for large `κ`: the balls of
radius `1/2` count, although those of radius `1` violate the curvature bound. -/
theorem sphere_one : ∃ κ, ¬ IsNoncollapsed (Riemannian.sphereRoundMetric 3) κ 1 := by
  let x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨κ, hκ⟩ := (sphere x).1
  exact ⟨κ, fun h => hκ (h x (1 / 2) (by norm_num) (by norm_num))⟩

/-- The notion is invariant under scaling: multiplying the metric by `c` multiplies the scale
by `√c`. -/
theorem scaleMetric_iff {c : ℝ} (hc : 0 < c) :
    IsNoncollapsedAt (Riemannian.scaleMetric g c) κ (√c * r) x ↔ IsNoncollapsedAt g κ r x := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have hs : 0 < √c := Real.sqrt_pos.2 hc
  have hk : 0 < √c ^ n := pow_pos hs n
  rw [iff_volumeMeasure, iff_volumeMeasure, Riemannian.ball_scaleMetric hc,
    Riemannian.volumeMeasure_scaleMetric hc, Measure.smul_apply, smul_eq_mul,
    show κ * (√c * r) ^ n = √c ^ n * (κ * r ^ n) by ring, ENNReal.ofReal_mul hk.le,
    ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hk).ne' ENNReal.ofReal_ne_top]
  refine imp_congr (forall₂_congr fun y _ => ?_) Iff.rfl
  rw [Riemannian.curvatureNorm_scaleMetric hc, mul_pow, Real.sq_sqrt hc.le, mul_inv,
    mul_le_mul_iff_right₀ (inv_pos.2 hc)]

/-- A smaller constant is a weaker condition. -/
theorem mono {κ' : ℝ} (h : IsNoncollapsedAt g κ r x) (hr : 0 ≤ r) (hκ : κ' ≤ κ) :
    IsNoncollapsedAt g κ' r x := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  exact fun hR => (ENNReal.ofReal_le_ofReal (by gcongr)).trans (h hR)

/-- It makes no difference whether the balls of the largest radius `ρ` are included. -/
theorem isNoncollapsed_iff_lt {ρ : ℝ} :
    IsNoncollapsed g κ ρ ↔ ∀ (x : M) (r : ℝ), 0 < r → r < ρ → IsNoncollapsedAt g κ r x := by
  refine ⟨fun h x r hr hρ => h x r hr hρ.le, fun h x r hr hρ => ?_⟩
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  intro hR
  have hsub : ∀ s ≤ r, Riemannian.ball g x s ⊆ Riemannian.ball g x r := fun s hs y hy =>
    lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal hs)
  have key : ∀ s ∈ Ioo 0 r,
      ENNReal.ofReal (κ * s ^ n) ≤ Riemannian.volumeMeasure g (Riemannian.ball g x r) :=
    fun s hs => (h x s hs.1 (hs.2.trans_le hρ) fun y hy =>
      (hR y (hsub s hs.2.le hy)).trans (by
        have := hs.1
        have := hs.2
        gcongr)).trans (measure_mono (hsub s hs.2.le))
  have hcont : Filter.Tendsto (fun s : ℝ => ENNReal.ofReal (κ * s ^ n)) (nhdsWithin r (Iio r))
      (nhds (ENNReal.ofReal (κ * r ^ n))) :=
    (ENNReal.continuous_ofReal.comp (by fun_prop)).continuousWithinAt
  exact le_of_tendsto hcont (Filter.eventually_of_mem (Ioo_mem_nhdsLT hr) key)

/-- Euclidean three-space is noncollapsed on all scales, and no torus of positive dimension is. -/
theorem all_scales {d : ℕ} (hd : d ≠ 0) :
    (∀ ρ, IsNoncollapsed (Riemannian.flatMetric (EuclideanSpace ℝ (Fin 3))) 4 ρ) ∧
      ∀ κ > 0, ∃ ρ, ¬ IsNoncollapsed (Manifold.FlatTorus.metric d) κ ρ := by
  refine ⟨fun ρ x r hr _ => (euclidean_three hr x).1, fun κ hκ => ?_⟩
  refine ⟨1 + 2 / κ, fun h => flatTorus (κ := κ) (r := 1 + 2 / κ) ?_ 0
    (h 0 (1 + 2 / κ) (by positivity) le_rfl)⟩
  have h1 : (1 : ℝ) ≤ 1 + 2 / κ := le_add_of_nonneg_right (by positivity)
  calc (1 : ℝ) < κ * (1 + 2 / κ) := by
        rw [mul_add, mul_div_cancel₀ _ hκ.ne']
        linarith
    _ ≤ κ * (1 + 2 / κ) ^ d := by
        gcongr
        exact le_self_pow₀ h1 hd

end Published3.RicciFlow.NoncollapsedSanity

/-
Tests for the thick and the thin part.
-/
import Canon.Lemmas.Links3.RicciFlow.AlmostHyperbolic
import Canon.Lemmas.Links3.RicciFlow.ScaledDiameter
import Canon.Lemmas.Links3.Riemannian.CollapsingTorus
import Canon.Lemmas.Links3.Riemannian.CurvatureDerivativeContinuity
import Canon.Lemmas.Links3.Riemannian.CurvatureDerivativeValues
import Canon.Lemmas.Links3.Riemannian.SectionalCurvatureIn
import Canon.Lemmas.Links3.Riemannian.TwoTensorNorm
import Canon.Lemmas.Riemannian.Global.BallVolume
import Canon.Lemmas.Riemannian.Global.SmallBallVolume
import Canon.Lemmas.Riemannian.RoundSphere
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SliceGeometry
import Canon.Published3.RicciFlow.ThickThin
import Canon.Published3.Riemannian.Diameter.Sanity
import Canon.Published3.Riemannian.SectionalCurvatureIn.Sanity
import Canon.Riemannian.ConstantCurvature.Sanity
import Canon.Riemannian.VolumeMeasure.Sanity
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Tests for the thick and the thin part
-/

namespace Published3.RicciFlow.ThickThinSanity

open scoped Manifold ContDiff ENNReal
open Bundle Filter MeasureTheory Set
open _root_.Riemannian (ball volumeMeasure scaleMetric flatMetric HasConstantCurvature)
open Published3.Riemannian (SectionalCurvatureIn curvatureDerivNormSqAt diameter)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {w : ℝ} {x : M}

/-- The notion of a thin point for the Borel structure that a space carries. -/
theorem isThinAt_iff [m : MeasurableSpace M] [BorelSpace M] :
    IsThinAt g w x ↔ ∃ r ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal r ≤ diameter g univ ∧
      volumeMeasure g (ball g x r) ≤ ENNReal.ofReal (w * r ^ n) ∧
      SectionalCurvatureIn g (ball g x r) (Ici (-(r ^ 2)⁻¹)) := by
  obtain rfl : m = borel M := BorelSpace.measurable_eq
  rfl

/-- A point of Euclidean space is `w`-thin exactly when `w` is at least the volume of the unit
ball. -/
theorem isThinAt_euclidean_iff {k : ℕ} [NeZero k] (w : ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    IsThinAt (flatMetric (EuclideanSpace ℝ (Fin k))) w x ↔
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) ≤ ENNReal.ofReal w := by
  have h {r : ℝ} (hr : 0 < r) : volumeMeasure (flatMetric (EuclideanSpace ℝ (Fin k)))
      (ball (flatMetric (EuclideanSpace ℝ (Fin k))) x r) ≤ ENNReal.ofReal (w * r ^ k) ↔
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) ≤ ENNReal.ofReal w := by
    have hk : (0 : ℝ) < r ^ k := pow_pos hr k
    rw [(_root_.Riemannian.VolumeMeasureSanity.flat_ball x hr).1, ENNReal.ofReal_mul' hk.le,
      mul_comm, ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.2 hk).ne' ENNReal.ofReal_ne_top]
  rw [isThinAt_iff]
  refine ⟨fun ⟨r, hr, _, hv, _⟩ => (h hr.1).1 hv, fun hw => ⟨1 / 2, by norm_num, ?_,
    (h (by norm_num)).2 hw, Riemannian.sectionalCurvatureIn_of_constant
      (_root_.Riemannian.ConstantCurvatureSanity.euclidean k) (by norm_num)⟩⟩
  rw [Riemannian.DiameterSanity.diameter_of_convex convex_univ]
  refine (le_of_eq ?_).trans (Metric.edist_le_ediam_of_mem (mem_univ 0)
    (mem_univ (EuclideanSpace.single (0 : Fin k) (1 / 2 : ℝ))))
  rw [edist_dist, dist_zero_left, PiLp.norm_single]
  norm_num

/-- The diameter of a closed manifold is finite. -/
private theorem diameter_ne_top [T2Space M] [CompactSpace M] [PreconnectedSpace M] :
    diameter g univ ≠ ⊤ := by
  obtain ⟨m, hm, hd⟩ := _root_.Riemannian.exists_metricSpace g
  let _ : MetricSpace M := m.replaceTopology hm.symm
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.1 (isCompact_univ (X := M)).isBounded
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal C) ENNReal.ofReal_ne_top
    (iSup₂_le fun x hx => iSup₂_le fun y hy => ?_)
  rw [Riemannian.DiameterSanity.distanceIn_univ]
  exact (hd x y).trans_le (ENNReal.ofReal_le_ofReal (hC hx hy))

/-- If a multiple of a metric is thin, the metric has a ball as in the definition, whose radius may
exceed one. -/
private theorem exists_of_isThinAt_scaleMetric [MeasurableSpace M] [BorelSpace M] {c : ℝ}
    (hc : 0 < c) (h : IsThinAt (scaleMetric g c) w x) :
    ∃ r > 0, ENNReal.ofReal r ≤ diameter g univ ∧
      volumeMeasure g (ball g x r) ≤ ENNReal.ofReal (w * r ^ n) ∧
      SectionalCurvatureIn g (ball g x r) (Ici (-(r ^ 2)⁻¹)) := by
  obtain ⟨r, hr, hd, hv, hK⟩ := isThinAt_iff.1 h
  have hs : 0 < √c := Real.sqrt_pos.2 hc
  have hn : 0 < √c ^ n := pow_pos hs n
  obtain ⟨q, rfl⟩ : ∃ q, r = √c * q := ⟨r / √c, (mul_div_cancel₀ r hs.ne').symm⟩
  rw [_root_.Riemannian.ball_scaleMetric hc] at hv hK
  refine ⟨q, pos_of_mul_pos_right hr.1 hs.le, ?_, ?_, fun y hy u v huv => ?_⟩
  · rwa [diameter_scaleMetric hc, ENNReal.ofReal_mul hs.le, ENNReal.mul_le_mul_iff_right
      (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top] at hd
  · rwa [_root_.Riemannian.volumeMeasure_scaleMetric hc, Measure.smul_apply, smul_eq_mul, mul_pow,
      mul_left_comm, ENNReal.ofReal_mul hn.le, ENNReal.mul_le_mul_iff_right
        (ENNReal.ofReal_pos.2 hn).ne' ENNReal.ofReal_ne_top] at hv
  · have h1 := (Riemannian.sectionalCurvatureIn_scaleMetric hc).1 hK y hy u v huv
    rw [mem_ofPred_eq, mem_Ici, mul_pow, Real.sq_sqrt hc.le, mul_inv, ← mul_neg] at h1
    exact le_of_mul_le_mul_left h1 (inv_pos.2 hc)

/-- On a closed manifold no multiple of the metric is `w`-thin at the point `x`, when `w` is
small: a small manifold need not be collapsed. -/
theorem exists_forall_not_isThinAt [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (x : M) :
    ∃ w > 0, ∀ c > 0, ¬ IsThinAt (scaleMetric g c) w x := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨c₀, hc₀, δ, hδ, hvol⟩ := _root_.Riemannian.exists_pos_mul_pow_le_volumeMeasure_ball g x
  have hD0 : 0 ≤ (diameter g univ).toReal := ENNReal.toReal_nonneg
  set D := (diameter g univ).toReal
  set q := min 1 (δ / (D + 1))
  have hq : 0 < q := lt_min one_pos (by positivity)
  refine ⟨c₀ * q ^ n / 2, by positivity, fun c hc ht => ?_⟩
  obtain ⟨r, hr, hd, hv, -⟩ := exists_of_isThinAt_scaleMetric hc ht
  have hrD : r ≤ D := (ENNReal.ofReal_le_iff_le_toReal diameter_ne_top).1 hd
  have hqδ : q * r ≤ δ := by
    calc q * r ≤ δ / (D + 1) * (D + 1) := by gcongr; exacts [min_le_right _ _, by linarith]
      _ = δ := div_mul_cancel₀ δ (by positivity)
  have h3 := (hvol _ (mul_pos hq hr) hqδ).trans ((measure_mono (_root_.Riemannian.ball_subset_ball
    g x (mul_le_of_le_one_left hr.le (min_le_left _ _)))).trans hv)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity), mul_pow, ← mul_assoc] at h3
  have h4 : 0 < c₀ * q ^ n * r ^ n := by positivity
  linarith

/-- A torus with two short sides is thin everywhere. -/
theorem eventually_isThinAt_flatTorus (hw : 0 < w) :
    ∀ᶠ k in atTop, ∀ q, IsThinAt (Riemannian.CollapsingTorus.metric 0 k) w q := by
  obtain ⟨N, hN⟩ := exists_nat_gt (64 / w)
  filter_upwards [eventually_ge_atTop N] with k hk q
  refine isThinAt_iff.2 ⟨1 / 4, by norm_num, le_trans (ENNReal.ofReal_le_ofReal ?_)
    (Riemannian.CollapsingTorus.le_diameter 0 k),
    (Riemannian.CollapsingTorus.volumeMeasure_metric_le 0 k _).trans
      (ENNReal.ofReal_le_ofReal ?_),
    Riemannian.CollapsingTorus.sectionalCurvatureIn_zero k (by norm_num) _⟩
  · exact one_div_le_one_div_of_le Real.pi_pos Real.pi_le_four
  · have hkN : (N : ℝ) ≤ k := by exact_mod_cast hk
    have h1 : 64 < w * (k + 1) := (div_lt_iff₀' hw).1 (by linarith)
    have h2 : (1 : ℝ) ≤ k + 1 := by linarith [k.cast_nonneg (α := ℝ)]
    rw [abs_zero, Real.exp_zero, div_le_iff₀ (by positivity)]
    nlinarith

/-- No multiple of the product of a circle and a small torus of revolution is thin: the volume is
small, but the curvature is not bounded below as asked. -/
theorem exists_forall_not_isThinAt_torusOfRevolution :
    ∃ w > 0, ∀ k, ∀ c > 0, ¬ IsThinAt (scaleMetric (Riemannian.CollapsingTorus.metric 1 k) c) w
      (Manifold.FlatTorus.proj !₂[1 / 2, 0, 0]) := by
  refine ⟨Real.exp (-2) / 2, by positivity, fun k c hc h => ?_⟩
  obtain ⟨r, hr, -, hv, hK⟩ := exists_of_isThinAt_scaleMetric hc h
  have h1 := Riemannian.CollapsingTorus.mem_of_sectionalCurvatureIn 1 k fun x hx =>
    hK x (hx ▸ _root_.Riemannian.mem_ball_self _ _ hr)
  rw [mem_Ici, neg_le_neg_iff, mul_one, ← mul_pow] at h1
  have hrk : r * (k + 1) ≤ 1 / 2 := by
    have h2 : (2 * Real.pi * (k + 1) * r) ^ 2 ≤ 1 := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg r)).trans_eq
        (inv_mul_cancel₀ (pow_pos hr 2).ne')
    have h3 := (sq_le_one_iff₀ (mul_nonneg (by positivity) hr.le)).1 h2
    have h4 : 0 ≤ r * (k + 1) := mul_nonneg hr.le (by positivity)
    nlinarith [Real.two_le_pi]
  have h2 := (Riemannian.CollapsingTorus.le_volumeMeasure_ball 1 k hr hrk _).trans hv
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (pow_pos hr 3).le), abs_one,
    mul_one] at h2
  have h4 : 0 < Real.exp (-2) * r ^ 3 := mul_pos (Real.exp_pos _) (pow_pos hr 3)
  linarith

/-- A metric of constant curvature `κ` is almost hyperbolic at the time `t` up to the error `ξ`
exactly when `√n |1 + 2 (n - 1) t κ| < ξ`. -/
theorem isAlmostHyperbolicOn_of_hasConstantCurvature {κ t ξ : ℝ} {s : Set M}
    (h : HasConstantCurvature g κ) (hs : s.Nonempty) :
    IsAlmostHyperbolicOn g t s ξ ↔ √n * |1 + 2 * (n - 1) * t * κ| < ξ := by
  have h1 (x : M) (b : Fin n → TangentSpace (𝓡 n) x)
      (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
      √(∑ i, ∑ j, (2 * t * _root_.Riemannian.ricciTensor g x (b i) (b j) +
        if i = j then 1 else 0) ^ 2) = √n * |1 + 2 * (n - 1) * t * κ| := by
    have h2 (i j : Fin n) : (2 * t * _root_.Riemannian.ricciTensor g x (b i) (b j) +
        if i = j then 1 else 0) ^ 2 = if i = j then (1 + 2 * (n - 1) * t * κ) ^ 2 else 0 := by
      rw [h.ricciTensor_eq, hb]
      split_ifs <;> ring
    simp only [h2, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [Real.sqrt_mul n.cast_nonneg, Real.sqrt_sq_eq_abs]
  rw [isAlmostHyperbolicOn_iff]
  refine ⟨fun hx => ?_, fun hξ x _ b hb => (h1 x b hb).trans_lt hξ⟩
  obtain ⟨x, hxs⟩ := hs
  obtain ⟨b, hb⟩ := Riemannian.exists_orthonormal g x
  exact (h1 x b hb).symm.trans_lt (hx x hxs b hb)

/-- A metric on a three-manifold has the constant curvature `-1 / (4 t)` exactly when it is almost
hyperbolic at the time `t` up to every positive error. -/
theorem forall_isAlmostHyperbolicOn_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)} {t : ℝ} (ht : 0 < t) :
    (∀ ξ > 0, IsAlmostHyperbolicOn g t univ ξ) ↔ HasConstantCurvature g (-(4 * t)⁻¹) := by
  rw [← Riemannian.SectionalCurvatureInSanity.univ_singleton_iff]
  refine ⟨fun h x hx u v huv => ?_, fun h ξ hξ => isAlmostHyperbolicOn_of_sectionalCurvatureIn ht
    (ε := 0) (fun x hx u v huv => ?_) (by linarith)⟩
  · have h1 : |4 * t * _root_.Riemannian.sectionalCurvature
        (_root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn.chartMetric g.inner (chartAt _ x))
        (chartAt _ x x) u v + 1| ≤ 0 := le_of_forall_pos_le_add fun ε hε => by
      have := (h (ε / 3) (by positivity)).sectionalCurvatureIn x hx u v huv
      rw [mem_ofPred_eq, mul_div_cancel₀ ε three_ne_zero] at this
      linarith
    have h2 := abs_nonpos_iff.1 h1
    rw [mem_singleton_iff]
    field_simp
    linarith
  · rw [h x hx u v huv, mem_ofPred_eq, mul_neg, mul_inv_cancel₀ (by positivity)]
    norm_num

/-- For a metric of constant curvature `κ < 0`, without a condition on the volume, the least
constants for the control of the curvature are the root of `2 n (n - 1)` and zero. -/
theorem hasLocalCurvatureControl_of_neg [Nonempty M] {κ ρ : ℝ} {K : ℕ → ℝ} (hn : 2 ≤ n)
    (h : HasConstantCurvature g κ) (h0 : κ < 0) (hw : w ≤ 0) (hρ : (√(-κ))⁻¹ ≤ ρ) :
    HasLocalCurvatureControl g w ρ ⊤ K ↔ √(2 * n * (n - 1)) ≤ K 0 ∧ ∀ m, 0 ≤ K (m + 1) := by
  have hv {r : ℝ} (hr : 0 < r) : ENNReal.ofReal (w * r ^ n) = 0 :=
    ENNReal.ofReal_eq_zero.2 (mul_nonpos_of_nonpos_of_nonneg hw (pow_nonneg hr.le n))
  have hs : 0 < √(-κ) := Real.sqrt_pos.2 (neg_pos.2 h0)
  have hs2 : √(-κ) ^ 2 = -κ := Real.sq_sqrt (neg_pos.2 h0).le
  have hn' : (0 : ℝ) ≤ 2 * n * (n - 1) :=
    mul_nonneg (by positivity) (sub_nonneg.2 (by exact_mod_cast one_le_two.trans hn))
  have h1 (x : M) : √(curvatureDerivNormSqAt g 0 x) = √(2 * n * (n - 1)) * -κ := by
    rw [Riemannian.curvatureDerivNormSqAt_zero_of_hasConstantCurvature h, Real.sqrt_mul hn',
      Real.sqrt_sq_eq_abs, abs_of_neg h0]
  have h2 (x : M) (m : ℕ) : √(curvatureDerivNormSqAt g (m + 1) x) = 0 := by
    rw [Riemannian.curvatureDerivNormSqAt_succ_of_hasConstantCurvature h, Real.sqrt_zero]
  constructor
  · intro hc
    obtain ⟨x⟩ := ‹Nonempty M›
    have h3 (m : ℕ) := hc x (√(-κ))⁻¹ (inv_pos.2 hs) hρ (by
      rw [hv (inv_pos.2 hs)]
      exact zero_le) (Riemannian.sectionalCurvatureIn_of_constant h (by
        rw [inv_pow, inv_inv, hs2, neg_neg, mem_Ici])) m le_top
    refine ⟨?_, fun m => ?_⟩
    · have h4 := h3 0
      rw [h1, zero_add, inv_pow, inv_inv, hs2] at h4
      exact le_of_mul_le_mul_right h4 (neg_pos.2 h0)
    · have h4 := h3 (m + 1)
      rw [h2] at h4
      exact nonneg_of_mul_nonneg_left h4 (by positivity)
  · rintro ⟨hK0, hK⟩ x r hr - - hκ m -
    have h3 : κ ∈ Ici (-(r ^ 2)⁻¹) := Riemannian.mem_of_hasConstantCurvature h hn
      (_root_.Riemannian.mem_ball_self g x hr) hκ
    rcases m with _ | k
    · rw [h1, zero_add]
      exact mul_le_mul hK0 (neg_le.1 h3) (neg_pos.2 h0).le ((Real.sqrt_nonneg _).trans hK0)
    · rw [h2]
      exact mul_nonneg (hK k) (by positivity)

/-- On a closed manifold the curvature is controlled up to every scale, with constants that depend
on the metric. -/
theorem exists_hasLocalCurvatureControl [CompactSpace M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (w ρ : ℝ) :
    ∃ K, HasLocalCurvatureControl g w ρ ⊤ K := by
  have h (m : ℕ) : ∃ C, ∀ x, curvatureDerivNormSqAt g m x ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image
      (Riemannian.continuous_curvatureDerivNormSqAt g m).continuousOn
    exact ⟨C, fun x => hC (mem_image_of_mem _ (mem_univ x))⟩
  choose C hC using h
  refine ⟨fun m => √(C m) * ρ ^ (m + 2), fun x r hr hrρ _ _ m _ => ?_⟩
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact mul_le_mul (Real.sqrt_le_sqrt (hC m x)) (pow_le_pow_left₀ hr.le hrρ _) (by positivity)
    (Real.sqrt_nonneg _)

/-- On the product of a torus of revolution and a circle a bound for the curvature is none for its
derivative. -/
theorem exists_hasLocalCurvatureControl_warpedTorus :
    ∃ K, HasLocalCurvatureControl Riemannian.WarpedTorus.metric 0 1 0 K ∧
      ¬ HasLocalCurvatureControl Riemannian.WarpedTorus.metric 0 1 1 K := by
  obtain ⟨K, hK⟩ := exists_hasLocalCurvatureControl Riemannian.WarpedTorus.metric 0 1
  refine ⟨fun m => if m = 0 then K 0 else 0, fun x r hr hr1 hv hs m hm => ?_, fun h => ?_⟩
  · obtain rfl : m = 0 := by simpa using hm
    exact hK x r hr hr1 hv hs 0 le_top
  · have hpi : 0 < 2 * Real.pi := by positivity
    have h1 := h (Manifold.FlatTorus.proj !₂[1 / 4, 0, 0]) (2 * Real.pi)⁻¹ (inv_pos.2 hpi)
      (inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])) (by simp) (fun x _ u v huv => by
        rw [inv_pow, inv_inv]
        exact (Riemannian.WarpedTorus.sectionalCurvatureIn x (mem_univ x) u v huv).1) 1 le_rfl
    rw [Riemannian.WarpedTorus.curvatureDerivNormSqAt_one.2] at h1
    exact (h1.trans_eq (zero_mul _)).not_gt (Real.sqrt_pos.2 (by positivity))

/-- On the round sphere the curvature is controlled at all scales by the same constants exactly when
the number `w` is positive. -/
theorem exists_hasLocalCurvatureControl_sphere (n : ℕ) (hn : 2 ≤ n) :
    (∃ K, ∀ ρ, HasLocalCurvatureControl (_root_.Riemannian.sphereRoundMetric n) w ρ ⊤ K) ↔
      0 < w := by
  let _ : MeasurableSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := borel _
  have : BorelSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := ⟨rfl⟩
  have h := _root_.Riemannian.hasConstantCurvature_sphereRoundMetric n
  have hn' : (0 : ℝ) < 2 * n * (n - 1) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact mul_pos (by linarith) (by linarith)
  have hn0 : 0 < √(2 * n * (n - 1)) := Real.sqrt_pos.2 hn'
  constructor
  · rintro ⟨K, hK⟩
    by_contra hw
    obtain ⟨r, hr⟩ := ((Filter.tendsto_pow_atTop (α := ℝ) two_ne_zero).eventually_gt_atTop
      (K 0 / √(2 * n * (n - 1)))).and (Filter.eventually_gt_atTop 0) |>.exists
    obtain ⟨x⟩ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    have h1 := hK r x r hr.2 le_rfl (by
      rw [ENNReal.ofReal_eq_zero.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hw)
        (pow_nonneg hr.2.le n))]
      exact zero_le) (Riemannian.sectionalCurvatureIn_of_constant h (by
        rw [mem_Ici]
        have : 0 < (r ^ 2)⁻¹ := inv_pos.2 (pow_pos hr.2 2)
        linarith)) 0 le_top
    rw [Riemannian.curvatureDerivNormSqAt_zero_of_hasConstantCurvature h, zero_add, one_pow,
      mul_one, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hr.2 2)] at h1
    rw [div_lt_iff₀ hn0, mul_comm] at hr
    exact h1.not_gt hr.1
  · intro hw
    set V := volumeMeasure (_root_.Riemannian.sphereRoundMetric n) univ
    have hV : V < ⊤ := _root_.Riemannian.volumeMeasure_compact_lt_top _ isCompact_univ
    refine ⟨fun m => if m = 0 then √(2 * n * (n - 1)) * (max 1 (V.toReal / w)) ^ 2 else 0,
      fun ρ x r hr _ hv _ m _ => ?_⟩
    beta_reduce
    rcases m with _ | k
    · rw [Riemannian.curvatureDerivNormSqAt_zero_of_hasConstantCurvature h, if_pos rfl, zero_add,
        one_pow, mul_one, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hr 2)]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le ?_ 2) hn0.le
      have h1 := hv.trans (measure_mono (subset_univ _))
      rw [ENNReal.ofReal_le_iff_le_toReal hV.ne, ← le_div_iff₀' hw] at h1
      rcases le_or_gt r 1 with h2 | h2
      · exact h2.trans (le_max_left _ _)
      · exact ((le_self_pow₀ h2.le (by omega)).trans h1).trans (le_max_right _ _)
    · rw [Riemannian.curvatureDerivNormSqAt_succ_of_hasConstantCurvature h, Real.sqrt_zero,
        if_neg k.succ_ne_zero, zero_mul]

end Published3.RicciFlow.ThickThinSanity

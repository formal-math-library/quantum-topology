/-
Tests for Hamilton–Ivey pinching.
-/
import Canon.Lemmas.Links3.RicciFlow.Pinching
import Canon.Lemmas.Links3.RicciFlow.WarpedScalar
import Canon.Lemmas.Links3.Riemannian.ConstantScalarCurvature
import Canon.Lemmas.Links3.Riemannian.WarpedMetric
import Canon.Lemmas.Riemannian.HamiltonIvey.Pinching
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.Slice
import Canon.Published3.RicciFlow.Pinching
import Canon.Published3.Riemannian.ScalarCurvature.Sanity

/-!
# Tests for Hamilton–Ivey pinching

* The bound is `-k / τ` at `1 / τ` and zero at `e^k / τ`, and grows faster than every multiple of
  `X`.
* A metric of constant curvature `κ` is pinched at the time `t` if and only if `κ (1 + t) ≥ -1/2`.
* The metric `dr² + cosh² (s r) dμ² + cos² (s r) dλ²`, which at `r = 0` has the sectional curvatures
  `-s²`, `s²` and `0`, is pinched there at the time `t` if and only if `2 s² (1 + t) ≤ e³`.
* The metric `dr² + e^{r²/4} (dμ² + dλ²)` is pinched at the time `0` where `r = 0`, but not
  everywhere.
* Pinching at a time implies pinching at earlier times. Ricci flows of closed manifolds are pinched
  if their sectional curvature at the time `0` is at least `-1/2`.
-/

namespace Published3.RicciFlow.PinchingSanity

open scoped Manifold ContDiff Topology
open Bundle Set Filter
open _root_.Riemannian (HasConstantCurvature IsRicciFlowOn sectionalCurvature warpedMetric)
open _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

/-- Euclidean three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

section Bound

variable {τ k : ℝ}

/-- At `X = 1 / τ` the bound is `-k / τ`. -/
theorem hamiltonIveyBound_inv (hτ : τ ≠ 0) : hamiltonIveyBound τ k τ⁻¹ = -k / τ := by
  rw [hamiltonIveyBound, mul_inv_cancel₀ hτ, Real.log_one]
  ring

/-- At `X = e^k / τ` the bound vanishes. -/
theorem hamiltonIveyBound_exp (hτ : τ ≠ 0) : hamiltonIveyBound τ k (Real.exp k / τ) = 0 := by
  rw [hamiltonIveyBound, mul_div_cancel₀ _ hτ, Real.log_exp, sub_self, mul_zero]

/-- The bound grows faster than every multiple of `X`. -/
theorem tendsto_hamiltonIveyBound (hτ : 0 < τ) :
    Tendsto (fun X => hamiltonIveyBound τ k X / X) atTop atTop := by
  refine (tendsto_atTop_add_const_right _ (-k)
    (Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hτ))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with X hX
  rw [hamiltonIveyBound, mul_div_cancel_left₀ _ hX.ne']
  rfl

end Bound

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x)} {t : ℝ}

/-- Pinching at a time implies pinching at all earlier times. -/
theorem isPinched_of_le {s : ℝ} (hs : -1 < s) (hst : s ≤ t) (h : IsPinched g t) :
    IsPinched g s := fun x => by
  have h1 : 0 < 1 + s := by linarith
  have h2 : 1 + s ≤ 1 + t := by linarith
  obtain ⟨hR, hX⟩ := h x
  refine ⟨le_trans ?_ hR, fun u v huv hle => ?_⟩
  · rw [neg_div, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left three_pos.le h1 h2)
  · refine le_trans ?_ (hX u v huv ((one_div_le_one_div_of_le h1 h2).trans hle))
    have hpos := (one_div_pos.2 h1).trans_le hle
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.log_le_log (mul_pos h1 hpos)
      (mul_le_mul_of_nonneg_right h2 hpos.le)) _) hpos.le

/-- A metric of constant curvature `κ` is pinched exactly at the times with `κ (1 + t) ≥ -1/2`. -/
theorem isPinched_iff_of_constant [Nonempty M] {κ : ℝ} (hκ : HasConstantCurvature g κ)
    (ht : 0 ≤ t) : IsPinched g t ↔ -1 / 2 ≤ κ * (1 + t) := by
  have h1 : 0 < 1 + t := by linarith
  have hR (x : M) : Riemannian.scalarCurvature (chartMetric g.inner (chartAt E3 x))
      (chartAt E3 x x) = 6 * κ := by
    have := Riemannian.scalarCurvatureAt_of_hasConstantCurvature hκ x
    rw [Riemannian.scalarCurvatureAt] at this
    rw [this]
    norm_num
  refine ⟨fun h => ?_, fun h x => ?_⟩
  · obtain ⟨x⟩ := ‹Nonempty M›
    have := (h x).1
    rw [hR, div_le_iff₀ h1] at this
    linarith
  · rw [IsPinchedAt, hR, div_le_iff₀ h1]
    refine ⟨by linarith, fun u v huv hX => ?_⟩
    rw [hκ.at_chartAt x u v huv] at hX ⊢
    rw [div_le_iff₀ h1] at hX
    have he : -2 * κ = (1 + t)⁻¹ := eq_inv_of_mul_eq_one_left (by linarith)
    rw [he, hamiltonIveyBound_inv h1.ne', neg_div, div_eq_mul_inv, ← he]
    linarith

/-- A metric with sectional curvature at least `-1/2` is pinched at the time `0`. -/
theorem isPinched_zero (h : ∀ x : M, ∀ u v : E3, LinearIndependent ℝ ![u, v] →
      -1 / 2 ≤ sectionalCurvature (chartMetric g.inner (chartAt E3 x)) (chartAt E3 x x) u v) :
    IsPinched g 0 := by
  refine isPinched_iff.2 (_root_.Riemannian.HamiltonIvey.isPinched_zero fun x => ?_)
  have hm := _root_.Riemannian.isMetricOn_chartMetric g (chart_mem_atlas E3 x)
  have hy := (chartAt E3 x).map_source (mem_chart_source E3 x)
  refine (_root_.Riemannian.HamiltonIvey.forall_defectAt_iff g (chart_mem_atlas E3 x)
    (mem_chart_source E3 x) (P := fun a => a ≤ 1)).2 fun w hw => ?_
  have := (_root_.Riemannian.HamiltonIvey.forall_le_sectionalCurvature_iff hm hy).1 (h x) w hw
  linarith

/-- **The theorem of Hamilton and Ivey:** a Ricci flow of a closed three-manifold that is pinched at
a time `a ≥ 0` is pinched at every later time. -/
theorem isPinched_of_isRicciFlowOn [T2Space M] [CompactSpace M]
    {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x)} {a b : ℝ}
    (h0 : IsPinched (g a) a) (h : IsRicciFlowOn g (Icc a b)) (ha : 0 ≤ a) (ht : t ∈ Icc a b) :
    IsPinched (g t) t :=
  isPinched_iff.2 ((isPinched_iff.1 h0).of_isRicciFlowOn h ha ht)

end General

section Warped

variable {s t : ℝ}

/-- The metric `dr² + cosh² (s r) dμ² + cos² (s r) dλ²`. -/
private noncomputable abbrev metric (s : ℝ) : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  warpedMetric (fun r => Real.cosh (s * r)) fun r => Real.cos (s * r)

private theorem contDiff_cosh (s : ℝ) : ContDiff ℝ ∞ fun r => Real.cosh (s * r) :=
  Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)

private theorem contDiff_cos (s : ℝ) : ContDiff ℝ ∞ fun r => Real.cos (s * r) :=
  Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

private theorem deriv_cosh (s : ℝ) :
    deriv (fun r => Real.cosh (s * r)) = fun r => s * Real.sinh (s * r) := by
  funext r
  simpa [mul_comm] using (((hasDerivAt_id r).const_mul s).cosh).deriv

private theorem deriv_cos (s : ℝ) :
    deriv (fun r => Real.cos (s * r)) = fun r => -(s * Real.sin (s * r)) := by
  funext r
  simpa [mul_comm] using (((hasDerivAt_id r).const_mul s).cos).deriv

private theorem deriv_deriv_cosh (s : ℝ) : deriv (deriv fun r => Real.cosh (s * r)) 0 = s ^ 2 := by
  rw [deriv_cosh]
  simpa [sq] using ((((hasDerivAt_id (0 : ℝ)).const_mul s).sinh).const_mul s).deriv

private theorem deriv_deriv_cos (s : ℝ) : deriv (deriv fun r => Real.cos (s * r)) 0 = -s ^ 2 := by
  rw [deriv_cos]
  simpa [sq] using ((((hasDerivAt_id (0 : ℝ)).const_mul s).sin).const_mul s).neg.deriv

private theorem deriv_cosh_zero (s : ℝ) : deriv (fun r => Real.cosh (s * r)) 0 = 0 := by
  simp [deriv_cosh]

/-- The scalar curvature vanishes at `r = 0`. -/
theorem scalarCurvature_metric (s : ℝ) : Riemannian.scalarCurvature (metric s) 0 = 0 := by
  rw [scalarCurvature_warpedMetric ((contDiff_cosh s).of_le (by norm_cast)).contDiffAt
    ((contDiff_cos s).of_le (by norm_cast)).contDiffAt (by simp) (by simp)]
  simp [deriv_deriv_cosh, deriv_deriv_cos, deriv_cosh_zero]

/-- At `r = 0` the number `-2 K` of the planes is at most `2 s²`. -/
private theorem sectionalCurvature_metric_le (s : ℝ) {u v : E3}
    (huv : LinearIndependent ℝ ![u, v]) :
    -2 * sectionalCurvature (metric s) 0 u v ≤ 2 * s ^ 2 := by
  obtain ⟨α, β, γ, hα, hβ, hγ, h1, h⟩ := _root_.Riemannian.Warped.sectionalCurvature_convex (y := 0)
    ((contDiff_cosh s).of_le (by norm_cast)).contDiffAt
    ((contDiff_cos s).of_le (by norm_cast)).contDiffAt (by simp) (by simp) huv
  rw [h]
  simp [deriv_deriv_cosh, deriv_deriv_cos, deriv_cosh_zero]
  nlinarith [sq_nonneg s, mul_nonneg hβ (sq_nonneg s), mul_nonneg hγ (sq_nonneg s)]

/-- At `r = 0` the plane of `dr` and `dμ` has the sectional curvature `-s²`. -/
private theorem sectionalCurvature_metric (s : ℝ) : sectionalCurvature (metric s) 0
    (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) = -s ^ 2 := by
  have h := Riemannian.Warped.curvature_apply (y := 0)
    ((contDiff_cosh s).of_le (by norm_cast)).contDiffAt
    ((contDiff_cos s).of_le (by norm_cast)).contDiffAt (by simp) (by simp)
    (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 1 1)
  rw [sectionalCurvature, h]
  simp [_root_.Riemannian.warpedMetric_apply, deriv_deriv_cosh]

/-- At a point with the sectional curvatures `-s²`, `s²` and `0`, whose sum vanishes, the metric is
pinched exactly at the times with `2 s² (1 + t) ≤ e³`. -/
theorem isPinchedAt_metric_iff (ht : 0 ≤ t) :
    IsPinchedAt (metric s) t 0 ↔ 2 * s ^ 2 * (1 + t) ≤ Real.exp 3 := by
  have h1 : 0 < 1 + t := by linarith
  rw [IsPinchedAt, scalarCurvature_metric]
  refine ⟨fun h => ?_, fun h => ⟨div_nonpos_of_nonpos_of_nonneg (by norm_num) h1.le,
    fun u v huv hX => ?_⟩⟩
  · by_contra! hlt
    have hli : LinearIndependent ℝ ![(EuclideanSpace.single 0 1 : E3), EuclideanSpace.single 1 1] :=
      LinearIndependent.pair_iff.2 fun a b hab =>
        ⟨by simpa using congrArg (· 0) hab, by simpa using congrArg (· 1) hab⟩
    have hs : -2 * -s ^ 2 = 2 * s ^ 2 := by ring
    have hpos : 0 < 2 * s ^ 2 * (1 + t) := (Real.exp_pos 3).trans hlt
    have h2 := h.2 _ _ hli (by
      rw [sectionalCurvature_metric, div_le_iff₀ h1, hs]
      linarith [Real.one_le_exp (three_pos : (0 : ℝ) < 3).le])
    rw [sectionalCurvature_metric, hs, hamiltonIveyBound, mul_comm (1 + t)] at h2
    have h3 := (Real.lt_log_iff_exp_lt hpos).2 hlt
    exact absurd (mul_pos (pos_of_mul_pos_left hpos h1.le) (sub_pos.2 h3)) h2.not_gt
  · have hX0 := (one_div_pos.2 h1).trans_le hX
    have h2 := mul_le_mul_of_nonneg_left (sectionalCurvature_metric_le s huv) h1.le
    refine mul_nonpos_of_nonneg_of_nonpos hX0.le (sub_nonpos.2 ?_)
    exact (Real.log_le_iff_le_exp (mul_pos h1 hX0)).2 (by linarith)

/-- Pinching at one point does not suffice: the metric `dr² + e^{r²/4} (dμ² + dλ²)`, of scalar
curvature `-(1 + 3 r²/8)`, is pinched at the time `0` where `r = 0`, but not everywhere. -/
theorem exists_isPinchedAt_not_isPinched : ∃ m : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ, IsPinchedAt m 0 0 ∧
    ∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : E3 => TangentSpace (𝓡 3) x),
      (∀ x, g.inner x = m x) ∧ ¬ IsPinched g 0 := by
  obtain ⟨g, hg⟩ := _root_.Riemannian.Coord.exists_metric_inner_eq isMetricOn_expMetric
  refine ⟨expMetric, ⟨?_, fun u v huv hX => ?_⟩, g, hg, fun h => ?_⟩
  · rw [scalarCurvature_expMetric]
    norm_num
  · have h2 := (contDiff_exp_sq.of_le (m := 2) (by norm_cast)).contDiffAt (x := (0 : E3) 0)
    obtain ⟨α, β, γ, hα, hβ, hγ, h1, hK⟩ := _root_.Riemannian.Warped.sectionalCurvature_convex
      h2 h2 (Real.exp_ne_zero _) (Real.exp_ne_zero _) huv
    rw [hK, deriv_deriv_exp_sq, deriv_exp_sq] at hX
    norm_num at hX
    linarith
  · have h1 := (h (EuclideanSpace.single 0 4)).1
    rw [_root_.Riemannian.Coord.chartMetric_of_inner_eq hg (chart_mem_atlas _ _),
      scalarCurvature_expMetric, chartAt_self_eq] at h1
    norm_num at h1

end Warped

end Published3.RicciFlow.PinchingSanity

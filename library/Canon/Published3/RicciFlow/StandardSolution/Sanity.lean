/-
Tests for the standard solution.
-/
import Canon.Lemmas.Geometry.SpaceForm.Metric
import Canon.Lemmas.Links3.RicciFlow.CapTip
import Canon.Lemmas.Links3.RicciFlow.ShrinkingCylinder
import Canon.Lemmas.Links3.RicciFlow.StandardSolution
import Canon.Lemmas.Links3.RicciFlow.WarpedScalar
import Canon.Lemmas.Riemannian.ConstantCurvatureRicci
import Canon.Lemmas.Riemannian.Entropy.UpperBound
import Canon.Lemmas.Riemannian.PositiveRicci.ChartBounds
import Canon.Lemmas.Riemannian.RoundSphere
import Canon.Lemmas.Riemannian.ScaleMetric
import Canon.Lemmas.Riemannian.Surgery.Compactness.CompleteComparison
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.FarBound
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.Slice
import Canon.Published3.RicciFlow.StandardSolution

/-!
# Tests for the standard solution

* The shrinking cylinder is a Ricci flow that starts from the round cylinder. Its axis keeps its
  length, and its scalar curvature is `1 / (1 - t)`.
* The standard cap is a standard initial metric; Euclidean space and the multiples of a standard
  initial metric are none. A standard initial metric is complete, and in dimension three its scalar
  curvature is one far from the origin.
* The shrinking round sphere has bounded curvature on compact intervals of time, and a metric of
  unbounded curvature has not.
* On the line there is a standard solution for all times; in dimension three one of non-negative
  curvature ends by the time one. Euclidean space and the standard cap are no standard solutions
  when they do not move.
-/

namespace Published3.RicciFlow.StandardSolutionSanity

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Bundle Set
open _root_.Riemannian (HasConstantCurvature IsComplete IsMetricOn flatMetric homotheticFlow ricci
  scaleMetric sphereRoundMetric)
open _root_.Riemannian.StandardCap (capMetric)

/-- Euclidean three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

section Cylinder

variable {t : ℝ} {y : E3}

/-- The flow starts from the round cylinder. -/
theorem shrinkingCylinder_zero : shrinkingCylinder 0 = roundCylinder := by
  funext y
  simp [shrinkingCylinder]

/-- In the coordinates `(s, θ) ↦ e^{s/√2} θ` the metric is `ds²` plus `2 (1 - t)` times the metric
of the unit sphere. -/
theorem shrinkingCylinder_polar {θ w w' : E3} (hθ : ‖θ‖ = 1) (hw : ⟪θ, w⟫ = 0) (hw' : ⟪θ, w'⟫ = 0)
    {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    shrinkingCylinder t (r • θ) (a • (r / √2) • θ + r • w) (b • (r / √2) • θ + r • w') =
      a * b + 2 * (1 - t) * ⟪w, w'⟫ := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h0 : √2 ≠ 0 := Real.sqrt_ne_zero'.2 two_pos
  have hθ0 : r • θ ≠ 0 := smul_ne_zero hr.ne' (norm_ne_zero_iff.1 (by rw [hθ]; exact one_ne_zero))
  rw [shrinkingCylinder_apply t hθ0, norm_smul, hθ, mul_one, Real.norm_eq_abs, sq_abs]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hθ, hw', real_inner_comm θ w, hw]
  field_simp
  linear_combination (-(a * b)) * h2

/-- The shrinking cylinder is a Ricci flow. -/
theorem hasDerivAt_shrinkingCylinder (ht : t < 1) (hy : y ≠ 0) (u v : E3) :
    HasDerivAt (fun s => shrinkingCylinder s y u v) (-2 * ricci (shrinkingCylinder t) y u v) t := by
  rw [ricci_shrinkingCylinder ht hy]
  simp only [shrinkingCylinder_apply _ hy]
  refine ((((hasDerivAt_id' t).const_sub 1).mul_const _).add
    ((hasDerivAt_id' t).mul_const _)).const_mul _ |>.congr_deriv ?_
  ring

/-- Its scalar curvature at the time `t` is `1 / (1 - t)`. -/
theorem scalarCurvature_shrinkingCylinder_eq (ht : t < 1) (hy : y ≠ 0) :
    Riemannian.scalarCurvature (shrinkingCylinder t) y = 1 / (1 - t) :=
  scalarCurvature_shrinkingCylinder ht hy

end Cylinder

section Initial

variable {n : ℕ} {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : EuclideanSpace ℝ (Fin n) => TangentSpace (𝓡 n) x)}

/-- The standard cap is a standard initial metric. -/
theorem isStandardInitialMetric_cap (n : ℕ) : IsStandardInitialMetric (capMetric n) :=
  isStandardInitialMetric_capMetric n

/-- Far out the position vectors of a standard initial metric have the square length two. -/
theorem exists_inner_self_eq_two (h : IsStandardInitialMetric g) :
    ∃ r : ℝ, ∀ x, r ≤ ‖x‖ → g.inner x x x = 2 := by
  obtain ⟨r, hr⟩ := h.exists_inner_eq
  refine ⟨max r 1, fun x hx => ?_⟩
  have h0 : ‖x‖ ≠ 0 := (one_pos.trans_le ((le_max_right r 1).trans hx)).ne'
  rw [hr x ((le_max_left r 1).trans hx)]
  change 2 / ‖x‖ ^ 2 * ⟪x, x⟫ = 2
  rw [real_inner_self_eq_norm_sq]
  field_simp

/-- There are points of large norm. -/
private theorem exists_le_norm [NeZero n] (r : ℝ) : ∃ x : EuclideanSpace ℝ (Fin n), r ≤ ‖x‖ :=
  ⟨EuclideanSpace.single 0 r, by simpa using le_abs_self r⟩

/-- The scale is fixed: a multiple of a standard initial metric is not one. -/
theorem not_isStandardInitialMetric_scaleMetric [NeZero n] (h : IsStandardInitialMetric g) {c : ℝ}
    (hc : 0 < c) (h1 : c ≠ 1) : ¬ IsStandardInitialMetric (scaleMetric g c) := by
  intro h'
  obtain ⟨r, hr⟩ := exists_inner_self_eq_two h
  obtain ⟨r', hr'⟩ := exists_inner_self_eq_two h'
  obtain ⟨x, hx⟩ := exists_le_norm (n := n) (max r r')
  have h2 : c * g.inner x x x = 2 :=
    (_root_.Riemannian.scaleMetric_inner hc x x x).symm.trans (hr' x ((le_max_right r r').trans hx))
  rw [hr x ((le_max_left r r').trans hx)] at h2
  exact h1 (by linarith)

/-- Euclidean space is no standard initial metric. -/
theorem not_isStandardInitialMetric_flat [NeZero n] :
    ¬ IsStandardInitialMetric (flatMetric (EuclideanSpace ℝ (Fin n))) := by
  intro h
  obtain ⟨r, hr⟩ := exists_inner_self_eq_two h
  obtain ⟨x, hx⟩ := exists_le_norm (n := n) (max r 2)
  have h2 := hr x ((le_max_left r 2).trans hx)
  change ⟪x, x⟫ = 2 at h2
  rw [real_inner_self_eq_norm_sq] at h2
  nlinarith [(le_max_right r 2).trans hx]

/-- A standard initial metric in the coordinates of `ℝⁿ`. -/
private theorem isMetricOn_inner : IsMetricOn (E := EuclideanSpace ℝ (Fin n)) g.inner univ := by
  have h := _root_.Riemannian.isMetricOn_chartMetric g
    (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) (0 : EuclideanSpace ℝ (Fin n)))
  rwa [_root_.Riemannian.Coord.chartMetric_of_inner_eq (fun _ => rfl) (chart_mem_atlas _ _),
    chartAt_self_eq] at h

private theorem le_one_add_mul {a b p q s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s)
    (h1 : p ≤ a⁻¹ * s) (h2 : b * s ≤ q) : p ≤ (1 + a⁻¹ * b⁻¹) * q := by
  have h3 := mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ hb).2 h2) (inv_pos.2 ha).le
  have h4 := (mul_nonneg hb.le hs).trans h2
  linarith

/-- A standard initial metric is complete. -/
theorem isComplete_of_isStandardInitialMetric (h : IsStandardInitialMetric g) : IsComplete g := by
  obtain ⟨r, hr⟩ := h.exists_inner_eq
  obtain ⟨r', hr'⟩ := (isStandardInitialMetric_capMetric n).exists_inner_eq
  have hK := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (max r r')
  obtain ⟨a, ha, hga⟩ := _root_.Riemannian.Coord.exists_bounds_of_isMetricOn
    (isMetricOn_inner (g := g)) hK (subset_univ _)
  obtain ⟨b, hb, hgb⟩ := _root_.Riemannian.Coord.exists_bounds_of_isMetricOn
    (isMetricOn_inner (g := capMetric n)) hK (subset_univ _)
  have hc : √(1 + a⁻¹ * b⁻¹) ^ 2 = 1 + a⁻¹ * b⁻¹ := Real.sq_sqrt (by positivity)
  have key (x v : EuclideanSpace ℝ (Fin n)) :
      g.inner x v v ≤ (1 + a⁻¹ * b⁻¹) * (capMetric n).inner x v v ∧
        (capMetric n).inner x v v ≤ (1 + a⁻¹ * b⁻¹) * g.inner x v v := by
    rcases le_or_gt ‖x‖ (max r r') with hx | hx
    · have h1 := hga x (mem_closedBall_zero_iff.2 hx) v
      have h2 := hgb x (mem_closedBall_zero_iff.2 hx) v
      exact ⟨le_one_add_mul ha hb (sq_nonneg _) h1.2 h2.1,
        mul_comm b⁻¹ a⁻¹ ▸ le_one_add_mul hb ha (sq_nonneg _) h2.2 h1.1⟩
    · have h1 : g.inner x = (capMetric n).inner x :=
        (hr x ((le_max_left r r').trans hx.le)).trans (hr' x ((le_max_right r r').trans hx.le)).symm
      have h2 : 0 ≤ (capMetric n).inner x v v := by
        rw [hr' x ((le_max_right r r').trans hx.le)]
        exact mul_nonneg (by positivity) (real_inner_self_nonneg (x := v))
      rw [h1, and_self]
      exact le_mul_of_one_le_left h2 (by simp; positivity)
  exact _root_.Riemannian.IsComplete.of_inner_le _root_.Riemannian.StandardCap.isComplete_capMetric
    (c := √(1 + a⁻¹ * b⁻¹)) (by positivity) (fun x v => by rw [hc]; exact (key x v).1)
    fun x v => by rw [hc]; exact (key x v).2

private theorem scalarCurvature_congr {m m' : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {x : E3}
    (h : m =ᶠ[𝓝 x] m') : Riemannian.scalarCurvature m x = Riemannian.scalarCurvature m' x := by
  simp only [Riemannian.scalarCurvature, Riemannian.ricciEndomorphism, ricci, h.eq_of_nhds,
    _root_.Riemannian.LocalModels.curvature_congr h]

/-- The scalar curvature of a metric on `ℝⁿ` in its coordinates. -/
private theorem scalarCurvatureAt_eq
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : E3 => TangentSpace (𝓡 3) x)}
    {m : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} (h : ∀ x, g.inner x = m x) (x : E3) :
    Riemannian.scalarCurvatureAt g x = Riemannian.scalarCurvature m x := by
  rw [Riemannian.scalarCurvatureAt,
    _root_.Riemannian.Coord.chartMetric_of_inner_eq h (chart_mem_atlas _ _), chartAt_self_eq]
  rfl

/-- Far out in dimension three the scalar curvature of a standard initial metric is one. -/
theorem exists_scalarCurvatureAt_eq_one
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : E3 => TangentSpace (𝓡 3) x)}
    (h : IsStandardInitialMetric g) :
    ∃ r : ℝ, ∀ x, r < ‖x‖ → Riemannian.scalarCurvatureAt g x = 1 := by
  obtain ⟨r, hr⟩ := h.exists_inner_eq
  refine ⟨max 0 r, fun x hx => ?_⟩
  have h0 : x ≠ 0 := norm_pos_iff.1 ((le_max_left 0 r).trans_lt hx)
  have h1 := scalarCurvature_shrinkingCylinder one_pos h0
  rw [shrinkingCylinder_zero, sub_zero, div_one] at h1
  rw [scalarCurvatureAt_eq (fun _ => rfl), ← h1]
  refine scalarCurvature_congr ?_
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with z hz
  exact hr z ((le_max_right 0 r).trans (le_of_lt hz))

end Initial

section Bounded

/-- The shrinking round three-sphere has bounded curvature on the compact intervals of time before
it vanishes. -/
theorem hasBoundedCurvature_sphere :
    HasBoundedCurvature (homotheticFlow (sphereRoundMetric 3) 1) (Ico 0 (1 / 4)) := by
  intro J hJ hJc
  rcases J.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  obtain ⟨s, hs, hmax⟩ := hJc.exists_isMaxOn hne continuousOn_id
  have hpos (t : ℝ) (ht : t ∈ J) : 0 < 1 - 2 * (((3 : ℕ) : ℝ) - 1) * 1 * t := by
    have := (hJ ht).2
    norm_num
    linarith
  refine ⟨(1 - 2 * (((3 : ℕ) : ℝ) - 1) * 1 * s)⁻¹ * √12, fun t ht x => ?_⟩
  rw [homotheticFlow, _root_.Riemannian.curvatureNorm_scaleMetric (hpos t ht),
    (_root_.Riemannian.hasConstantCurvature_sphereRoundMetric 3).curvatureNorm_eq]
  have h1 : t ≤ s := hmax ht
  norm_num at hpos ⊢
  gcongr
  linarith [hpos s hs]

/-- A constant family of metrics with unbounded curvature does not have bounded curvature. -/
theorem exists_not_hasBoundedCurvature :
    ∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : E3 => TangentSpace (𝓡 3) x),
      ¬ HasBoundedCurvature (fun _ => g) (Ico 0 1) := by
  obtain ⟨g, hg⟩ := _root_.Riemannian.Coord.exists_metric_inner_eq isMetricOn_expMetric
  refine ⟨g, fun h => ?_⟩
  obtain ⟨C, hC⟩ := h {0} (by simp) isCompact_singleton
  have h1 : _root_.Riemannian.curvatureNorm g _ ≤ C := hC 0 rfl
    (EuclideanSpace.single 0 (3 * (|C| + 1)))
  have h2 := _root_.Riemannian.Global.abs_scal_le g (EuclideanSpace.single 0 (3 * (|C| + 1)))
  rw [scal_eq_scalarCurvatureAt, scalarCurvatureAt_eq hg, scalarCurvature_expMetric, abs_neg] at h2
  have h3 := (le_abs_self _).trans h2
  norm_num at h3
  nlinarith [le_abs_self C, sq_nonneg (|C| - 1)]

end Bounded

section Solution

/-- A flat metric that does not change is a Ricci flow. -/
private theorem isRicciFlowOn_const {n : ℕ}
    {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) => TangentSpace (𝓡 n) x)}
    (h : HasConstantCurvature g 0) {T : ℝ} (hT : 0 < T) :
    _root_.Riemannian.IsRicciFlowOn (fun _ => g) (Ico 0 T) := by
  have h1 := _root_.Riemannian.isRicciFlowOn_homotheticFlow h (I := Ico 0 T) ordConnected_Ico
    (nontrivial_of_mem_mem_ne (left_mem_Ico.2 hT)
      (⟨half_pos hT |>.le, half_lt_self hT⟩ : T / 2 ∈ Ico 0 T) (half_pos hT).ne) (by simp)
  rwa [show homotheticFlow g 0 = fun _ => g from funext fun t =>
    _root_.Riemannian.ContMDiffRiemannianMetric.ext_inner fun x v w =>
      (_root_.Riemannian.scaleMetric_inner (by simp) x v w).trans (by simp)] at h1

/-- In dimension one there is no curvature, and nothing moves. -/
theorem isStandardSolution_line {T : ℝ} (hT : 0 < T) :
    IsStandardSolution (fun _ => capMetric 1) T :=
  have h : HasConstantCurvature (capMetric 1) 0 := fun _ _ _ _ _ _ huv => absurd
    huv.fintype_card_le_finrank (by simp)
  { isRicciFlowOn := isRicciFlowOn_const h hT
    isStandardInitialMetric := isStandardInitialMetric_capMetric 1
    hasBoundedCurvature := fun _ _ _ => ⟨_, fun _ _ x => (h.curvatureNorm_eq x).le⟩ }

/-- Euclidean space does not move either, but it is no standard solution. -/
theorem not_isStandardSolution_flat {T : ℝ} :
    ¬ IsStandardSolution (fun _ => flatMetric E3) T :=
  fun h => not_isStandardInitialMetric_flat h.isStandardInitialMetric

/-- The standard cap is curved, so it moves. -/
theorem not_isStandardSolution_const {T : ℝ} : ¬ IsStandardSolution (fun _ => capMetric 3) T := by
  intro h
  obtain ⟨t, ht⟩ := h.isRicciFlowOn.nontrivial.nonempty
  have h1 := h.isRicciFlowOn.derivWithin_inner t ht 0 (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 0 1)
  rw [derivWithin_fun_const] at h1
  have h2 := ricciTensor_cap_zero (EuclideanSpace.single 0 1)
  have h3 := _root_.Riemannian.StandardCap.rate_pos 0
  simp at h1 h2
  linarith

/-- In dimension three a standard solution of non-negative curvature ends by the time one, when the
cylinder at its end vanishes. -/
theorem le_one_of_isStandardSolution
    {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : E3 => TangentSpace (𝓡 3) x)} {T : ℝ}
    (h : IsStandardSolution g T) (h0 : g 0 = capMetric 3)
    (hK : ∀ t ∈ Ico 0 T, ∀ x u v : E3,
      0 ≤ _root_.Riemannian.sectionalCurvature (g t).inner x u v) : T ≤ 1 :=
  (h.isStandardSolution h0 hK).le_one

end Solution

end Published3.RicciFlow.StandardSolutionSanity

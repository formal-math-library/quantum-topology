/-
Tests for necks.
-/
import Canon.Lemmas.Links3.RicciFlow.CapTip
import Canon.Lemmas.Links3.RicciFlow.Neck
import Canon.Lemmas.Links3.RicciFlow.ScalarCurvature
import Canon.Lemmas.Links3.Riemannian.ConstantScalarCurvature
import Canon.Lemmas.Riemannian.Surgery.Necks.NeckRicci
import Canon.Lemmas.Riemannian.Surgery.Necks.SurgeryCap
import Canon.Lemmas.Riemannian.RoundSphere
import Canon.Lemmas.Riemannian.Warped
import Canon.Published3.RicciFlow.Neck

/-!
# Tests for necks

* The round cylinder is the product of a line and a sphere of radius `√2`; homotheties are
  isometries of it, and in dimension three its scalar curvature is one. The standard neck is the
  part of it in which the coordinate of the line is less than `1/ε`.
* The end of the standard cap is cylindrical, so it contains necks of every quality, at curvature
  scale one and not two. Its tip is no centre of a good neck.
* A neck is one of every worse quality, and its scale is divided by the factor of the metric. It is
  an immersion, the scalar curvature on it is close to its scale, and one direction is nearly flat.
* Euclidean space has no centre of a good neck, and neither has a metric of positively pinched
  Ricci curvature such as that of the round sphere.
-/

namespace Published3.RicciFlow.NeckSanity

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Bundle Set

/-- Euclidean three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

section Cylinder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The values of the cylinder metric. -/
theorem roundCylinder_apply (y u v : E) : roundCylinder y u v = 2 / ‖y‖ ^ 2 * ⟪u, v⟫ := by
  simp [roundCylinder, innerSL_apply_apply ℝ]

/-- In the coordinates `(s, θ) ↦ e^{s/√2} θ` the metric is `ds²` plus twice the metric of the unit
sphere: `r/√2 θ` is the coordinate vector of `s` and `r w` that of the tangent vector `w` of the
unit sphere, at the point `r θ` with `r = e^{s/√2}`. -/
theorem roundCylinder_polar {θ w w' : E} (hθ : ‖θ‖ = 1) (hw : ⟪θ, w⟫ = 0) (hw' : ⟪θ, w'⟫ = 0)
    {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    roundCylinder (r • θ) (a • (r / √2) • θ + r • w) (b • (r / √2) • θ + r • w') =
      a * b + 2 * ⟪w, w'⟫ := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h0 : √2 ≠ 0 := Real.sqrt_ne_zero'.2 two_pos
  rw [roundCylinder_apply, norm_smul, hθ, mul_one, Real.norm_eq_abs, sq_abs]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hθ, hw', real_inner_comm θ w, hw]
  field_simp
  linear_combination (-(a * b)) * h2

/-- Homotheties are isometries of the cylinder. -/
theorem roundCylinder_smul {c : ℝ} (hc : c ≠ 0) (y u v : E) :
    roundCylinder (c • y) (c • u) (c • v) = roundCylinder y u v := by
  simp only [roundCylinder_apply, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, mul_pow, sq_abs]
  by_cases hy : ‖y‖ = 0
  · simp [hy]
  · field_simp

/-- In dimension three the scalar curvature of the cylinder is one. -/
theorem scalarCurvature_roundCylinder {y : E3} (hy : y ≠ 0) :
    Riemannian.scalarCurvature roundCylinder y = 1 := by
  have h := _root_.Riemannian.Surgery.scal_cylinder hy
  rwa [scal_eq_scalarCurvature _root_.Riemannian.Neck.isMetricOn_cylinder hy] at h

/-- The standard neck consists of the points at distance less than `1/ε` from the middle sphere:
the coordinate `s` of the line measures length by `roundCylinder_polar`. -/
theorem smul_mem_standardNeck_iff {ε : ℝ} {θ : E3} (hθ : ‖θ‖ = 1) (s : ℝ) :
    Real.exp (s / √2) • θ ∈ standardNeck ε ↔ |s| < 1 / ε := by
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have h0 : Real.exp (s / √2) • θ ≠ 0 := norm_ne_zero_iff.1 (by
    rw [norm_smul, hθ, mul_one, norm_ne_zero_iff]; exact Real.exp_ne_zero _)
  rw [standardNeck, Set.mem_ofPred_eq, and_iff_right h0, norm_smul, hθ, mul_one, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), Real.log_exp, abs_div, abs_of_pos h2, mul_div_cancel₀ _ h2.ne']

/-- Without a positive quality the standard neck is empty. -/
theorem standardNeck_eq_empty {ε : ℝ} (hε : ε ≤ 0) : standardNeck ε = ∅ :=
  eq_empty_of_forall_notMem fun y hy => absurd hy.2 (not_lt.2
    ((one_div_nonpos.2 hε).trans (by positivity)))

end Cylinder

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x)}
  {ε ε' Q : ℝ} {φ : E3 → M}

/-- A neck is one of every worse quality. -/
theorem isNeck_mono (h : IsNeck g ε Q φ) (hε : ε ≤ ε') : IsNeck g ε' Q φ := by
  have hsub := standardNeck_subset h.quality_pos hε
  exact ⟨h.quality_pos.trans_le hε, h.scale_pos, h.contMDiffOn.mono hsub, h.injOn.mono hsub,
    fun y hy k hk => (h.close y (hsub hy) k
      (hk.trans (one_div_le_one_div_of_le h.quality_pos hε))).trans hε⟩

/-- If the metric is multiplied by `c`, the scale of a neck is divided by `c`. -/
theorem isNeck_scaleMetric (h : IsNeck g ε Q φ) {c : ℝ} (hc : 0 < c) :
    IsNeck (_root_.Riemannian.scaleMetric g c) ε (Q / c) φ := by
  have hg (p : M) (v w : TangentSpace (𝓡 3) p) :
      Q / c * (_root_.Riemannian.scaleMetric g c).inner p v w = Q * g.inner p v w := by
    rw [_root_.Riemannian.scaleMetric_inner hc, ← mul_assoc, div_mul_cancel₀ _ hc.ne']
  have hf (z : E3) :
      (Q / c) • Riemannian.pullbackMetric (F := E3) (_root_.Riemannian.scaleMetric g c) φ z =
      Q • Riemannian.pullbackMetric g φ z :=
    ContinuousLinearMap.ext fun _ => ContinuousLinearMap.ext fun _ => hg _ _ _
  refine ⟨h.quality_pos, div_pos h.scale_pos hc, h.contMDiffOn, h.injOn, fun y hy k hk => ?_⟩
  simp only [hf]
  exact h.close y hy k hk

/-- A neck of quality less than two is an immersion. -/
theorem injective_mfderiv (h : IsNeck g ε Q φ) (hε : ε < 2) {y : E3} (hy : y ∈ standardNeck ε) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ y) := by
  let A : E3 →L[ℝ] E3 := mfderiv (𝓡 3) (𝓡 3) φ y
  refine (injective_iff_map_eq_zero A).2 fun u hu => by_contra fun h0 => ?_
  have hz : Riemannian.pullbackMetric g φ y u u = 0 := by
    let B : E3 →L[ℝ] E3 →L[ℝ] ℝ := g.inner (φ y)
    change B (A u) (A u) = 0
    rw [hu, map_zero]
  have h1 := h.abs_sub_le hy u u
  have hy0 : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.2 hy.1) 2
  have hu0 : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.2 h0) 2
  rw [hz, mul_zero, zero_sub, abs_neg, roundCylinder_apply, real_inner_self_eq_norm_sq,
    abs_of_nonneg (by positivity), mul_assoc, ← pow_two, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right hy0] at h1
  nlinarith

end General

section Curvature

universe u

/-- On a good neck the scalar curvature is close to the curvature scale. -/
theorem exists_scalarCurvature_close {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ > 0, ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x))
      {ε Q : ℝ} {φ : E3 → M}, IsNeck g ε Q φ → ε ≤ ε₀ → ∀ y ∈ standardNeck ε,
        |Riemannian.scalarCurvatureAt g (φ y) - Q| ≤ η * Q := by
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  obtain ⟨ε₀, h0, h⟩ := _root_.Riemannian.Surgery.exists_scal_near_neck.{u} hη
  refine ⟨ε₀ / √2, div_pos h0 h2, fun g ε Q φ hφ hε y hy => ?_⟩
  rw [← scal_eq_scalarCurvatureAt]
  exact h g hφ.surgery ((le_div_iff₀' h2).1 hε) y (standardNeck_eq_shell ▸ hy)

/-- A metric whose Ricci curvature is at least a fixed positive part of its scalar curvature has no
centre of a good neck: at the centre of a neck the direction of the axis is nearly flat. -/
theorem exists_not_isNeckCentre_of_pinched {c : ℝ} (hc : 0 < c) :
    ∃ ε₀ > 0, ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x)) (x : M),
      (∀ v : TangentSpace (𝓡 3) x, c * Riemannian.scalarCurvatureAt g x * g.inner x v v ≤
        _root_.Riemannian.ricciTensor g x v v) → ∀ ε ≤ ε₀, ¬ IsNeckCentre g ε x := by
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  obtain ⟨ε₀, h0, h⟩ := _root_.Riemannian.Surgery.exists_ricciTensor_lt_of_isNeckCentre.{u} hc
  refine ⟨ε₀ / √2, div_pos h0 h2, fun g x hx ε hε ⟨Q, φ, hφ, y, hy, hyx⟩ => ?_⟩
  obtain ⟨v, hv⟩ := h (g := g) (ε := √2 * ε) (y := x) ⟨Q, φ, hφ.surgery, y, hy, hyx⟩
    ((le_div_iff₀' h2).1 hε)
  rw [scal_eq_scalarCurvatureAt] at hv
  exact absurd (hx v) hv.not_ge

end Curvature

section Cap

open _root_.Riemannian.StandardCap (capMetric capCoord)

/-- The standard neck is moved into the end of the standard cap. -/
private theorem one_lt_norm {ε : ℝ} {y : E3} (hy : y ∈ standardNeck ε) :
    1 < ‖Real.exp (1 / ε) • y‖ := by
  have h1 : |Real.log ‖y‖| < 1 / ε :=
    (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_sqrt.2 one_le_two)).trans_lt hy.2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    ← Real.exp_log (norm_pos_iff.2 hy.1), ← Real.exp_add]
  exact Real.one_lt_exp_iff.2 (by linarith [(abs_lt.1 h1).1])

/-- The end of the standard cap contains necks of every quality, at curvature scale one. -/
theorem isNeck_cap {ε : ℝ} (hε : 0 < ε) :
    IsNeck (capMetric 3) ε 1 fun y : E3 => Real.exp (1 / ε) • y where
  quality_pos := hε
  scale_pos := one_pos
  contMDiffOn := (contDiff_id.const_smul (Real.exp (1 / ε))).contMDiff.contMDiffOn
  injOn := (smul_right_injective E3 (Real.exp_ne_zero _)).injOn
  close y hy k _ := by
    have h : (fun z => (1 : ℝ) • Riemannian.pullbackMetric (capMetric 3)
        (fun z : E3 => Real.exp (1 / ε) • z) z - roundCylinder z) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const (continuous_const_smul _).norm).mem_nhds
        (one_lt_norm hy)] with z hz
      rw [one_smul, pullbackMetric_cap (le_of_lt hz), roundCylinder_eq_cylinder, sub_self]
    rw [(h.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_fun_zero]
    simpa using hε.le

/-- The same piece is no good neck at curvature scale two. -/
theorem not_isNeck_cap_two {ε : ℝ} (hε : ε < 2) :
    ¬ IsNeck (capMetric 3) ε 2 fun y : E3 => Real.exp (1 / ε) • y := by
  intro h
  have h1 : (EuclideanSpace.single 0 1 : E3) ∈ standardNeck ε :=
    mem_standardNeck_of_norm_eq_one h.quality_pos (by simp)
  have h2 := h.abs_sub_le h1 (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
  rw [pullbackMetric_cap (one_lt_norm h1).le, ← roundCylinder_eq_cylinder,
    roundCylinder_apply] at h2
  norm_num at h2
  linarith

/-- Nothing is a neck at curvature scale zero. -/
theorem not_isNeck_cap_zero {ε : ℝ} (φ : E3 → E3) : ¬ IsNeck (capMetric 3) ε 0 φ :=
  fun h => lt_irrefl _ h.scale_pos

/-- The points of the cap at norm `e^{1/ε}` are centres of `ε`-necks. -/
theorem isNeckCentre_cap {ε : ℝ} (hε : 0 < ε) {x : E3} (hx : ‖x‖ = Real.exp (1 / ε)) :
    IsNeckCentre (capMetric 3) ε x :=
  ⟨1, _, isNeck_cap hε, (Real.exp (1 / ε))⁻¹ • x, by
    rw [norm_smul, hx, Real.norm_eq_abs, abs_of_pos (by positivity),
      inv_mul_cancel₀ (Real.exp_ne_zero _)], smul_inv_smul₀ (Real.exp_ne_zero _) x⟩

/-- The tip of the cap is no centre of a good neck. -/
theorem exists_not_isNeckCentre_tip :
    ∃ ε₀ > 0, ∀ ε ≤ ε₀, ¬ IsNeckCentre (capMetric 3) ε (0 : E3) :=
  exists_not_isNeckCentre_cap_zero

end Cap

section Flat

open _root_.Riemannian (flatMetric)

/-- The identity of Euclidean space is no neck of quality less than one, at any curvature scale. -/
theorem not_isNeck_flat {ε Q : ℝ} (hε : ε < 1) : ¬ IsNeck (flatMetric E3) ε Q id := by
  intro h
  have hp := h.quality_pos
  have hinv : 1 < 1 / ε := (one_lt_div hp).2 hε
  have h2 : √2 ≤ 2 := Real.sqrt_le_iff.2 ⟨zero_le_two, by norm_num⟩
  -- closeness at the point `e^c e₀`, on the vector `e₀`
  have key (c : ℝ) (hc : |c| ≤ 1 / 2) : |Q * Real.exp c ^ 2 - 2| ≤ ε := by
    have he := Real.exp_pos c
    have hn : ‖Real.exp c • (EuclideanSpace.single 0 1 : E3)‖ = Real.exp c := by
      simp [norm_smul]
    have h0 : Real.exp c • (EuclideanSpace.single 0 1 : E3) ∈ standardNeck ε :=
      ⟨by simp, by rw [hn, Real.log_exp]; nlinarith [abs_nonneg c]⟩
    have h3 := h.abs_sub_le h0 (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
    change |Q * (flatMetric E3).inner _ (mfderiv (𝓡 3) (𝓡 3) (id : E3 → E3) _ _)
      (mfderiv (𝓡 3) (𝓡 3) (id : E3 → E3) _ _) - _| ≤ _ at h3
    rw [mfderiv_id, roundCylinder_apply] at h3
    change |Q * ⟪(EuclideanSpace.single 0 1 : E3), EuclideanSpace.single 0 1⟫ - _| ≤ _ at h3
    rw [hn, real_inner_self_eq_norm_sq] at h3
    simp only [PiLp.norm_single, norm_one, one_pow, mul_one] at h3
    have h4 : Q * Real.exp c ^ 2 - 2 = (Q - 2 / Real.exp c ^ 2) * Real.exp c ^ 2 := by
      field_simp
    rw [h4, abs_mul, abs_of_pos (pow_pos he 2)]
    exact (le_div_iff₀ (pow_pos he 2)).1 h3
  have h3 := (abs_le.1 (key (1 / 2) (abs_of_pos one_half_pos).le)).2
  have h4 := (abs_le.1 (key (-(1 / 2)) (by rw [abs_neg, abs_of_pos one_half_pos]))).1
  rw [← Real.exp_nat_mul] at h3 h4
  norm_num at h3 h4
  have h5 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  nlinarith [h.scale_pos, Real.exp_pos (-1), Real.exp_one_gt_d9]

end Flat

section ConstantCurvature

universe u

/-- In constant curvature, as in Euclidean space or in the round sphere, no point is the centre of a
good neck. -/
theorem exists_not_isNeckCentre_of_constant :
    ∃ ε₀ > 0, ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x)) (κ : ℝ),
      _root_.Riemannian.HasConstantCurvature g κ → ∀ ε ≤ ε₀, ∀ x, ¬ IsNeckCentre g ε x := by
  obtain ⟨ε₀, h0, h⟩ := exists_not_isNeckCentre_of_pinched.{u} (show (0 : ℝ) < 1 / 3 by norm_num)
  refine ⟨ε₀, h0, fun g κ hg ε hε x => h g x (fun v => ?_) ε hε⟩
  have hR : Riemannian.scalarCurvatureAt g x = 6 * κ := by
    rw [Riemannian.scalarCurvatureAt_of_hasConstantCurvature hg]
    norm_num
  rw [hg.ricciTensor_eq, hR, show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num]
  exact le_of_eq (by ring)

/-- The round three-sphere has no centre of a good neck. -/
theorem exists_not_isNeckCentre_sphere :
    ∃ ε₀ > 0, ∀ ε ≤ ε₀, ∀ x, ¬ IsNeckCentre (_root_.Riemannian.sphereRoundMetric 3) ε x := by
  obtain ⟨ε₀, h0, h⟩ := exists_not_isNeckCentre_of_constant.{0}
  exact ⟨ε₀, h0, h _ 1 (_root_.Riemannian.hasConstantCurvature_sphereRoundMetric 3)⟩

end ConstantCurvature

end Published3.RicciFlow.NeckSanity

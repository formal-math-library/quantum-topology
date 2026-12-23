/-
Tests for quotients of the round cylinder.
-/
import Canon.Lemmas.Links3.RicciFlow.PuncturedSpace
import Canon.Lemmas.Links3.RicciFlow.ScalarCurvature
import Canon.Lemmas.Links3.Riemannian.ConstantScalarCurvature
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.YoungCap
import Canon.Lemmas.Riemannian.RoundSphere
import Canon.Published3.RicciFlow.CylinderQuotient

/-!
# Tests for quotients of the round cylinder

* The antipodal involution takes the point `(s, θ)` of the cylinder to `(-s, -θ)`. It has no fixed
  points.
* The round cylinder is its own quotient by the identity, of scalar curvature one and not two, and
  it is not the quotient by the antipodal involution. This quotient exists.
* A quotient has constant scalar curvature and a flat direction at each point. So no metric of
  constant curvature is one, and the round sphere is none.
-/

namespace Published3.RicciFlow.CylinderQuotientSanity

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Bundle Set

/-- Euclidean three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

section Antipode

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The antipodal involution in polar coordinates. -/
theorem cylinderAntipode_polar {θ : E} (hθ : ‖θ‖ = 1) (s : ℝ) :
    cylinderAntipode (Real.exp s • θ) = Real.exp (-s) • -θ := by
  rw [cylinderAntipode, norm_smul, hθ, mul_one, Real.norm_eq_abs, sq_abs, smul_smul, smul_neg,
    Real.exp_neg]
  congr 2
  field_simp

/-- The antipodal involution takes `2 e₀` to `-e₀ / 2`. -/
theorem cylinderAntipode_single :
    cylinderAntipode (EuclideanSpace.single 0 2 : EuclideanSpace ℝ (Fin 3)) =
      EuclideanSpace.single 0 (-1 / 2) := by
  ext i
  fin_cases i <;> norm_num [cylinderAntipode]

/-- The antipodal involution is one. -/
theorem cylinderAntipode_cylinderAntipode {y : E} (hy : y ≠ 0) :
    cylinderAntipode (cylinderAntipode y) = y := by
  have h : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  simp only [cylinderAntipode, norm_neg, norm_smul, norm_inv, norm_pow, norm_norm, smul_neg,
    neg_neg, smul_smul]
  convert one_smul ℝ y
  field_simp

/-- The antipodal involution has no fixed points. -/
theorem cylinderAntipode_ne {y : E} (hy : y ≠ 0) : cylinderAntipode y ≠ y := fun h => by
  have h0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  have h1 := congrArg (fun b : E => ⟪b, y⟫) h
  simp only [cylinderAntipode, inner_neg_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at h1
  rw [inv_mul_cancel₀ (by positivity)] at h1
  nlinarith

end Antipode

section Examples

/-- The round cylinder is the quotient of itself by the identity. -/
theorem isCylinderQuotient_id : IsCylinderQuotient puncturedMetric 1 id toPunctured where
  eq_iff x hx y hy := by
    rw [toPunctured_of_ne hx, toPunctured_of_ne hy, Subtype.ext_iff, id, or_self, eq_comm]
  pullback_eq y hy := by rw [one_smul, pullbackMetric_toPunctured hy]
  surjOn x _ := ⟨x, x.2, toPunctured_of_ne x.2⟩
  contMDiffOn _ hy := (contMDiffAt_toPunctured hy).contMDiffWithinAt

/-- The round cylinder whose metric is `c` times as large has the curvature scale `1 / c`. -/
theorem isCylinderQuotient_scaleMetric {c : ℝ} (hc : 0 < c) :
    IsCylinderQuotient (_root_.Riemannian.scaleMetric puncturedMetric c) c⁻¹ id toPunctured where
  eq_iff := isCylinderQuotient_id.eq_iff
  pullback_eq y hy := by
    rw [← pullbackMetric_toPunctured hy]
    ext u v
    change c⁻¹ * (_root_.Riemannian.scaleMetric puncturedMetric c).inner (toPunctured y)
      (mfderiv (𝓡 3) (𝓡 3) toPunctured y u) (mfderiv (𝓡 3) (𝓡 3) toPunctured y v) = _
    rw [_root_.Riemannian.scaleMetric_inner hc, inv_mul_cancel_left₀ hc.ne']
    rfl
  surjOn := isCylinderQuotient_id.surjOn
  contMDiffOn := isCylinderQuotient_id.contMDiffOn

/-- The curvature scale of the round cylinder is not two. -/
theorem not_isCylinderQuotient_two :
    ¬ IsCylinderQuotient puncturedMetric 2 id toPunctured := fun h => by
  have hy : (EuclideanSpace.single 0 1 : E3) ≠ 0 := by simp
  have h1 := h.pullback_eq _ hy
  rw [pullbackMetric_toPunctured hy] at h1
  have h2 := congrArg (fun b : E3 →L[ℝ] E3 →L[ℝ] ℝ =>
    b (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)) h1
  simp [roundCylinder, innerSL_apply_apply ℝ] at h2

/-- The round cylinder is not the quotient by the antipodal involution, in the same coordinates. -/
theorem not_isCylinderQuotient_antipode :
    ¬ IsCylinderQuotient puncturedMetric 1 cylinderAntipode toPunctured := fun h => by
  have hy : (EuclideanSpace.single 0 1 : E3) ≠ 0 := by simp
  have hy' : cylinderAntipode (EuclideanSpace.single 0 1 : E3) ≠ 0 := by simp [cylinderAntipode]
  have h1 := (h.eq_iff _ hy _ hy').2 (Or.inr rfl)
  rw [toPunctured_of_ne hy, toPunctured_of_ne hy'] at h1
  exact cylinderAntipode_ne hy (congrArg Subtype.val h1).symm

/-- The quotient of the round cylinder by the antipodal involution exists. -/
theorem exists_isCylinderQuotient_antipode : ∃ (M : Type) (_ : TopologicalSpace M)
    (_ : ChartedSpace E3 M) (_ : IsManifold (𝓡 3) ∞ M)
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x)) (φ : E3 → M),
    T2Space M ∧ IsCylinderQuotient g 1 cylinderAntipode φ := by
  obtain ⟨M, _, _, _, g, q, hM, hq, hd, hg, hfib⟩ := exists_antipodal_quotient
  refine ⟨M, _, _, ‹_›, g, q ∘ toPunctured, hM, fun x hx y hy => ?_, fun y hy => ?_, fun x _ => ?_,
    fun y hy => ((hd _).comp y (contMDiffAt_toPunctured hy)).contMDiffWithinAt⟩
  · rw [Function.comp_apply, Function.comp_apply, hfib, toPunctured_of_ne hx, toPunctured_of_ne hy,
      Subtype.ext_iff, Subtype.ext_iff]
    rfl
  · rw [one_smul, ← pullbackMetric_toPunctured hy]
    ext u v
    change g.inner (q (toPunctured y)) (mfderiv (𝓡 3) (𝓡 3) (q ∘ toPunctured) y u)
      (mfderiv (𝓡 3) (𝓡 3) (q ∘ toPunctured) y v) = _
    rw [mfderiv_comp y ((hd _).mdifferentiableAt (by simp))
      ((contMDiffAt_toPunctured hy).mdifferentiableAt (by simp))]
    exact hg _ _ _
  · obtain ⟨a, rfl⟩ := hq x
    exact ⟨a, a.2, congrArg q (toPunctured_of_ne a.2)⟩

end Examples

section General

open _root_.Riemannian (IsMetricOn HasConstantCurvature ricciTensor)
open _root_.Riemannian.Surgery (pullback)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : M => TangentSpace (𝓡 3) x)}
  {Q κ : ℝ} {σ : E3 → E3} {φ : E3 → M}

/-- The pullback of the metric at a point of the cylinder. -/
private theorem mul_inner (h : IsCylinderQuotient g Q σ φ) {y : E3} (hy : y ≠ 0) (u v : E3) :
    Q * g.inner (φ y) (mfderiv (𝓡 3) (𝓡 3) φ y u) (mfderiv (𝓡 3) (𝓡 3) φ y v) =
      2 / ‖y‖ ^ 2 * ⟪u, v⟫ := by
  have h1 : Q * g.inner (φ y) (mfderiv (𝓡 3) (𝓡 3) φ y u) (mfderiv (𝓡 3) (𝓡 3) φ y v) =
      roundCylinder y u v := congrArg (fun b : E3 →L[ℝ] E3 →L[ℝ] ℝ => b u v) (h.pullback_eq y hy)
  rw [h1]
  simp [roundCylinder, innerSL_apply_apply ℝ]

/-- The map from the cylinder is an immersion. -/
theorem injective_mfderiv (h : IsCylinderQuotient g Q σ φ) {y : E3} (hy : y ≠ 0) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ y) := by
  refine (injective_iff_map_eq_zero _).2 fun (u : E3) hu => ?_
  have h1 := mul_inner h hy u u
  have h2 : (0 : ℝ) < 2 / ‖y‖ ^ 2 := by positivity
  rw [hu, map_zero, mul_zero] at h1
  exact inner_self_eq_zero.1 ((mul_eq_zero.1 h1.symm).resolve_left h2.ne')

/-- The curvature scale is positive. -/
theorem scale_pos (h : IsCylinderQuotient g Q σ φ) : 0 < Q := by
  have hy : (EuclideanSpace.single 0 1 : E3) ≠ 0 := by simp
  have h1 := mul_inner h hy (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
  refine pos_of_mul_pos_left (h1.symm ▸ ?_) (g.pos _ _ fun h0 => hy
    (injective_mfderiv h hy (h0.trans (map_zero _).symm))).le
  simp

/-- The metric of a quotient in the coordinates of the cylinder. -/
private theorem isMetricOn_pullback (h : IsCylinderQuotient g Q σ φ) :
    IsMetricOn (pullback g φ) {0}ᶜ :=
  _root_.Riemannian.Surgery.isMetricOn_pullback_of_injective_mfderiv g isOpen_compl_singleton
    h.contMDiffOn fun _ hy => injective_mfderiv h hy

/-- The scalar curvature of a quotient of the round cylinder is the curvature scale. -/
theorem scalarCurvatureAt_eq (h : IsCylinderQuotient g Q σ φ) (x : M) :
    Riemannian.scalarCurvatureAt g x = Q := by
  obtain ⟨y, hy, rfl⟩ := h.surjOn (mem_univ x)
  have hQ := scale_pos h
  have hG := isMetricOn_pullback h
  have h1 := _root_.Riemannian.Surgery.scal_pullback_of_contMDiffOn g isOpen_compl_singleton
    h.contMDiffOn (fun _ hy => injective_mfderiv h hy) hy
  have h2 := hG.scal_const_smul hy hQ
  have h3 := _root_.Riemannian.Coord.scal_pullback (τ := id) (hG.smul hQ)
    _root_.Riemannian.Neck.isMetricOn_cylinder hy hy contDiffAt_id (by
      filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz u v
      rw [fderiv_id]
      exact congrArg (fun b : E3 →L[ℝ] E3 →L[ℝ] ℝ => b u v) (h.pullback_eq z hz))
  rw [id, _root_.Riemannian.Surgery.scal_cylinder hy, h2, h1, scal_eq_scalarCurvatureAt] at h3
  rwa [inv_mul_eq_div, div_eq_one_iff_eq hQ.ne'] at h3

/-- At each point of a quotient of the round cylinder the Ricci curvature vanishes in some
direction. So the curvature is not positive. -/
theorem exists_ricciTensor_eq_zero (h : IsCylinderQuotient g Q σ φ) (x : M) :
    ∃ v : TangentSpace (𝓡 3) x, v ≠ 0 ∧ ricciTensor g x v v = 0 := by
  obtain ⟨y, hy, rfl⟩ := h.surjOn (mem_univ x)
  have hQ := scale_pos h
  have hG := isMetricOn_pullback h
  refine ⟨mfderiv (𝓡 3) (𝓡 3) φ y y, fun h0 => hy
    (injective_mfderiv h hy (h0.trans (map_zero _).symm)), ?_⟩
  rw [← _root_.Riemannian.Surgery.ricci_pullback_of_contMDiffOn g isOpen_compl_singleton
    h.contMDiffOn (fun _ hy => injective_mfderiv h hy) hy,
    ← _root_.Riemannian.Neck.ricci_smul hG hQ hy,
    _root_.Riemannian.Neck.ricci_congr (hG.smul hQ) _root_.Riemannian.Neck.isMetricOn_cylinder hy hy
      (Filter.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hy) h.pullback_eq),
    _root_.Riemannian.Neck.ricci_cylinder hy, real_inner_self_eq_norm_sq]
  have h0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  field_simp
  ring

/-- Every point of the round cylinder is the centre of a neck of every quality. -/
theorem isNeckCentre (h : IsCylinderQuotient g Q id φ) {ε : ℝ} (hε : 0 < ε) (x : M) :
    IsNeckCentre g ε x := by
  obtain ⟨a, ha, rfl⟩ := h.surjOn (mem_univ x)
  have hc : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  have hne {y : E3} (hy : y ≠ 0) : ‖a‖ • y ≠ 0 := smul_ne_zero hc hy
  have hφ {y : E3} (hy : y ≠ 0) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ (‖a‖ • y) :=
    h.contMDiffOn.contMDiffAt (isOpen_compl_singleton.mem_nhds (hne hy))
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : E3 => ‖a‖ • y :=
    (contDiff_id.const_smul ‖a‖).contMDiff
  refine ⟨Q, φ ∘ fun y => ‖a‖ • y, ⟨hε, scale_pos h,
    fun y hy => ((hφ hy.1).comp y hs.contMDiffAt).contMDiffWithinAt, fun y hy z hz hyz => ?_,
    fun y hy k _ => ?_⟩, ‖a‖⁻¹ • a, by simp [norm_smul, hc], by simp [hc]⟩
  · have h1 := (h.eq_iff _ (hne hy.1) _ (hne hz.1)).1 hyz
    exact smul_right_injective E3 hc (or_self_iff.1 h1).symm
  · have h1 : (fun z => Q • Riemannian.pullbackMetric g (φ ∘ fun y => ‖a‖ • y) z -
        roundCylinder z) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hy.1] with z hz
      rw [sub_eq_zero]
      ext u v
      have hd : mfderiv (𝓡 3) (𝓡 3) (fun y : E3 => ‖a‖ • y) z =
          ‖a‖ • ContinuousLinearMap.id ℝ E3 := by
        rw [mfderiv_eq_fderiv]
        exact ((hasFDerivAt_id z).const_smul ‖a‖).fderiv
      change Q * g.inner (φ (‖a‖ • z)) (mfderiv (𝓡 3) (𝓡 3) (φ ∘ fun y => ‖a‖ • y) z u)
        (mfderiv (𝓡 3) (𝓡 3) (φ ∘ fun y => ‖a‖ • y) z v) = _
      rw [mfderiv_comp z ((hφ hz).mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp)), hd]
      refine (mul_inner h (hne hz) (‖a‖ • u) (‖a‖ • v)).trans ?_
      rw [norm_smul, norm_norm, real_inner_smul_left, real_inner_smul_right]
      simp [roundCylinder, innerSL_apply_apply ℝ]
      field_simp
    rw [(h1.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_fun_zero]
    simpa using hε.le

/-- A metric of constant curvature is no quotient of the round cylinder. -/
theorem not_isCylinderQuotient_of_constant (hg : HasConstantCurvature g κ) :
    ¬ IsCylinderQuotient g Q σ φ := fun h => by
  obtain ⟨v, hv, h1⟩ := exists_ricciTensor_eq_zero h (φ 0)
  have h2 := scalarCurvatureAt_eq h (φ 0)
  rw [hg.ricciTensor_eq] at h1
  rw [Riemannian.scalarCurvatureAt_of_hasConstantCurvature hg] at h2
  have h3 : κ = 0 := by simpa [(g.pos _ v hv).ne', sub_eq_zero] using h1
  have h4 := scale_pos h
  rw [← h2, h3] at h4
  simp at h4

/-- The round sphere is no quotient of the round cylinder. -/
theorem not_isCylinderQuotient_sphere (Q : ℝ) (σ : E3 → E3)
    (φ : E3 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬ IsCylinderQuotient (_root_.Riemannian.sphereRoundMetric 3) Q σ φ :=
  not_isCylinderQuotient_of_constant (_root_.Riemannian.hasConstantCurvature_sphereRoundMetric 3)

end General

end Published3.RicciFlow.CylinderQuotientSanity

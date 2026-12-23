/-
Tests of necks in Riemannian three-manifolds.
-/
import Canon.Lemmas.Published5.ExactNeck
import Canon.Lemmas.Published5.InjectiveChart
import Canon.Lemmas.Published5.RotationalCap
import Canon.Lemmas.Published5.VectorSpaceMetric
import Canon.Lemmas.Riemannian.ScaleMetric

/-!
# Tests for `Published5.RicciSurgery.IsNeck`
-/

namespace Published5.RicciSurgery

open scoped RealInnerProductSpace Topology ContDiff Manifold
open Filter Set Metric Riemannian
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

/-- For a curve `exp (z / √2) θ` on the cylinder, with `θ` on the unit sphere, the squared speed is
that of `dz² + 2 dθ²`. -/
theorem cylinder.polar {z : ℝ → ℝ} {θ : ℝ → EuclideanSpace ℝ (Fin 3)} {z' : ℝ}
    {θ' : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hz : HasDerivAt z z' t) (hθ : HasDerivAt θ θ' t)
    (h1 : ∀ t, ‖θ t‖ = 1) :
    let c := fun t => Real.exp (z t / √2) • θ t
    cylinder (c t) (deriv c t) (deriv c t) = z' ^ 2 + 2 * ‖θ'‖ ^ 2 := by
  intro c
  have hc : HasDerivAt c (Real.exp (z t / √2) • θ' + (Real.exp (z t / √2) * (z' / √2)) • θ t) t :=
    (hz.div_const _).exp.smul hθ
  have h0 : ⟪θ t, θ'⟫ = 0 := by
    have h2 : HasDerivAt (fun t => ⟪θ t, θ t⟫) 0 t := by
      simp only [real_inner_self_eq_norm_sq, h1]
      exact hasDerivAt_const _ _
    have := (hθ.inner ℝ hθ).unique h2
    rw [real_inner_comm] at this
    rw [real_inner_comm]
    linarith
  have hn : ‖c t‖ = Real.exp (z t / √2) := by
    rw [norm_smul, h1, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
  have happ (u : EuclideanSpace ℝ (Fin 3)) : cylinder (c t) u u = 2 / ‖c t‖ ^ 2 * ‖u‖ ^ 2 :=
    congrArg (2 / ‖c t‖ ^ 2 * ·) (real_inner_self_eq_norm_sq u)
  rw [hc.deriv, happ, hn, mul_smul, ← smul_add, norm_smul, mul_pow, norm_add_sq_real, norm_smul,
    real_inner_smul_right, real_inner_comm, h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    mul_pow, sq_abs, div_pow, Real.sq_sqrt zero_le_two]
  have := Real.exp_pos (z t / √2)
  field_simp
  ring

/-- The cylinder has scalar curvature one. -/
theorem cylinder.scal_eq_one {y : EuclideanSpace ℝ (Fin 3)} (hy : y ≠ 0) :
    Coord.scal cylinder y = 1 :=
  (scal_radialMetric_div two_pos hy).trans (div_self two_ne_zero)

/-- The cylinder is flat in the planes that contain the direction of the line. -/
theorem cylinder.sectionalCurvature_eq_zero {y : EuclideanSpace ℝ (Fin 3)} (hy : y ≠ 0)
    (v : EuclideanSpace ℝ (Fin 3)) : sectionalCurvature cylinder y y v = 0 := by
  have h : curvature cylinder y y v y = 0 := curvature_radialMetric_div two_pos hy v y
  rw [sectionalCurvature, h, map_zero, zero_apply, neg_zero, zero_div]

/-- The two-spheres in the cylinder have curvature `1 / 2`. -/
theorem cylinder.sectionalCurvature_eq_half {y u v : EuclideanSpace ℝ (Fin 3)} (hy : y ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (hyu : ⟪y, u⟫ = 0) (hyv : ⟪y, v⟫ = 0) (huv : ⟪u, v⟫ = 0) :
    sectionalCurvature cylinder y u v = 1 / 2 :=
  sectionalCurvature_radialMetric_div two_pos hy hu hv hyu hyv huv

/-- The shell of radius `neckRadius ε` is the part of the cylinder with heights between `-1 / ε` and
`1 / ε`. -/
theorem neckRadius.image2_exp {ε : ℝ} :
    image2 (fun (z : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) => Real.exp (z / √2) • θ)
      (Ioo (-ε⁻¹) ε⁻¹) (sphere 0 1) = ball 0 (neckRadius ε) \ closedBall 0 (neckRadius ε)⁻¹ := by
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  ext y
  simp only [mem_image2, mem_Ioo, mem_sphere_iff_norm, sub_zero, Set.mem_sdiff, mem_ball_zero_iff,
    mem_closedBall_zero_iff, not_le, neckRadius, ← Real.exp_neg]
  constructor
  · rintro ⟨z, hz, θ, hθ, rfl⟩
    rw [norm_smul, hθ, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_exp,
      Real.exp_lt_exp, div_lt_div_iff_of_pos_right h2, ← neg_div, div_lt_div_iff_of_pos_right h2]
    exact hz.symm
  · intro ⟨h, h'⟩
    have hy := (Real.exp_pos _).trans h'
    refine ⟨√2 * Real.log ‖y‖, ?_, ‖y‖⁻¹ • y, ?_, ?_⟩
    · rw [← Real.lt_log_iff_exp_lt hy, ← neg_div, div_lt_iff₀' h2] at h'
      rw [← Real.log_lt_iff_lt_exp hy, lt_div_iff₀' h2] at h
      exact ⟨h', h⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy.ne']
    · rw [mul_div_cancel_left₀ _ h2.ne', Real.exp_log hy, smul_inv_smul₀ hy.ne']

namespace IsNeck

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ε c : ℝ} {g : RiemannianMetric 3 M} {x : M}
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}

/-- Where the metric is `c` times the cylinder in some coordinates, its scalar curvature is
`1 / c`. -/
theorem scalarCurvature_of_eq_smul_cylinder (hc : 0 < c)
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (h0 : ∀ y ∈ e.target, y ≠ 0)
    (h : ∀ y ∈ e.target, chartMetric g.inner e y = c • cylinder y) (hx : x ∈ e.source) :
    scalarCurvature g x = c⁻¹ :=
  Published5.scalarCurvature_of_eq_smul_cylinder hc he h0 h hx

/-- Coordinates in which the metric is a multiple of the cylinder are a neck, and its centres are
the points of the middle sphere. -/
theorem iff_of_eq_smul_cylinder (hε : 0 < ε) (hc : 0 < c)
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (ht : e.target = ball 0 (neckRadius ε) \ closedBall 0 (neckRadius ε)⁻¹)
    (h : ∀ y ∈ e.target, chartMetric g.inner e y = c • cylinder y) :
    IsNeck ε g x e ↔ x ∈ e.source ∧ ‖e x‖ = 1 :=
  isNeck_iff_of_eq_smul_cylinder hε hc he ht h

/-- If a metric on three-space is the cylinder outside the unit ball, then all points far away are
centres of necks. -/
theorem exists_of_eq_cylinder {G : RiemannianMetric 3 (EuclideanSpace ℝ (Fin 3))}
    (hG : ∀ y : EuclideanSpace ℝ (Fin 3), 1 ≤ ‖y‖ → G.inner y = cylinder y) (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : neckRadius ε ≤ ‖x‖) : ∃ e, IsNeck ε G x e := by
  have h1 : 1 < neckRadius ε :=
    Real.one_lt_exp_iff.2 (div_pos (inv_pos.2 hε) (Real.sqrt_pos.2 two_pos))
  have h0 : 0 < neckRadius ε := one_pos.trans h1
  have hx0 : 0 < ‖x‖ := h0.trans_le hx
  let A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 ‖x‖ hx0.ne')
  have hA (y : EuclideanSpace ℝ (Fin 3)) : A y = ‖x‖ • y := rfl
  have hW : IsOpen (ball (0 : EuclideanSpace ℝ (Fin 3)) (neckRadius ε) \
      closedBall 0 (neckRadius ε)⁻¹) := isOpen_ball.sdiff isClosed_closedBall
  obtain ⟨e, he, ht, hs, hj, hej⟩ := exists_chart_of_injOn (j := A) hW
    (A.toDiffeomorph.isLocalDiffeomorph.isLocalDiffeomorphOn _) A.injective.injOn
  have hx1 : ‖‖x‖⁻¹ • x‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
  have hxW : ‖x‖⁻¹ • x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (neckRadius ε) \
      closedBall 0 (neckRadius ε)⁻¹ := by
    rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, hx1, not_le]
    exact ⟨h1, inv_lt_one_of_one_lt₀ h1⟩
  have hAx : A (‖x‖⁻¹ • x) = x := by rw [hA, smul_inv_smul₀ hx0.ne']
  refine ⟨e, (iff_of_eq_smul_cylinder hε one_pos he ht fun y hy => ?_).2 ⟨?_, ?_⟩⟩
  · have hy1 : 1 ≤ ‖A y‖ := by
      rw [ht, Set.mem_sdiff, mem_closedBall_zero_iff, not_le] at hy
      rw [hA, norm_smul, norm_norm]
      calc 1 = neckRadius ε * (neckRadius ε)⁻¹ := (mul_inv_cancel₀ h0.ne').symm
        _ ≤ _ := by gcongr; exact hy.2.le
    have hd : mfderiv (𝓡 3) (𝓡 3) A y =
        (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) := by
      rw [mfderiv_eq_fderiv]
      exact A.fderiv
    ext u v
    rw [one_smul]
    change G.inner (e.symm y) (mfderiv (𝓡 3) (𝓡 3) e.symm y u) (mfderiv (𝓡 3) (𝓡 3) e.symm y v) = _
    rw [hj, hd]
    refine (congrArg (fun B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ =>
      B (A u) (A v)) (hG _ hy1)).trans ?_
    change 2 / ‖A y‖ ^ 2 * ⟪A u, A v⟫ = 2 / ‖y‖ ^ 2 * ⟪u, v⟫
    rw [hA, hA, hA, norm_smul, norm_norm, real_inner_smul_left, real_inner_smul_right]
    field_simp
  · rw [hs]
    exact ⟨_, hxW, hAx⟩
  · have := hej _ hxW
    rw [← hx1, ← this]
    exact congrArg (fun y => ‖e y‖) hAx.symm

/-- There are necks of every length. -/
theorem exists_isNeck (hε : 0 < ε) :
    ∃ (G : RiemannianMetric 3 (EuclideanSpace ℝ (Fin 3))) (x : EuclideanSpace ℝ (Fin 3))
      (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))),
        IsNeck ε G x e := by
  obtain ⟨G, hG⟩ := exists_metric_eq_div (E := EuclideanSpace ℝ (Fin 3)) two_pos one_pos
  obtain ⟨x, hx⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 3)) (Real.exp_pos (ε⁻¹ / √2)).le
  exact ⟨G, x, exists_of_eq_cylinder (fun y hy => hG y (one_le_pow₀ hy)) hε hx.ge⟩

/-- The notion does not change when the metric is multiplied by a constant. -/
theorem scaleMetric_iff (hc : 0 < c) : IsNeck ε (scaleMetric g c) x e ↔ IsNeck ε g x e := by
  have hR : scalarCurvature (scaleMetric g c) x = c⁻¹ * scalarCurvature g x :=
    (sum_inv_gram_mul_ricciTensor _ x).trans ((Global.scal_scaleMetric hc x).trans
      (congrArg _ (sum_inv_gram_mul_ricciTensor g x).symm))
  have hm :
    (fun y => scalarCurvature (scaleMetric g c) x • chartMetric (scaleMetric g c).inner e y) =
      fun y => scalarCurvature g x • chartMetric g.inner e y := funext fun y => by
    rw [hR, chartMetric_scaleMetric hc, smul_smul, mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]
  constructor
  · intro h
    have h1 := h.scalarCurvature_pos
    have h2 := h.isCloseOn
    rw [hR] at h1
    rw [hm] at h2
    exact ⟨h.mem_maximalAtlas, h.target_eq, h.mem_source, h.norm_eq_one,
      pos_of_mul_pos_right h1 (inv_pos.2 hc).le, h2⟩
  · intro h
    exact ⟨h.mem_maximalAtlas, h.target_eq, h.mem_source, h.norm_eq_one,
      hR ▸ mul_pos (inv_pos.2 hc) h.scalarCurvature_pos, hm ▸ h.isCloseOn⟩

/-- A neck has a point for every point `θ` of the two-sphere and every height between `-1 / ε` and
`1 / ε`. -/
theorem exists_apply_eq (h : IsNeck ε g x e) {θ : EuclideanSpace ℝ (Fin 3)} (hθ : ‖θ‖ = 1) {z : ℝ}
    (hz : |z| < ε⁻¹) : ∃ p ∈ e.source, e p = Real.exp (z / √2) • θ := by
  have hy : Real.exp (z / √2) • θ ∈ e.target := by
    rw [h.target_eq, ← neckRadius.image2_exp]
    exact mem_image2_of_mem (abs_lt.1 hz) (mem_sphere_zero_iff_norm.2 hθ)
  exact ⟨e.symm _, e.map_target hy, e.right_inv hy⟩

/-- The coordinates of a neck have no degenerate points: the metric in them is positive. -/
theorem chartMetric_pos (h : IsNeck ε g x e) {y u : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ e.target)
    (hu : u ≠ 0) : 0 < chartMetric g.inner e y u u := by
  have hmd : e.symm.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨(contMDiffOn_symm_of_mem_maximalAtlas h.mem_maximalAtlas).mdifferentiableOn (by simp),
      (contMDiffOn_of_mem_maximalAtlas h.mem_maximalAtlas).mdifferentiableOn (by simp)⟩
  exact g.pos _ _ fun h0 => hu (hmd.mfderiv_injective hy (h0.trans (map_zero _).symm))

/-- The metric on a neck is bounded above and below by multiples of that of the cylinder. -/
theorem abs_sub_le (h : IsNeck ε g x e) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ e.target) (u : EuclideanSpace ℝ (Fin 3)) :
    |scalarCurvature g x * chartMetric g.inner e y u u - cylinder y u u| ≤ ε * cylinder y u u := by
  have h0 : ∀ y ∈ e.target, 0 < ‖y‖ ^ 2 := fun y hy => by
    rw [h.target_eq, Set.mem_sdiff, mem_closedBall_zero_iff, not_le] at hy
    exact pow_pos ((inv_pos.2 (Real.exp_pos _)).trans hy.2) 2
  have hm : IsMetricOn cylinder e.target := isMetricOn_radialMetric e.open_target
    (fun y hy => contDiffAt_const.div contDiffAt_id (h0 y hy).ne')
      fun y hy => div_pos two_pos (h0 y hy)
  have h1 : 0 ≤ cylinder y u u :=
    mul_nonneg (div_pos two_pos (h0 y hy)).le (real_inner_self_nonneg (x := u))
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg h.isCloseOn.1.le h1)
  rw [mul_pow, pow_two (cylinder y u u)]
  exact sq_sub_le_of_isCloseOn hm h.isCloseOn hy u u

/-- A metric of constant sectional curvature at most zero has no necks. -/
theorem not_of_hasConstantCurvature {κ : ℝ} (h : HasConstantCurvature g κ) (hκ : κ ≤ 0) :
    ¬ IsNeck ε g x e := fun hn => by
  have h1 := hn.scalarCurvature_pos
  rw [scalarCurvature, (sum_inv_gram_mul_ricciTensor g x).trans (scal_of_hasConstantCurvature h x)]
    at h1
  norm_num at h1
  linarith

end IsNeck

end Published5.RicciSurgery

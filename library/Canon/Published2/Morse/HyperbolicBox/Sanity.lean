import Canon.Manifold.FlowBox
import Canon.Published2.Morse.HyperbolicBox
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Tests for hyperbolic boxes

The flow boxes of index two in four-manifolds are the hyperbolic boxes with two complex coordinates.
The linear flow itself has boxes of every radius, the identity flow has none. The centre of a box is
fixed by the flow, and the points with `y = 0` flow to it.
-/

namespace Published2.HyperbolicBoxSanity

open Set Filter Metric Published2.Morse
open scoped Manifold ContDiff Topology

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ V H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {φ : ℝ → M → M} {a r : ℝ} {c : E × F → M}

/-- The flow boxes at the saddles of index two of a four-manifold are the hyperbolic boxes of radius
two and rate two with two complex coordinates. -/
theorem isFlowBox_iff {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    {φ : ℝ → M → M} {c : ℂ × ℂ → M} :
    Manifold.IsFlowBox φ c ↔ IsHyperbolicBox (𝓡 4) φ 2 2 c :=
  ⟨fun h => ⟨h.injOn, h.isLocalDiffeomorphAt, h.flow_eq⟩,
    fun h => ⟨h.injOn, h.isLocalDiffeomorphAt, h.flow_eq⟩⟩

/-- The linear flow has hyperbolic boxes of every radius. -/
theorem isHyperbolicBox_id {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (a r : ℝ) :
    IsHyperbolicBox 𝓘(ℝ, E × F)
      (fun t p => (Real.exp (-a * t) • p.1, Real.exp (a * t) • p.2)) a r (id : E × F → E × F) :=
  ⟨injOn_id _, fun _ _ => (Diffeomorph.refl _ _ _).isLocalDiffeomorph _, fun _ _ _ _ _ => rfl⟩

/-- The centre of a hyperbolic box is fixed by the flow. -/
theorem flow_centre (hr : 0 < r) (h : IsHyperbolicBox I φ a r c) (t : ℝ) : φ t (c 0) = c 0 := by
  have h0 : ((0 : E), (0 : F)) ∈ ball (0 : E × F) r := mem_ball_self hr
  simpa [Prod.mk_zero_zero] using h.flow_eq 0 0 t h0 (by simpa using h0)

/-- The points of a hyperbolic box with `y = 0` flow to its centre. -/
theorem tendsto_centre (ha : 0 < a) (h : IsHyperbolicBox I φ a r c) {x : E} (hx : ‖x‖ < r) :
    Tendsto (fun t => φ t (c (x, 0))) atTop (𝓝 (c 0)) := by
  have hr : 0 < r := (norm_nonneg x).trans_lt hx
  have hc : ContinuousAt c 0 :=
    (h.isLocalDiffeomorphAt 0 (mem_ball_self hr)).contMDiffAt.continuousAt
  have h₁ : Tendsto (fun t : ℝ => (Real.exp (-a * t) • x, (0 : F))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 ha))).smul_const x
    rw [zero_smul] at this
    exact this.prodMk_nhds tendsto_const_nhds
  refine (hc.tendsto.comp h₁).congr' ((eventually_ge_atTop 0).mono fun t ht => ?_)
  have h₂ : ‖Real.exp (-a * t) • x‖ < r := by
    rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
    refine (mul_le_of_le_one_left (norm_nonneg x) (Real.exp_le_one_iff.2 ?_)).trans_lt hx
    nlinarith
  have := h.flow_eq x 0 t (by simpa [Prod.norm_def, hr] using hx)
    (by simpa [Prod.norm_def, hr] using h₂)
  simpa using this.symm

/-- The identity flow has no hyperbolic box of positive rate with a contracting direction. -/
theorem not_isHyperbolicBox_id_flow [Nontrivial E] (ha : 0 < a) (hr : 0 < r) :
    ¬ IsHyperbolicBox I (fun _ p => p) a r c := fun h => by
  obtain ⟨x, hx⟩ := exists_norm_eq E (half_pos hr).le
  have he : Real.exp (-a) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 ha)
  have h₁ : (x, (0 : F)) ∈ ball (0 : E × F) r := by simp [Prod.norm_def, hx, hr]
  have h₂ : (Real.exp (-a) • x, (0 : F)) ∈ ball (0 : E × F) r := by
    have : Real.exp (-a) * (r / 2) < r := by nlinarith [Real.exp_pos (-a)]
    simpa [Prod.norm_def, norm_smul, hx, hr] using this
  have h₃ := h.injOn h₁ h₂ (by simpa using h.flow_eq x 0 1 h₁ (by simpa using h₂))
  have h₄ := congrArg (fun p => ‖p.1‖) h₃
  beta_reduce at h₄
  rw [norm_smul, Real.norm_eq_abs, Real.abs_exp, hx] at h₄
  nlinarith

/-- The identity flow of the plane has no hyperbolic box of rate one. -/
theorem not_isHyperbolicBox_plane (c : ℝ × ℝ → ℝ × ℝ) :
    ¬ IsHyperbolicBox 𝓘(ℝ, ℝ × ℝ) (fun _ p => p) 1 1 c :=
  not_isHyperbolicBox_id_flow one_pos one_pos

/-- The cubes `(x³, y³)` of the coordinates of the plane turn the linear flow of rate one into that
of rate three, but they are no hyperbolic box: they are no local diffeomorphism at the origin. -/
theorem not_isHyperbolicBox_cube : ¬ IsHyperbolicBox 𝓘(ℝ, ℝ × ℝ)
    (fun t p => (Real.exp (-3 * t) * p.1, Real.exp (3 * t) * p.2)) 1 1
      (fun p : ℝ × ℝ => ((p.1 ^ 3, p.2 ^ 3) : ℝ × ℝ)) := fun h => by
  have hl := h.isLocalDiffeomorphAt 0 (mem_ball_self one_pos)
  have h₁ : HasDerivAt (fun s : ℝ => ((s ^ 3, 0 ^ 3) : ℝ × ℝ)) (0, 0) 0 :=
    ((hasDerivAt_pow 3 (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) ((0 : ℝ) ^ 3))).congr_deriv
      (by simp)
  have h₂ : HasDerivAt (fun s : ℝ => ((s, 0) : ℝ × ℝ)) (1, 0) 0 :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have hd : HasFDerivAt (fun p : ℝ × ℝ => ((p.1 ^ 3, p.2 ^ 3) : ℝ × ℝ)) _ (0, 0) :=
    (hl.contMDiffAt.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have h₃ := h₁.unique (hd.comp_hasDerivAt (f := fun s : ℝ => ((s, 0) : ℝ × ℝ)) (0 : ℝ) h₂)
  have h₄ := (hl.mfderivToContinuousLinearEquiv (by simp)).injective (a₁ := ((1, 0) : ℝ × ℝ))
    (a₂ := 0) (by
      rw [map_zero]
      exact (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L (1, 0)) mfderiv_eq_fderiv).trans h₃.symm)
  exact one_ne_zero (congrArg Prod.fst h₄)

end Published2.HyperbolicBoxSanity

import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Squash
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.GraphModels
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.PlanarComponent
import Canon.Other.Proofs.Lemmas.Skein.LineKink.Splice
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPiece
import Mathlib.Topology.Order.IntermediateValue

/-!
# Balls of a graph model as charts of the open thickening

Space is brought radially into a ball about a point, leaving a smaller ball fixed. So the closed
ball of radius `29/10` about a point near the centre of a ball of a graph model carries a chart of
the open thickening.
-/

noncomputable section

open Set Function Metric Bundle
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Canon.Skein

open GraphSplitting (squashTo contDiff_squashTo squashTo_eq_self squashTo_zero abs_squashTo_lt
  deriv_squashTo_pos)
open LineKink (Space framed)

/-- Space squashed radially into a ball: the identity up to radius `a`, below `a + 3 δ` beyond. -/
def radialSquash (a δ : ℝ) (q : Space) : Space :=
  (squashTo a δ ‖q‖ / ‖q‖) • q

variable {a δ : ℝ}

/-- The squash is the identity on the inner ball. -/
theorem radialSquash_of_le (hδ : 0 < δ) {q : Space} (h : ‖q‖ ≤ a) : radialSquash a δ q = q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [radialSquash]
  · rw [radialSquash, squashTo_eq_self hδ (by rwa [abs_norm]),
      div_self (norm_ne_zero_iff.2 hq), one_smul]

/-- The squashed distance from the origin. -/
theorem norm_radialSquash (ha : 0 ≤ a) (hδ : 0 < δ) (q : Space) :
    ‖radialSquash a δ q‖ = squashTo a δ ‖q‖ := by
  have h0 : 0 ≤ squashTo a δ ‖q‖ := by
    rw [← squashTo_zero ha hδ]
    exact (strictMono_of_deriv_pos (deriv_squashTo_pos hδ)).monotone (norm_nonneg q)
  rcases eq_or_ne q 0 with rfl | hq
  · simp [radialSquash, squashTo_zero ha hδ]
  · rw [radialSquash, norm_smul, norm_div, norm_norm, Real.norm_of_nonneg h0,
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hq)]

/-- The squash is smooth. -/
theorem contDiff_radialSquash (ha : 0 < a) (hδ : 0 < δ) : ContDiff ℝ ∞ (radialSquash a δ) := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  rcases eq_or_ne q 0 with rfl | hq
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : Space) ha] with y hy
    exact radialSquash_of_le hδ (mem_ball_zero_iff.1 hy).le
  · have hn : ContDiffAt ℝ ∞ (fun y : Space => ‖y‖) q := contDiffAt_norm ℝ hq
    exact ((contDiff_squashTo.contDiffAt.comp q hn).div hn (norm_ne_zero_iff.2 hq)).smul
      contDiffAt_id

/-- The squash is injective. -/
theorem injective_radialSquash (ha : 0 < a) (hδ : 0 < δ) : Injective (radialSquash a δ) := by
  intro p q h
  have hn : ‖p‖ = ‖q‖ := GraphSplitting.squashTo_injective hδ
    (by rw [← norm_radialSquash ha.le hδ, ← norm_radialSquash ha.le hδ, h])
  rcases eq_or_ne q 0 with rfl | hq
  · simpa using hn
  · have hf : squashTo a δ ‖q‖ / ‖q‖ ≠ 0 := div_ne_zero
      (fun h0 => hq (norm_eq_zero.1 (GraphSplitting.squashTo_injective hδ
        (h0.trans (squashTo_zero ha.le hδ).symm)))) (norm_ne_zero_iff.2 hq)
    exact smul_right_injective _ hf (by simpa [radialSquash, hn] using h)

/-- The squash has injective derivatives. -/
theorem injective_fderiv_radialSquash (ha : 0 < a) (hδ : 0 < δ) (q : Space) :
    Injective (fderiv ℝ (radialSquash a δ) q) := by
  rcases lt_or_ge ‖q‖ a with hq | hq
  · have he : radialSquash a δ =ᶠ[𝓝 q] id := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hq)] with y hy
      exact radialSquash_of_le hδ (mem_ball_zero_iff.1 hy).le
    rw [he.fderiv_eq, fderiv_id]
    exact injective_id
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hr : 0 < ‖q‖ := ha.trans_le hq
  have hq0 : q ≠ 0 := norm_pos_iff.1 hr
  set F := fun r => squashTo a δ r / r
  have hN : HasFDerivAt (fun y : Space => ‖y‖) (fderiv ℝ (fun y : Space => ‖y‖) q) q :=
    ((contDiffAt_norm ℝ hq0).differentiableAt (n := ∞) (by simp)).hasFDerivAt
  have hσ : DifferentiableAt ℝ (squashTo a δ) ‖q‖ :=
    contDiff_squashTo.differentiable (by simp) _
  have hF : HasDerivAt F ((deriv (squashTo a δ) ‖q‖ * ‖q‖ - squashTo a δ ‖q‖ * 1) / ‖q‖ ^ 2)
      ‖q‖ := hσ.hasDerivAt.div (hasDerivAt_id _) hr.ne'
  have hd : HasFDerivAt (radialSquash a δ) (F ‖q‖ • ContinuousLinearMap.id ℝ Space +
      (((deriv (squashTo a δ) ‖q‖ * ‖q‖ - squashTo a δ ‖q‖ * 1) / ‖q‖ ^ 2) •
        fderiv ℝ (fun y : Space => ‖y‖) q).smulRight q) q :=
    (hF.comp_hasFDerivAt q hN).smul (hasFDerivAt_id q)
  have hNv : fderiv ℝ (fun y : Space => ‖y‖) q v = ⟪q, v⟫ / ‖q‖ := by
    have hsq : HasFDerivAt (fun y : Space => ‖y‖ ^ 2) (2 • innerSL ℝ q) q :=
      (hasStrictFDerivAt_norm_sq q).hasFDerivAt
    have := congrArg (· v) (hsq.unique (hN.pow 2))
    simp at this
    rw [eq_div_iff hr.ne']
    linarith
  rw [hd.fderiv] at hv
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, hNv] at hv
  have hi := congrArg (fun y => ⟪q, y⟫) hv
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    inner_zero_right] at hi
  have h1 : deriv (squashTo a δ) ‖q‖ * ⟪q, v⟫ = 0 := by
    rw [← hi]
    simp only [F]
    field_simp
    ring
  have hqv : ⟪q, v⟫ = 0 := (mul_eq_zero.1 h1).resolve_left (deriv_squashTo_pos hδ _).ne'
  rw [hqv, zero_div, mul_zero, zero_smul, add_zero] at hv
  refine (smul_eq_zero.1 hv).resolve_left (div_ne_zero ?_ hr.ne')
  exact fun h0 => hr.ne' (GraphSplitting.squashTo_injective hδ
    (h0.trans (squashTo_zero ha.le hδ).symm))

/-- The squash keeps the orientation. -/
theorem det_fderiv_radialSquash_pos (ha : 0 < a) (hδ : 0 < δ) (q : Space) :
    0 < Matrix.det (Matrix.of fun i j => fderiv ℝ (radialSquash a δ) q
      (EuclideanSpace.single j 1) i) := by
  set G := fun y => Matrix.det (Matrix.of fun i j =>
    fderiv ℝ (radialSquash a δ) y (EuclideanSpace.single j 1) i) with hG
  have hc : Continuous G := by
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    exact (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp
      (((contDiff_radialSquash ha hδ).continuous_fderiv (by simp)).clm_apply continuous_const)
  have hne : ∀ y, G y ≠ 0 := fun y => by
    have e : G y = LinearMap.det (fderiv ℝ (radialSquash a δ) y).toLinearMap := by
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
      refine congrArg Matrix.det ?_
      ext i j
      simp [LinearMap.toMatrix_apply]
    rw [e]
    intro h
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.bot_lt_ker_of_det_eq_zero h).ne'
    exact hv0 (injective_fderiv_radialSquash ha hδ y (by simpa using hv))
  have h0 : G 0 = 1 := by
    have he : radialSquash a δ =ᶠ[𝓝 0] id := by
      filter_upwards [ball_mem_nhds (0 : Space) ha] with y hy
      exact radialSquash_of_le hδ (mem_ball_zero_iff.1 hy).le
    simp [hG, he.fderiv_eq, Matrix.det_fin_three]
  by_contra h
  obtain ⟨y, hy⟩ : (0 : ℝ) ∈ range G :=
    mem_range_of_exists_le_of_exists_ge hc ⟨q, not_lt.1 h⟩ ⟨0, by rw [h0]; norm_num⟩
  exact hne y hy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} (Γ : GraphModel o)

/-- A ball of a graph model gives a chart of the open thickening that is the same near a point
near its centre. -/
theorem GraphModel.exists_ballChart (v : Γ.Vertex) {z : Space} (hz : ‖z‖ ≤ 1 / 32) :
    ∃ β : Space → Γ.regionOpens, IsPositiveEmbedding (o.restrict Γ.regionOpens) β ∧
      (∀ q ∈ closedBall z (29 / 10), (β q : M) = Γ.ball v q) ∧
      ∀ q ∈ Metric.ball z (29 / 10), ∀ u : Space, tangentMap I I (Subtype.val : Γ.regionOpens → M)
        (framed I β (q, u)) = framed I (Γ.ball v) (q, u) := by
  set g : Space → Space := fun q => z + radialSquash (29 / 10) (1 / 60) (q - z) with hg
  have ha : (0 : ℝ) < 29 / 10 := by norm_num
  have hδ : (0 : ℝ) < 1 / 60 := by norm_num
  have hgs : ContDiff ℝ ∞ g :=
    contDiff_const.add ((contDiff_radialSquash ha hδ).comp (contDiff_id.sub contDiff_const))
  have hgd : ∀ q, fderiv ℝ g q = fderiv ℝ (radialSquash (29 / 10) (1 / 60)) (q - z) := fun q => by
    rw [hg, fderiv_const_add, fderiv_comp_sub]
  have hψ : IsPositiveEmbedding o (Γ.ball v ∘ g) :=
    (Γ.isPositiveEmbedding_ball v).comp_of_det_pos hgs
      (fun p q h => sub_left_injective (injective_radialSquash ha hδ (add_left_cancel h)))
      fun q => by rw [hgd]; exact det_fderiv_radialSquash_pos ha hδ _
  have hmem : ∀ q, Γ.ball v (g q) ∈ Γ.regionOpens := fun q => by
    refine .inl (mem_iUnion.2 ⟨v, g q, ?_, rfl⟩)
    rw [mem_ball_zero_iff]
    have h1 := (le_abs_self _).trans_lt (abs_squashTo_lt ha.le hδ ‖q - z‖)
    rw [← norm_radialSquash ha.le hδ] at h1
    linarith [norm_add_le z (radialSquash (29 / 10) (1 / 60) (q - z))]
  set β : Space → Γ.regionOpens := fun q => ⟨Γ.ball v (g q), hmem q⟩
  have hsm : ContMDiff (𝓡 3) I ∞ β := (ContMDiff.subtypeVal_comp_iff _ β).1 hψ.2.1
  have hgid : ∀ q ∈ closedBall z (29 / 10), g q = q := fun q hq => by
    simp only [hg, radialSquash_of_le hδ (mem_closedBall_iff_norm.1 hq), add_sub_cancel]
  refine ⟨β, hψ.of_comp (f := (Subtype.val : Γ.regionOpens → M)) hsm contMDiff_subtype_val
    Subtype.val_injective (o.isOrientationPreserving_restrict _),
    fun q hq => congrArg (Γ.ball v) (hgid q hq), fun q hq u => ?_⟩
  have he : (Subtype.val : Γ.regionOpens → M) ∘ β =ᶠ[𝓝 q] Γ.ball v := by
    filter_upwards [isOpen_ball.mem_nhds hq] with y hy
    exact congrArg (Γ.ball v) (hgid y (ball_subset_closedBall hy))
  rw [framed, ← tangentMap_comp_at _ (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
    (hsm.mdifferentiableAt (by simp)), framed, tangentMap, tangentMap]
  exact TotalSpace.ext he.self_of_nhds (heq_of_eq (DFunLike.congr_fun he.mfderiv_eq _))

end Canon.Skein

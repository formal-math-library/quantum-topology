/-
The two generators of a diagram of the solid torus with four longitudinal sutures.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Sutured.GeneratorSpinc
import Canon.Sutured.Models.FourSutures.Diagram

/-!
# The two crossings of the diagram

The core is made of the two zeros and of two trajectories from one to the other, through the points
`i` and `-i`.  So these two points are crossings of the diagram, and each is a generator.

## Main results

* `Sutured.FourSutures.isMIntegralCurve_coreCurve`: the two trajectories.
* `Sutured.FourSutures.exists_generator`: the two generators.
-/

open scoped Manifold ContDiff Topology
open Module Set Filter Manifold Manifold3

noncomputable section

namespace Sutured.FourSutures

/-- Euclidean space of dimension three. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Euclidean space of dimension two. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The angle at the time `t` of the trajectory through the point `σ i` of the core. -/
def angleAt (σ t : ℝ) : ℝ := σ * (2 * Real.arctan (Real.exp (-t)))

theorem hasDerivAt_angleAt {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (t : ℝ) :
    HasDerivAt (angleAt σ) (-Real.sin (angleAt σ t)) t := by
  have h := (((hasDerivAt_neg t).exp.arctan).const_mul 2).const_mul σ
  refine h.congr_deriv ?_
  have hs : Real.sin (angleAt σ t) = σ * Real.sin (2 * Real.arctan (Real.exp (-t))) := by
    rcases hσ with rfl | rfl <;> simp [angleAt]
  have hp : 0 < 1 + Real.exp (-t) ^ 2 := by positivity
  rw [hs, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hq := Real.sq_sqrt hp.le
  field_simp
  rw [hq]

theorem angleAt_zero (σ : ℝ) : angleAt σ 0 = σ * (Real.pi / 2) := by
  rw [angleAt, neg_zero, Real.exp_zero, Real.arctan_one]
  ring

theorem tendsto_angleAt_atTop (σ : ℝ) : Tendsto (angleAt σ) atTop (𝓝 0) := by
  have h := (((Real.continuous_arctan.tendsto 0).comp
    (Real.tendsto_exp_neg_atTop_nhds_zero)).const_mul 2).const_mul σ
  rw [Real.arctan_zero, mul_zero, mul_zero] at h
  exact h

theorem tendsto_angleAt_atBot (σ : ℝ) : Tendsto (angleAt σ) atBot (𝓝 (σ * Real.pi)) := by
  have h := (((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
    (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop)).const_mul 2).const_mul σ
  rw [show σ * Real.pi = σ * (2 * (Real.pi / 2)) by ring]
  exact h

/-- The trajectory through the point `σ i` of the core. -/
def coreCurve (σ t : ℝ) : SolidTorus := SolidTorus.core (Circle.exp (angleAt σ t))

theorem isMIntegralCurve_coreCurve {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    IsMIntegralCurve (coreCurve σ) field := by
  intro t
  have ha := hasDerivAt_angleAt hσ t
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (coreCurve σ) t :=
    ((SolidTorus.contMDiff_core.comp contMDiff_circleExp).mdifferentiableAt (by simp)
      (x := angleAt σ t)).comp t ha.differentiableAt.mdifferentiableAt
  have h1 := (hasDerivWithinAt_pair hc.hasMFDerivAt.hasMFDerivWithinAt (s := univ)).hasDerivAt
    univ_mem
  have h2 : HasDerivAt (fun r => pair (coreCurve σ r)) (velocity (pair (coreCurve σ t))) t := by
    have he : HasDerivAt (fun r => Complex.exp (angleAt σ r * Complex.I))
        (Complex.exp (angleAt σ t * Complex.I) *
          (((-Real.sin (angleAt σ t) : ℝ) : ℂ) * Complex.I)) t :=
      (ha.ofReal_comp.mul_const Complex.I).cexp
    have hp : (fun r => pair (coreCurve σ r)) = fun r =>
        (Complex.exp (angleAt σ r * Complex.I), (0 : E2)) :=
      funext fun r => Prod.ext (Circle.coe_exp _) rfl
    rw [hp]
    refine (he.prodMk (hasDerivAt_const t (0 : E2))).congr_deriv ?_
    rw [show pair (coreCurve σ t) = _ from congrFun hp t]
    refine Prod.ext ?_ (by ext i; fin_cases i <;> simp [velocity])
    simp [velocity, sqNorm, fade_of_le, Complex.exp_ofReal_mul_I_im]
    ring
  have h3 := h1.unique h2
  rw [← mvfderiv_pair_field] at h3
  have h4 := eq_zero_of_mvfderiv_pair (p := coreCurve σ t)
    (v := (show E3 from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (coreCurve σ) t (1 : ℝ)) -
      (show E3 from field (coreCurve σ t)))
    ((map_sub (mvfderiv (𝓡∂ 3) pair (coreCurve σ t)) _ _).trans (sub_eq_zero.2 h3))
  have h5 : (show ℝ →L[ℝ] E3 from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (coreCurve σ) t) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (show E3 from field (coreCurve σ t)) := by
    refine ContinuousLinearMap.ext_ring ?_
    exact (sub_eq_zero.1 h4).trans (one_smul ℝ _).symm
  exact (show HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (coreCurve σ) t
    ((1 : ℝ →L[ℝ] ℝ).smulRight (field (coreCurve σ t))) from h5 ▸ hc.hasMFDerivAt)

theorem tendsto_coreCurve_atTop (σ : ℝ) : Tendsto (coreCurve σ) atTop (𝓝 highZero) := by
  have h := (SolidTorus.contMDiff_core.continuous.comp Circle.exp.continuous).tendsto 0 |>.comp
    (tendsto_angleAt_atTop σ)
  rw [Function.comp_apply, Circle.exp_zero] at h
  exact h

theorem tendsto_coreCurve_atBot {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Tendsto (coreCurve σ) atBot (𝓝 lowZero) := by
  have h := (SolidTorus.contMDiff_core.continuous.comp Circle.exp.continuous).tendsto _ |>.comp
    (tendsto_angleAt_atBot σ)
  have he : Circle.exp (σ * Real.pi) = Circle.exp Real.pi := by
    rcases hσ with rfl | rfl
    · rw [one_mul]
    · refine Circle.ext ?_
      rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_pi_mul_I]
      push_cast
      rw [neg_one_mul, neg_mul, Complex.exp_neg_pi_mul_I]
  rw [Function.comp_apply, he] at h
  exact h

/-- The point `σ i` of the core is a generator of the diagram. -/
theorem exists_generator {D : BalancedDiagram sutures} (hw : D.field = field)
    (hf : D.height = height) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ (x : D.Generator) (p : Fin D.size → D.Surface),
      SymmetricProductSpace.mk p = (x : D.SymProduct) ∧ ∀ k, D.inclusion (p k) = coreCurve σ 0 := by
  obtain ⟨ha, hb⟩ := D.range_zeros isGradientLike_field hw hf
  have hq : coreCurve σ 0 ∈ range D.inclusion := by
    rw [D.range_inclusion, hf]
    refine ⟨SolidTorus.core_mem_interior _, (height_eq_zero_iff _).2 ?_⟩
    have h : pair (coreCurve σ 0) = (((Circle.exp (σ * (Real.pi / 2)) : Circle) : ℂ), 0) := by
      rw [coreCurve, angleAt_zero]
      rfl
    rw [h, lifted_core, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    rcases hσ with rfl | rfl <;> simp
  obtain ⟨y, hy⟩ := hq
  have hl : ∀ i, y ∈ range (D.lower i) := fun i => by
    obtain ⟨_, hz⟩ := ha.subset ⟨i, rfl⟩
    have h : D.inclusion y ∈ D.inclusion '' range (D.lower i) := by
      rw [D.range_lower, ← hz, hw]
      exact ⟨⟨y, rfl⟩, coreCurve σ, (isMIntegralCurve_coreCurve hσ).isMIntegralCurveOn _, hy.symm,
        tendsto_coreCurve_atBot hσ⟩
    obtain ⟨y', hy', h⟩ := h
    exact D.isEmbedding.injective h ▸ hy'
  have hu : ∀ j, y ∈ range (D.upper j) := fun j => by
    obtain ⟨_, hz⟩ := hb.subset ⟨j, rfl⟩
    have h : D.inclusion y ∈ D.inclusion '' range (D.upper j) := by
      rw [D.range_upper, ← hz, hw]
      exact ⟨⟨y, rfl⟩, coreCurve σ, (isMIntegralCurve_coreCurve hσ).isMIntegralCurveOn _, hy.symm,
        tendsto_coreCurve_atTop σ⟩
    obtain ⟨y', hy', h⟩ := h
    exact D.isEmbedding.injective h ▸ hy'
  exact ⟨⟨SymmetricProductSpace.mk fun _ => y, ⟨fun _ => y, hl, rfl⟩, ⟨fun _ => y, hu, rfl⟩⟩,
    fun _ => y, rfl, fun _ => hy⟩

end Sutured.FourSutures

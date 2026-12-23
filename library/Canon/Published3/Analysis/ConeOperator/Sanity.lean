import Canon.Published3.Analysis.ConeOperator
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tests for the cone operator

* The homotopy formula `d(Iω) + I(dω) = ω` for every continuously differentiable form, and with it
  the Poincaré lemma and the case of forms of top degree, such as `g • det` on `ℝ⁴`.
* Values: a constant form `ω` goes to its contraction with the position vector, divided by the
  degree; a multiple `g • ω` of it to the contraction times a mean of `g` along the ray; the
  differential of a function `f` to `f - f(0)`.
-/

noncomputable section

namespace Published3.ConeOperatorSanity

section Ray

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (C : V →L[ℝ] E →L[ℝ] W) (n : ℕ)
  {ω : E → V}

/-- The derivative of `tⁿ C(ω(t x))(x)` with respect to `x`. -/
def rayDeriv (ω : E → V) (x : E) (t : ℝ) : E →L[ℝ] W :=
  t ^ n • (C (ω (t • x)) + t • (C.comp (fderiv ℝ ω (t • x))).flip x)

theorem hasFDerivAt_ray (hω : ContDiff ℝ 1 ω) (x : E) (t : ℝ) :
    HasFDerivAt (fun y => t ^ n • C (ω (t • y)) y) (rayDeriv C n ω x t) x := by
  have h1 : HasFDerivAt (fun y : E => t • y) (t • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).const_smul t
  have h2 : HasFDerivAt ω (fderiv ℝ ω (t • x)) (t • x) :=
    (hω.differentiable one_ne_zero (t • x)).hasFDerivAt
  have h3 := ((C.hasFDerivAt.comp x (h2.comp x h1)).clm_apply (hasFDerivAt_id x)).const_smul (t ^ n)
  refine h3.congr_fderiv ?_
  ext v
  simp [rayDeriv, add_comm]

theorem continuous_rayDeriv (hω : ContDiff ℝ 1 ω) :
    Continuous fun p : E × ℝ => rayDeriv C n ω p.1 p.2 := by
  have h1 : Continuous (fderiv ℝ ω) := hω.continuous_fderiv one_ne_zero
  have h3 : Continuous fun p : E × ℝ => p.2 • p.1 := continuous_snd.smul continuous_fst
  have h5 : Continuous fun p : E × ℝ => C.comp (fderiv ℝ ω (p.2 • p.1)) :=
    continuous_const.clm_comp (h1.comp h3)
  have h6 : Continuous fun p : E × ℝ => (C.comp (fderiv ℝ ω (p.2 • p.1))).flip p.1 :=
    ((ContinuousLinearMap.flipₗᵢ ℝ E E W).continuous.comp h5).clm_apply continuous_fst
  exact (continuous_snd.pow n).smul
    ((C.continuous.comp (hω.continuous.comp h3)).add (continuous_snd.smul h6))

/-- Differentiation under the integral over a ray. -/
theorem hasFDerivAt_integral_ray (hω : ContDiff ℝ 1 ω) (x : E) :
    HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, t ^ n • C (ω (t • y)) y)
      (∫ t in (0 : ℝ)..1, rayDeriv C n ω x t) x := by
  have hcont := continuous_rayDeriv C n hω
  have hx : Continuous fun t : ℝ => rayDeriv C n ω x t :=
    hcont.comp (continuous_const.prodMk continuous_id)
  -- near `x` the derivative is bounded, uniformly in `t`
  have hnear : ∀ᶠ y in nhds x, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖rayDeriv C n ω y t‖ ≤ ‖rayDeriv C n ω x t‖ + 1 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have h1 : Continuous fun z : E × ℝ => ‖rayDeriv C n ω x z.2‖ + 1 :=
      ((hx.comp continuous_snd).norm).add continuous_const
    have h2 : Continuous fun z : E × ℝ => ‖rayDeriv C n ω z.1 z.2‖ := hcont.norm
    have h3 : ‖rayDeriv C n ω x t‖ < ‖rayDeriv C n ω x t‖ + 1 := lt_add_one _
    filter_upwards [(h2.tendsto (x, t)).eventually_lt (h1.tendsto (x, t)) h3] with z hz
    exact hz.le
  have hF : ∀ y, Continuous fun t : ℝ => t ^ n • C (ω (t • y)) y := fun y => by
    have : Continuous fun t : ℝ => C (ω (t • y)) :=
      C.continuous.comp (hω.continuous.comp (continuous_id.smul continuous_const))
    exact (continuous_id.pow n).smul (this.clm_apply continuous_const)
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := {y | ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖rayDeriv C n ω y t‖ ≤ ‖rayDeriv C n ω x t‖ + 1})
    (F' := fun y t => rayDeriv C n ω y t) (bound := fun t => ‖rayDeriv C n ω x t‖ + 1) hnear
    (.of_forall fun y => (hF y).aestronglyMeasurable) ((hF x).intervalIntegrable 0 1)
    hx.aestronglyMeasurable (.of_forall fun t ht y hy => hy t ?_)
    ((hx.norm.add continuous_const).intervalIntegrable 0 1)
    (.of_forall fun t _ y _ => hasFDerivAt_ray C n hω y t)
  rw [Set.uIoc_of_le zero_le_one] at ht
  exact ⟨ht.1.le, ht.2⟩

end Ray

section Cone

open ContinuousAlternatingMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {n : ℕ}

variable (E F n) in
/-- Contraction of forms with vectors, as a continuous linear map. -/
def contract : (E [⋀^Fin (n + 1)]→L[ℝ] F) →L[ℝ] E →L[ℝ] E [⋀^Fin n]→L[ℝ] F :=
  curryLeftLI.toContinuousLinearMap

/-- Contraction with a vector and antisymmetrisation of a derivative. -/
theorem alternatize_flip (D : E →L[ℝ] E [⋀^Fin (n + 1)]→L[ℝ] F) (x : E) :
    alternatizeUncurryFin (((contract E F n).comp D).flip x) +
      (alternatizeUncurryFin D).curryLeft x = D x := by
  ext v
  rw [ContinuousAlternatingMap.add_apply, curryLeft_apply_apply, alternatizeUncurryFin_apply,
    alternatizeUncurryFin_apply, Fin.sum_univ_succ (n := n + 1)]
  have h : ∀ i : Fin (n + 1), i.succ.removeNth (Matrix.vecCons x v : Fin (n + 2) → E) =
      Matrix.vecCons x (i.removeNth v) := fun i => funext fun k => by
    refine Fin.cases ?_ (fun k => ?_) k <;> simp [Fin.removeNth]
  have h0 : (0 : Fin (n + 2)).removeNth (Matrix.vecCons x v : Fin (n + 2) → E) = v := rfl
  simp [contract, h, h0, pow_succ]

/-- The homotopy formula `d(Iω) + I(dω) = ω` for the cone operator `I`. -/
theorem extDeriv_coneOperator_add [CompleteSpace F] {ω : E → E [⋀^Fin (n + 1)]→L[ℝ] F}
    (hω : ContDiff ℝ 1 ω) (x : E) :
    extDeriv (coneOperator ω) x + coneOperator (extDeriv ω) x = ω x := by
  have h1 : HasFDerivAt (coneOperator ω)
      (∫ t in (0 : ℝ)..1, rayDeriv (contract E F n) n ω x t) x :=
    hasFDerivAt_integral_ray (contract E F n) n hω x
  have hc : Continuous fun t : ℝ => rayDeriv (contract E F n) n ω x t :=
    (continuous_rayDeriv (contract E F n) n hω).comp (continuous_const.prodMk continuous_id)
  have hray : Continuous fun t : ℝ => t • x := continuous_id.smul continuous_const
  have hD : Continuous fun t : ℝ => fderiv ℝ ω (t • x) :=
    (hω.continuous_fderiv one_ne_zero).comp hray
  -- the integrand of `d(Iω)`
  have h2 : extDeriv (coneOperator ω) x =
      ∫ t in (0 : ℝ)..1, alternatizeUncurryFin (rayDeriv (contract E F n) n ω x t) := by
    rw [extDeriv, h1.fderiv]
    have h := hc.intervalIntegrable (μ := MeasureTheory.volume) 0 1
    exact ((alternatizeUncurryFinCLM ℝ E F).intervalIntegral_comp_comm h).symm
  -- the integrand of `I(dω)`
  have h3 : Continuous fun t : ℝ => t ^ (n + 1) • (extDeriv ω (t • x)).curryLeft x :=
    (continuous_id.pow (n + 1)).smul (((contract E F (n + 1)).continuous.comp
      ((alternatizeUncurryFinCLM ℝ E F).continuous.comp hD)).clm_apply continuous_const)
  have h4 : ∀ t : ℝ, alternatizeUncurryFin (rayDeriv (contract E F n) n ω x t) +
      t ^ (n + 1) • (extDeriv ω (t • x)).curryLeft x =
        t ^ (n + 1) • fderiv ℝ ω (t • x) x + ((n + 1 : ℕ) * t ^ n) • ω (t • x) := fun t => by
    have h : (contract E F n (ω (t • x))) = curryLeft (ω (t • x)) := rfl
    rw [← alternatize_flip (fderiv ℝ ω (t • x)) x, rayDeriv, extDeriv, alternatizeUncurryFin_smul,
      alternatizeUncurryFin_add, alternatizeUncurryFin_smul, h, alternatizeUncurryFin_curryLeft]
    simp only [smul_add, smul_smul, pow_succ, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [mul_comm ((n + 1 : ℕ) : ℝ)]
    abel
  have h5 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t ^ (n + 1) • ω (t • x))
      (t ^ (n + 1) • fderiv ℝ ω (t • x) x + ((n + 1 : ℕ) * t ^ n) • ω (t • x)) t := fun t => by
    have h6 : HasDerivAt (fun t : ℝ => t • x) x t := by
      simpa using (hasDerivAt_id t).smul_const x
    have h7 := (hω.differentiable one_ne_zero (t • x)).hasFDerivAt.comp_hasDerivAt t h6
    exact (hasDerivAt_pow (n + 1) t).smul h7
  rw [h2, coneOperator, ← intervalIntegral.integral_add _ (h3.intervalIntegrable 0 1)]
  · simp only [h4]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt fun t _ => h5 t]
    · simp
    · refine Continuous.intervalIntegrable ?_ 0 1
      exact ((continuous_id.pow (n + 1)).smul (hD.clm_apply continuous_const)).add
        ((continuous_const.mul (continuous_id.pow n)).smul (hω.continuous.comp hray))
  · exact ((alternatizeUncurryFinCLM ℝ E F).continuous.comp hc).intervalIntegrable 0 1

/-- **Poincaré lemma**: for a closed form the cone operator gives a primitive. -/
theorem extDeriv_coneOperator [CompleteSpace F] {ω : E → E [⋀^Fin (n + 1)]→L[ℝ] F}
    (hω : ContDiff ℝ 1 ω) (h0 : extDeriv ω = 0) (x : E) : extDeriv (coneOperator ω) x = ω x := by
  have h := extDeriv_coneOperator_add hω x
  have h1 : coneOperator (0 : E → E [⋀^Fin (n + 1 + 1)]→L[ℝ] F) x = 0 := by
    simp [coneOperator]
  rwa [h0, h1, add_zero] at h

/-- A form of top degree is closed, so the cone operator gives a primitive: this applies to the
forms `g • det` on `ℝ⁴`. -/
theorem extDeriv_coneOperator_top [CompleteSpace F] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = n + 1) {ω : E → E [⋀^Fin (n + 1)]→L[ℝ] F} (hω : ContDiff ℝ 1 ω)
    (x : E) : extDeriv (coneOperator ω) x = ω x := by
  refine extDeriv_coneOperator hω (funext fun y => ContinuousAlternatingMap.ext fun v => ?_) x
  refine (extDeriv ω y).toAlternatingMap.map_linearDependent v fun hv => ?_
  have := hv.fintype_card_le_finrank
  simp [hE] at this

/-- The primitive of a constant form: for the area form `dx ∧ dy` of the plane it is
`(x dy - y dx) / 2`. -/
theorem coneOperator_const [CompleteSpace F] (ω : E [⋀^Fin (n + 1)]→L[ℝ] F) (x : E) :
    coneOperator (fun _ => ω) x = (1 / (n + 1 : ℝ)) • ω.curryLeft x := by
  rw [coneOperator, intervalIntegral.integral_smul_const, integral_pow]
  simp

/-- The form `g • ω` with constant `ω`, for instance `ω = det` on `ℝ⁴`: the operator averages `g`
over the segment from the origin and contracts `ω` with the position vector. -/
theorem coneOperator_smul_const [CompleteSpace F] (g : E → ℝ) (ω : E [⋀^Fin (n + 1)]→L[ℝ] F) (x : E)
    (v : Fin n → E) : coneOperator (fun y => g y • ω) x v =
      (∫ t in (0 : ℝ)..1, t ^ n * g (t • x)) • ω (Matrix.vecCons x v) := by
  simp only [coneOperator, curryLeft_smul, _root_.smul_apply, smul_smul]
  rw [intervalIntegral.integral_smul_const]
  rfl

/-- On the differential of a function `f` the operator gives `f - f(0)`. -/
theorem coneOperator_fderiv [CompleteSpace F] {f : E → F} (hf : ContDiff ℝ 1 f) (x : E) :
    coneOperator (fun y => ofSubsingleton ℝ E F (0 : Fin 1) (fderiv ℝ f y)) x =
      constOfIsEmpty ℝ E (Fin 0) (f x - f 0) := by
  let L : F →L[ℝ] E [⋀^Fin 0]→L[ℝ] F :=
    (constOfIsEmptyLIE ℝ E F (Fin 0)).toContinuousLinearEquiv.toContinuousLinearMap
  have hray : Continuous fun t : ℝ => t • x := continuous_id.smul continuous_const
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => L (f (t • x))) (L (fderiv ℝ f (t • x) x)) t :=
    fun t => by
      have h6 : HasDerivAt (fun t : ℝ => t • x) x t := by
        simpa using (hasDerivAt_id t).smul_const x
      have h7 := (hf.differentiable one_ne_zero (t • x)).hasFDerivAt.comp_hasDerivAt t h6
      exact L.hasFDerivAt.comp_hasDerivAt t h7
  have h2 : Continuous fun t : ℝ => L (fderiv ℝ f (t • x) x) := L.continuous.comp
    (((hf.continuous_fderiv one_ne_zero).comp hray).clm_apply continuous_const)
  have h3 : ∀ t : ℝ, t ^ 0 • (ofSubsingleton ℝ E F (0 : Fin 1) (fderiv ℝ f (t • x))).curryLeft x =
      L (fderiv ℝ f (t • x) x) := fun t => by
    ext v
    simp [L]
  simp only [coneOperator, h3]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h1 t) (h2.intervalIntegrable 0 1),
    one_smul, zero_smul, ← map_sub]
  rfl

end Cone

end Published3.ConeOperatorSanity

end

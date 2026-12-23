/-
Tests for Kähler forms.
-/
import Canon.Geometry.Conifold.ResolvedConifold
import Canon.Geometry.Manifold.FlatConnection.SUnModuli
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Floer
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.SymplecticFourSpace
import Canon.Published3.Complex.KahlerForm
import Canon.Published3.Complex.KahlerSquare
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for `Published3.IsKahlerForm`

* Examples: the standard form of a Hermitian vector space, positive multiples of the area form of
  the plane, Kähler forms pulled back to complex submanifolds.
* Forms that are not Kähler: the form zero, the standard form with the wrong sign, a form that is
  not smooth, one that is not closed and one that is not invariant.
* Properties: a Kähler form is non-degenerate and its Kähler metric is symmetric; Kähler forms can
  be added and multiplied by positive numbers.
* Links to the library: `Manifold.KahlerStructure`, `EmbeddedKahler.inducedForm`,
  `ConifoldTransition.IsKahlerForm`.
-/

namespace Published3

namespace KahlerFormSanity

open scoped Manifold ContDiff
open Complex (I)

/-! ### Vector spaces -/

section Vector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- On a complex vector space a Kähler form is a smooth map to the alternating forms whose exterior
derivative vanishes and whose values are invariant and positive. -/
theorem isKahlerForm_self_iff (η : E → E [⋀^Fin 2]→L[ℝ] ℝ) :
    IsKahlerForm (X := E) η ↔ ContDiff ℝ ∞ η ∧ extDeriv η = 0 ∧
      (∀ x v w, η x ![I • v, I • w] = η x ![v, w]) ∧ ∀ x v, v ≠ 0 → 0 < η x ![v, I • v] := by
  constructor
  · intro h
    exact ⟨(Manifold.isSmoothForm_self_iff η).1 h.isSmoothForm,
      (Manifold.extDeriv_self η).symm.trans h.closed, h.invariant, h.positive⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨(Manifold.isSmoothForm_self_iff η).2 h₁, (Manifold.extDeriv_self η).trans h₂, h₃, h₄⟩

/-- A constant form on a vector space is closed. -/
theorem extDeriv_const (φ : E [⋀^Fin 2]→L[ℝ] ℝ) : extDeriv (fun _ : E => φ) = 0 := by
  funext x
  ext v
  simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

end Vector

section Hermitian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem kahlerForm_apply (v w : E) : kahlerForm E ![v, w] = (inner ℂ v w).im := rfl

theorem kahlerForm_I_smul (v w : E) : kahlerForm E ![I • v, I • w] = kahlerForm E ![v, w] := by
  rw [kahlerForm_apply, kahlerForm_apply, inner_smul_left, inner_smul_right, ← mul_assoc]
  simp

theorem kahlerForm_self (v : E) : kahlerForm E ![v, I • v] = ‖v‖ ^ 2 := by
  rw [kahlerForm_apply, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

/-- **The standard form of a Hermitian vector space is a Kähler form.** -/
theorem isKahlerForm_kahlerForm : IsKahlerForm (X := E) fun _ => kahlerForm E :=
  (isKahlerForm_self_iff _).2 ⟨contDiff_const, extDeriv_const _, fun _ => kahlerForm_I_smul,
    fun _ v hv => by rw [kahlerForm_self]; exact pow_pos (norm_pos_iff.2 hv) 2⟩

end Hermitian

/-- On a complex curve closedness is no condition: the area form of the plane times a positive
smooth function is a Kähler form, as `(1 + |z|²)⁻² dx ∧ dy`, the form of the Riemann sphere. -/
theorem isKahlerForm_smul_area {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hp : ∀ z, 0 < f z) :
    IsKahlerForm (X := ℂ) fun z => f z • kahlerForm ℂ := by
  refine (isKahlerForm_self_iff fun z => f z • kahlerForm ℂ).2
    ⟨hf.smul contDiff_const, ?_, fun z v w => ?_, fun z v hv => ?_⟩
  · rw [← Manifold.extDeriv_self]
    exact Manifold.eq_zero_of_finrank_lt (by simp) _
  · exact congrArg (f z * ·) (kahlerForm_I_smul v w)
  · exact mul_pos (hp z) ((kahlerForm_self v).symm ▸ pow_pos (norm_pos_iff.2 hv) 2)

/-! ### Forms that are not Kähler -/

/-- The form zero is not positive. -/
theorem not_isKahlerForm_zero :
    ¬ IsKahlerForm (X := ℂ) fun _ => (0 : ℂ [⋀^Fin 2]→L[ℝ] ℝ) := fun h =>
  lt_irrefl _ (((isKahlerForm_self_iff _).1 h).2.2.2 0 1 one_ne_zero)

/-- The area form of the plane with the wrong sign is not positive. -/
theorem not_isKahlerForm_neg : ¬ IsKahlerForm (X := ℂ) fun _ => -kahlerForm ℂ := fun h => by
  have h₁ : 0 < -kahlerForm ℂ ![1, I • 1] :=
    ((isKahlerForm_self_iff fun _ => -kahlerForm ℂ).1 h).2.2.2 0 1 one_ne_zero
  rw [kahlerForm_self, norm_one] at h₁
  norm_num at h₁

/-- A positive multiple of the area form of the plane is not a Kähler form when the factor jumps. -/
theorem not_isKahlerForm_of_jump :
    ¬ IsKahlerForm (X := ℂ) fun z => (if (z : ℂ) = 0 then (2 : ℝ) else 1) • kahlerForm ℂ :=
  fun h => by
  have h₁ : Continuous fun z : ℂ => (if z = 0 then (2 : ℝ) else 1) • kahlerForm ℂ :=
    ((isKahlerForm_self_iff _).1 h).1.continuous
  have h₂ := continuous_eval_const (F := ℂ [⋀^Fin 2]→L[ℝ] ℝ) ![1, I • 1] |>.comp h₁
  have h₃ : (fun z : ℂ => ((if z = 0 then (2 : ℝ) else 1) • kahlerForm ℂ) ![1, I • 1]) ⁻¹'
      Set.Ioi 1 = {0} := by
    ext z
    rw [Set.mem_preimage, Set.mem_Ioi, ContinuousAlternatingMap.smul_apply, kahlerForm_self]
    by_cases hz : z = 0 <;> simp [hz]
  exact not_isOpen_singleton (0 : ℂ) (h₃ ▸ isOpen_Ioi.preimage h₂)

/-- The exterior derivative of a multiple of a constant form. -/
theorem extDeriv_smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {f' : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f f' x) (φ : E [⋀^Fin 2]→L[ℝ] ℝ) (a b c : E) :
    extDeriv (fun z => f z • φ) x ![a, b, c] =
      f' a * φ ![b, c] - f' b * φ ![a, c] + f' c * φ ![a, b] := by
  have h : fderiv ℝ (fun z => f z • φ) x = f'.smulRight φ := (hf.smul_const φ).fderiv
  have h₀ : Fin.removeNth 0 ![a, b, c] = ![b, c] := by ext i; fin_cases i <;> rfl
  have h₁ : Fin.removeNth 1 ![a, b, c] = ![a, c] := by ext i; fin_cases i <;> rfl
  have h₂ : Fin.removeNth 2 ![a, b, c] = ![a, b] := by ext i; fin_cases i <;> rfl
  rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_three, h, h₀, h₁,
    h₂]
  simp
  ring

/-- In dimension two a positive multiple of the standard form is not closed when the factor is not
constant. -/
theorem not_isKahlerForm_of_conformal :
    ¬ IsKahlerForm (X := EuclideanSpace ℂ (Fin 2)) fun z =>
      Real.exp (z 0).re • kahlerForm (EuclideanSpace ℂ (Fin 2)) := fun h => by
  let e : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun i => EuclideanSpace.single i 1
  let r : EuclideanSpace ℂ (Fin 2) →L[ℝ] ℝ :=
    Complex.reCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).restrictScalars ℝ)
  have hr : HasFDerivAt (fun z : EuclideanSpace ℂ (Fin 2) => Real.exp (z 0).re)
      (Real.exp (r 0) • r) 0 := (Real.hasDerivAt_exp (r 0)).comp_hasFDerivAt 0 r.hasFDerivAt
  have h₁ := extDeriv_smul_const hr (kahlerForm _) (e 0) (e 1) (I • e 1)
  rw [((isKahlerForm_self_iff fun z : EuclideanSpace ℂ (Fin 2) =>
    Real.exp (z 0).re • kahlerForm (EuclideanSpace ℂ (Fin 2))).1 h).2.1, kahlerForm_self] at h₁
  simp [r, e] at h₁

/-- The form `Re (dz₀ ∧ dz₁)` on `ℂ²`. -/
def realPart : EuclideanSpace ℂ (Fin 2) [⋀^Fin 2]→L[ℝ] ℝ where
  toFun v := (v 0 0 * v 1 1 - v 0 1 * v 1 0).re
  map_update_add' v i x y := by fin_cases i <;> simp <;> ring
  map_update_smul' v i c x := by fin_cases i <;> simp <;> ring
  map_eq_zero_of_eq' v i j h hij := by
    have h₁ : v 0 = v 1 := by fin_cases i <;> fin_cases j <;> simp_all
    rw [h₁, mul_comm, sub_self, Complex.zero_re]
  cont := by fun_prop

theorem realPart_apply (v w : EuclideanSpace ℂ (Fin 2)) :
    realPart ![v, w] = (v 0 * w 1 - v 1 * w 0).re := rfl

/-- A closed positive form need not be invariant: on `ℂ²` one can add the real part of `dz₀ ∧ dz₁`
to the standard form. -/
theorem not_isKahlerForm_of_not_invariant :
    (∀ v : EuclideanSpace ℂ (Fin 2), v ≠ 0 →
        0 < (kahlerForm (EuclideanSpace ℂ (Fin 2)) + realPart) ![v, I • v]) ∧
      ¬ IsKahlerForm (X := EuclideanSpace ℂ (Fin 2)) fun _ => kahlerForm _ + realPart := by
  refine ⟨fun v hv => ?_, fun h => ?_⟩
  · have h : realPart ![v, I • v] = 0 := by
      rw [realPart_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      ring_nf
      simp
    rw [ContinuousAlternatingMap.add_apply, kahlerForm_self, h, add_zero]
    exact pow_pos (norm_pos_iff.2 hv) 2
  · have h₁ := ((isKahlerForm_self_iff fun _ => kahlerForm _ + realPart).1 h).2.2.1 0
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
    rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.add_apply, kahlerForm_I_smul,
      add_left_cancel_iff] at h₁
    have h₂ : realPart ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] = 1 := by
      simp [realPart_apply]
    have h₃ : realPart ![I • EuclideanSpace.single 0 1, I • EuclideanSpace.single 1 1] = -1 := by
      simp [realPart_apply]
    rw [h₂, h₃] at h₁
    norm_num at h₁

/-! ### Kähler manifolds -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
  {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ}

omit [NormedSpace ℂ E] in
theorem swap_neg [NormedSpace ℝ E] (φ : E [⋀^Fin 2]→L[ℝ] ℝ) (v w : E) :
    φ ![v, -w] = φ ![w, v] := by
  have h₁ : φ ![v, -w] = -φ ![v, w] := by
    have h := φ.map_update_smul ![v, w] 1 (-1) w
    have h₂ (u : E) : Function.update ![v, w] 1 u = ![v, u] := by ext i; fin_cases i <;> rfl
    rwa [h₂, h₂, neg_one_smul, neg_one_smul] at h
  have h₂ := φ.toAlternatingMap.map_swap ![v, w] (show (0 : Fin 2) ≠ 1 by decide)
  have h₃ : ![v, w] ∘ Equiv.swap (0 : Fin 2) 1 = ![w, v] := by ext i; fin_cases i <;> rfl
  rw [h₃] at h₂
  exact h₁.trans h₂.symm

/-- The Kähler metric `η (v, i w)` is symmetric. -/
theorem metric_symm (h : IsKahlerForm η) (x : X) (v w : E) :
    η x ![v, I • w] = η x ![w, I • v] := by
  refine (h.invariant x v (I • w)).symm.trans ?_
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  exact swap_neg (E := E) (η x) (I • v) w

/-- A Kähler form is non-degenerate. -/
theorem nondegenerate (h : IsKahlerForm η) (x : X) (v : E) (hv : ∀ w : E, η x ![v, w] = 0) :
    v = 0 := by
  by_contra h₀
  exact (h.positive x v h₀).ne' (hv _)

/-- A real number times a Kähler form is one when the number is positive. -/
theorem isKahlerForm_smul (h : IsKahlerForm η) {c : ℝ} (hc : 0 < c) : IsKahlerForm (c • η) :=
  ⟨h.isSmoothForm.const_smul c, by rw [Manifold.extDeriv_smul, h.closed, smul_zero],
    fun x v w => congrArg (c * ·) (h.invariant x v w),
    fun x v hv => mul_pos hc (h.positive x v hv)⟩

/-- The sum of two Kähler forms is one. -/
theorem isKahlerForm_add {θ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ}
    (h : IsKahlerForm η) (h' : IsKahlerForm θ) : IsKahlerForm (η + θ) :=
  ⟨h.isSmoothForm.add h'.isSmoothForm,
    by rw [Manifold.extDeriv_add h.isSmoothForm h'.isSmoothForm, h.closed, h'.closed, add_zero],
    fun x v w => congrArg₂ (· + ·) (h.invariant x v w) (h'.invariant x v w),
    fun x v hv => add_pos (h.positive x v hv) (h'.positive x v hv)⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ω Y]

/-- The differential of a map at a point, as a map of vector spaces. -/
noncomputable def differential (F E : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {X Y : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [TopologicalSpace Y] [ChartedSpace F Y] (f : Y → X) (y : Y) : F →L[ℝ] E :=
  mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f y

/-- **Complex submanifolds of Kähler manifolds are Kähler manifolds**: a Kähler form pulled back
along a holomorphic immersion, a smooth map whose differentials are injective and complex linear, is
a Kähler form. -/
theorem isKahlerForm_pullback (h : IsKahlerForm η) {f : Y → X}
    (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ f) (hi : ∀ y, Function.Injective (differential F E f y))
    (hc : ∀ (y : Y) (v : F), differential F E f y (I • v) = I • differential F E f y v) :
    IsKahlerForm (Manifold.pullback 𝓘(ℝ, F) 𝓘(ℝ, E) f η) := by
  have key (y : Y) (v w : F) : Manifold.pullback 𝓘(ℝ, F) 𝓘(ℝ, E) f η y ![v, w] =
      η (f y) ![differential F E f y v, differential F E f y w] :=
    congrArg (η (f y)) (by ext i; fin_cases i <;> rfl)
  refine ⟨h.isSmoothForm.pullback hf, ?_, fun y v w => ?_, fun y v hv => ?_⟩
  · rw [Manifold.extDeriv_pullback h.isSmoothForm hf, h.closed, Manifold.pullback_zero]
  · rw [key, key, hc, hc, h.invariant]
  · rw [key, hc]
    exact h.positive _ _ fun h₀ => hv (hi y (h₀.trans (map_zero _).symm))

/-- The form that a Kähler embedding in a Hermitian vector space induces is a Kähler form. -/
theorem isKahlerForm_inducedForm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {d : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M]
    {ι : M → V} (hι : EmbeddedKahler.IsKahlerEmbedding (d := d) ι) :
    ∃ θ : (x : M) → TangentSpace 𝓘(ℝ, Fin d → ℂ) x [⋀^Fin 2]→L[ℝ] ℝ, IsKahlerForm θ ∧
      ∀ (x : M) (v w : Fin d → ℂ), θ x ![v, w] = EmbeddedKahler.inducedForm ι x v w :=
  ⟨Manifold.pullback 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, V) ι fun _ => kahlerForm V,
    isKahlerForm_pullback isKahlerForm_kahlerForm hι.1.contMDiff
      (fun x => hι.1.isImmersion.injective_mfderiv (by simp) x) hι.2.2, fun _ _ _ => rfl⟩

end General

/-! ### Kähler structures -/

section Structure

attribute [local instance] InnerProductSpace.complexToReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- On a vector space the expression of a two-form in a chart is the form itself. -/
theorem localTwoForm_self (η : E → E [⋀^Fin 2]→L[ℝ] ℝ) (x : E) :
    Manifold.localTwoForm 𝓘(ℝ, E) E η x = η := by
  funext y
  ext v
  simp [Manifold.localTwoForm, chartAt_self_eq]
  rfl

/-- **On a Hermitian vector space a two-form is a Kähler form exactly when it is, with the
multiplication by `i`, a Kähler structure** in the sense of `Manifold.KahlerStructure`. -/
theorem isKahlerForm_iff_exists_kahlerStructure (η : E → E [⋀^Fin 2]→L[ℝ] ℝ)
    (Ω : Π x : E, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
    (hΩ : ∀ (x v w : E), Ω x v w = η x ![v, w]) :
    IsKahlerForm (X := E) η ↔
      ∃ K : Manifold.KahlerStructure 𝓘(ℝ, E) Ω, ∀ x v : E, (K.J x v : E) = I • v := by
  constructor
  · intro h
    obtain ⟨h₁, h₂, h₃, h₄⟩ := (isKahlerForm_self_iff η).1 h
    let J : E →L[ℝ] E := (I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
    have hJ (v : E) : J (J v) = -v := by
      show I • I • v = -v
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    refine ⟨{
      J := fun _ => J
      contMDiff_J := fun X hX => by
        rw [contMDiff_vectorSpace_iff_contDiff] at hX ⊢
        exact J.contDiff.comp hX
      J_J := fun _ v => hJ v
      symplecticForm := {
        toFun := η
        contDiffWithinAt := fun x => by
          rw [localTwoForm_self]
          exact h₁.contDiffAt.contDiffWithinAt
        closed := fun x => by
          rw [localTwoForm_self, modelWithCornersSelf_coe, Set.range_id, extDerivWithin_univ]
          exact congrFun h₂ _
        nondegenerate := nondegenerate h }
      symplecticForm_apply := fun x v w => (hΩ x v w).symm
      Ω_J := fun x v w => (hΩ _ _ _).trans ((h₃ x v w).trans (hΩ _ _ _).symm)
      Ω_pos := fun x v hv => (hΩ x v (J v)).symm ▸ h₄ x v hv
      nijenhuis := fun X Y hX hY x => VectorField.mlieBracket_nijenhuis_const (fun _ => J) J
        (fun _ => rfl) hJ X Y x
        ((contMDiff_vectorSpace_iff_contDiff.1 hX).differentiable (by simp) x)
        ((contMDiff_vectorSpace_iff_contDiff.1 hY).differentiable (by simp) x) }, fun _ _ => rfl⟩
  · rintro ⟨K, hK⟩
    have hσ : K.symplecticForm.toFun = η := by
      funext x
      ext v
      have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
      rw [hv]
      exact (K.symplecticForm_apply x (v 0) (v 1)).trans (hΩ _ _ _)
    have h₁ := K.symplecticForm.contDiffWithinAt
    have h₂ := K.symplecticForm.closed
    simp only [hσ, localTwoForm_self, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq,
      modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ, extDerivWithin_univ] at h₁ h₂
    refine (isKahlerForm_self_iff η).2 ⟨contDiff_iff_contDiffAt.2 h₁, funext h₂, fun x v w => ?_,
      fun x v hv => ?_⟩
    · exact (congrArg₂ (fun a b : E => η x ![a, b]) (hK x v) (hK x w)).symm.trans
        ((hΩ x _ _).symm.trans ((K.Ω_J x v w).trans (hΩ x v w)))
    · exact (K.Ω_pos x v hv).trans_eq
        ((hΩ x _ _).trans (congrArg (fun a : E => η x ![v, a]) (hK x v)))

end Structure

/-! ### The resolved conifold -/

/-- **The Kähler forms of the resolved conifold** in the sense of `ConifoldTransition.IsKahlerForm`
are, for every complex manifold `X` that parametrises it by a map `ι`, the smooth forms of the
ambient space that `ι` pulls back to Kähler forms of `X`. -/
theorem isKahlerForm_pullback_conifold {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {ι : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (hι : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ∞ ι)
    (hr : Set.range ι = ConifoldTransition.resolvedConifold)
    {D : X → E →L[ℝ] (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (hD : ∀ x, D x = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ι x)
    (hi : ∀ x, Function.Injective (D x))
    (ht : ∀ x, Set.range (D x) = ConifoldTransition.resolvedConifoldTangent (ι x))
    (hc : ∀ x v, D x (I • v) = ConifoldTransition.complexStructure (ι x) (D x v))
    {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ} (hη : ContDiff ℝ ∞ η) :
    ConifoldTransition.IsKahlerForm η ↔
      IsKahlerForm (Manifold.pullback 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ι η) := by
  set θ := Manifold.pullback 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ι η
  have hs := (Manifold.isSmoothForm_self_iff η).2 hη
  have h₂ (x : X) (v w : E) : θ x ![v, w] = η (ι x) ![D x v, D x w] :=
    congrArg (η (ι x)) (by rw [hD]; ext i; fin_cases i <;> rfl)
  have h₃ (x : X) (v : Fin 3 → E) : Manifold.extDeriv 𝓘(ℝ, E) θ x v =
      extDeriv η (ι x) ![D x (v 0), D x (v 1), D x (v 2)] := by
    rw [Manifold.extDeriv_pullback hs hι, Manifold.extDeriv_self]
    exact congrArg (extDeriv η (ι x)) (by rw [hD]; ext i; fin_cases i <;> rfl)
  have hm (x : X) (v : E) : D x v ∈ ConifoldTransition.resolvedConifoldTangent (ι x) :=
    ht x ▸ Set.mem_range_self v
  constructor
  · intro h
    have h' (x : X) := h.2 (ι x) (hr ▸ Set.mem_range_self x)
    refine ⟨hs.pullback hι, ?_, fun x v w => ?_, fun x v hv => ?_⟩
    · funext x
      ext v
      exact (h₃ x v).trans ((h' x).1 _ (hm x _) _ (hm x _) _ (hm x _))
    · rw [h₂, h₂, hc, hc]
      exact (h' x).2.1 _ (hm x v) _ (hm x w)
    · rw [h₂, hc]
      exact (h' x).2.2 _ (hm x v) fun h₀ => hv (hi x (h₀.trans (map_zero _).symm))
  · intro h
    refine ⟨hη, fun y hy => ?_⟩
    obtain ⟨x, rfl⟩ := hr.symm ▸ hy
    rw [← ht]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
      exact (h₃ x ![u, v, w]).symm.trans (by rw [h.closed]; rfl)
    · rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
      rw [← hc, ← hc, ← h₂, ← h₂, h.invariant]
    · rintro _ ⟨v, rfl⟩ hv
      rw [← hc, ← h₂]
      exact h.positive x v fun h₀ => hv (by rw [h₀, map_zero])

end KahlerFormSanity

end Published3

import Canon.Published.Anyon.VacuumPair
import Canon.Anyon.MeasurementOnly.Teleportation
import Canon.Lemmas.Anyon.ChargeProjection
import Canon.Lemmas.Anyon.DualDimension
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.TensorCat.UnitaryDimension
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Properties of the pairs created from the vacuum
-/

namespace Published.Anyon

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open _root_.Anyon (UnitaryDual stateInner stateNormSq IsUnitState chargeProj)

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {a : C} [Simple a]

/-! ### The exact pairing -/

/-- The coevaluation `r̄` of the pairing is normalised: `r̄† ∘ r̄` is the quantum dimension. -/
theorem coevaluation_comp_dagger (p : UnitaryDual a) :
    (exactPairing p).coevaluation' ≫ dagger (exactPairing p).coevaluation' =
      (p.dim : ℂ) • 𝟙 (𝟙_ C) := by
  have := IsFusion.simple_unit ℂ C
  have hc : starRingEnd ℂ (endScalar ℂ (p.coev ≫ dagger p.coev)) =
      endScalar ℂ (p.coev ≫ dagger p.coev) := conj_daggerInner p.coev p.coev
  change p.coev ≫ dagger p.coev = _
  rw [UnitaryDual.dim, Complex.conj_eq_iff_re.1 hc,
    endScalar_smul_id_eq (IsFusion.unit_end (k := ℂ) (C := C))]

/-- The adjoint `r` of the evaluation has the same norm: `r† ∘ r` is the quantum dimension. -/
theorem dagger_comp_evaluation (p : UnitaryDual a) :
    dagger (exactPairing p).evaluation' ≫ (exactPairing p).evaluation' =
      (p.dim : ℂ) • 𝟙 (𝟙_ C) := by
  rw [← coevaluation_comp_dagger]
  change dagger (dagger p.coev') ≫ dagger p.coev' = p.coev ≫ dagger p.coev
  rw [dagger_dagger, p.balanced]

/-- The dual of a simple object is simple. -/
theorem simple_dual (p : UnitaryDual a) : Simple p.dual :=
  letI := exactPairing p
  simple_of_exactPairing_left ℂ a p.dual

/-- A positive functional on the endomorphisms of an object. -/
private def IsPosFunctional {X : C} (φ : (X ⟶ X) →ₗ[ℂ] ℂ) : Prop :=
  (∀ h : X ⟶ X, φ (dagger h) = starRingEnd ℂ (φ h)) ∧
    ∀ h : X ⟶ X, 0 ≤ (φ (h ≫ dagger h)).re

private theorem posFunctional_nonneg {X Y : C} {φ : (X ⟶ X) →ₗ[ℂ] ℂ} (hφ : IsPosFunctional φ)
    (f : X ⟶ Y) : 0 ≤ (φ (f ≫ dagger f)).re := by
  have hp : ∀ (X Y : C) (f : X ⟶ Y), ∃ g : X ⟶ X, f ≫ dagger f = g ≫ dagger g := by
    have hF : IsCStarFusion C := inferInstance
    cases hF
    assumption
  obtain ⟨g, hg⟩ := hp X Y f
  rw [hg]
  exact hφ.2 g

private theorem posFunctional_id_nonneg {X : C} {φ : (X ⟶ X) →ₗ[ℂ] ℂ}
    (hφ : IsPosFunctional φ) : 0 ≤ (φ (𝟙 X)).re := by
  have h := hφ.2 (𝟙 X)
  rwa [dagger_id, Category.comp_id] at h

private theorem posFunctional_add_smul {X Y : C} {φ : (X ⟶ X) →ₗ[ℂ] ℂ}
    (hφ : IsPosFunctional φ) (f g : X ⟶ Y) (t : ℝ) :
    (φ ((f + (t : ℂ) • g) ≫ dagger (f + (t : ℂ) • g))).re =
      (φ (g ≫ dagger g)).re * (t * t) + 2 * (φ (f ≫ dagger g)).re * t +
        (φ (f ≫ dagger f)).re := by
  have hs : φ (g ≫ dagger f) = starRingEnd ℂ (φ (f ≫ dagger g)) := by
    rw [← hφ.1, dagger_comp, dagger_dagger]
  have h2 : dagger (f + (t : ℂ) • g) = dagger f + (t : ℂ) • dagger g := by
    have h3 : dagger ((t : ℂ) • g) = (t : ℂ) • dagger g := by
      rw [dagger_smul, Complex.conj_ofReal]
    rw [← h3]
    simp
  rw [h2]
  simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
    map_add, map_smul, smul_eq_mul, hs, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, zero_mul, sub_zero]
  ring

/-- The Cauchy–Schwarz inequality. -/
private theorem posFunctional_cauchy {X Y : C} {φ : (X ⟶ X) →ₗ[ℂ] ℂ} (hφ : IsPosFunctional φ)
    (f g : X ⟶ Y) : (φ (f ≫ dagger g)).re ^ 2 ≤
      (φ (f ≫ dagger f)).re * (φ (g ≫ dagger g)).re := by
  have h (t : ℝ) : 0 ≤ (φ (g ≫ dagger g)).re * (t * t) + 2 * (φ (f ≫ dagger g)).re * t +
      (φ (f ≫ dagger f)).re := by
    rw [← posFunctional_add_smul hφ]
    exact posFunctional_nonneg hφ _
  have h3 := discrim_le_zero (a := (φ (g ≫ dagger g)).re) (b := 2 * (φ (f ≫ dagger g)).re)
    (c := (φ (f ≫ dagger f)).re) fun x => by linarith [h x]
  unfold discrim at h3
  nlinarith [h3]

private theorem posFunctional_cauchy_id {X : C} {φ : (X ⟶ X) →ₗ[ℂ] ℂ} (hφ : IsPosFunctional φ)
    (s : X ⟶ X) : (φ s).re ^ 2 ≤ (φ (s ≫ dagger s)).re * (φ (𝟙 X)).re := by
  have h := posFunctional_cauchy hφ s (𝟙 X)
  rwa [dagger_id, Category.comp_id, Category.comp_id] at h

private theorem posFunctional_conj {X Y : C} {φ : (X ⟶ X) →ₗ[ℂ] ℂ} (hφ : IsPosFunctional φ)
    (f : X ⟶ Y) : ∃ ψ : (Y ⟶ Y) →ₗ[ℂ] ℂ, IsPosFunctional ψ ∧
      ∀ h : Y ⟶ Y, ψ h = φ (f ≫ h ≫ dagger f) := by
  refine ⟨{ toFun := fun h => φ (f ≫ h ≫ dagger f)
            map_add' := fun s t => by
              simp only [Preadditive.add_comp, Preadditive.comp_add, map_add]
            map_smul' := fun c s => by
              simp only [Linear.smul_comp, Linear.comp_smul, map_smul, RingHom.id_apply] },
    ⟨fun h => ?_, fun h => ?_⟩, fun h => rfl⟩
  · change φ (f ≫ dagger h ≫ dagger f) = starRingEnd ℂ (φ (f ≫ h ≫ dagger f))
    rw [← hφ.1]
    simp only [dagger_comp, dagger_dagger, Category.assoc]
  · change 0 ≤ (φ (f ≫ (h ≫ dagger h) ≫ dagger f)).re
    simpa only [dagger_comp, Category.assoc] using posFunctional_nonneg hφ (f ≫ h)

/-- Every object has a faithful positive functional. -/
private theorem exists_faithful_posFunctional (X : C) : ∃ φ : (X ⟶ X) →ₗ[ℂ] ℂ,
    IsPosFunctional φ ∧ ∀ (Y : C) (f : X ⟶ Y), (φ (f ≫ dagger f)).re = 0 → f = 0 := by
  have := IsFusion.simple_unit ℂ C
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have ht : ∀ (W X Y Z : C) (f : W ⟶ X) (g : Y ⟶ Z),
      dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g := by
    have hU : IsUnitaryFusion C := inferInstance
    cases hU
    assumption
  have hd : ∀ (X Y : C) (f : X ⟶ Y), dagger f ≫ f = 0 → f = 0 := by
    have hU : IsUnitaryFusion C := inferInstance
    cases hU
    first
      | assumption
      | (intro X Y f h
         have h0 : dagger f = 0 :=
           ‹∀ (X Y : C) (f : X ⟶ Y), f ≫ dagger f = 0 → f = 0› _ _ (dagger f)
             (by rw [dagger_dagger]; exact h)
         have h1 : dagger f = (0 : ℂ) • dagger f := by rw [h0, smul_zero]
         have h2 := congrArg dagger h1
         rw [dagger_smul, dagger_dagger, map_zero, zero_smul] at h2
         exact h2)
      | (intro X Y f h
         simpa using h)
  have hp : ∀ (X Y : C) (f : X ⟶ Y), ∃ g : X ⟶ X, f ≫ dagger f = g ≫ dagger g := by
    have hF : IsCStarFusion C := inferInstance
    cases hF
    assumption
  obtain ⟨hr⟩ : Nonempty (RigidCategory C) := by
    have hT : IsMultitensor ℂ C := inferInstance
    cases hT
    assumption
  have hX : HasRightDual X := inferInstance
  obtain ⟨X', hE⟩ := hX
  obtain ⟨c, hc⟩ : ∃ c : 𝟙_ C ⟶ X ⊗ X', ∀ (Y : C) (f : X ⟶ Y), c ≫ f ▷ X' = 0 → f = 0 := by
    refine ⟨ExactPairing.coevaluation X X', fun Y f h => ?_⟩
    have h1 : ExactPairing.coevaluation X X' ≫ f ▷ X' =
        ExactPairing.coevaluation X X' ≫ (0 : X ⟶ Y) ▷ X' := by
      rw [h]
      simp
    have h2 := congrArg (tensorRightHomEquiv (𝟙_ C) X X' Y).symm h1
    rwa [tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight,
      tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight, cancel_epi] at h2
  have hinj (x y : ℂ) (h : x • 𝟙 (𝟙_ C) = y • 𝟙 (𝟙_ C)) : x = y :=
    smul_id_injective ℂ (id_nonzero (𝟙_ C)) h
  have hes (s : 𝟙_ C ⟶ 𝟙_ C) : endScalar ℂ s • 𝟙 (𝟙_ C) = s := by
    rw [endScalar_smul_id_eq (IsFusion.unit_end (k := ℂ) (C := C))]
  obtain ⟨L, hL⟩ : ∃ L : (𝟙_ C ⟶ 𝟙_ C) →ₗ[ℂ] ℂ, ∀ s, L s • 𝟙 (𝟙_ C) = s :=
    ⟨{ toFun := fun s => endScalar ℂ s
       map_add' := fun s t => hinj (endScalar ℂ (s + t)) (endScalar ℂ s + endScalar ℂ t) (by
         rw [add_smul, hes, hes, hes])
       map_smul' := fun r s => hinj (endScalar ℂ (r • s)) (r * endScalar ℂ s) (by
         rw [mul_smul, hes, hes]) }, fun s => hes s⟩
  have hLd (s : 𝟙_ C ⟶ 𝟙_ C) : L (dagger s) = starRingEnd ℂ (L s) := by
    have h := congrArg dagger (hL s)
    rw [dagger_smul, dagger_id] at h
    exact hinj _ _ ((hL _).trans h.symm)
  have hLn (W : C) (w : 𝟙_ C ⟶ W) : ∃ r : ℝ, 0 ≤ r ∧ L (w ≫ dagger w) = (r : ℂ) := by
    obtain ⟨g, hg⟩ := hp _ _ w
    obtain ⟨z, rfl⟩ : ∃ z : ℂ, g = z • 𝟙 (𝟙_ C) := ⟨L g, (hL g).symm⟩
    refine ⟨Complex.normSq z, Complex.normSq_nonneg z, hinj _ _ ?_⟩
    rw [hL, hg, dagger_smul, dagger_id, Linear.smul_comp, Linear.comp_smul, Category.comp_id,
      smul_smul, Complex.mul_conj]
  have hw (Y Z : C) (h : Y ⟶ Z) : dagger (h ▷ X') = dagger h ▷ X' := by
    rw [← tensorHom_id, ht, dagger_id, tensorHom_id]
  have hv (Y : C) (h : X ⟶ Y) : c ≫ (h ≫ dagger h) ▷ X' ≫ dagger c =
      (c ≫ h ▷ X') ≫ dagger (c ≫ h ▷ X') := by
    simp only [dagger_comp, hw, comp_whiskerRight, Category.assoc]
  have hadd (s t : X ⟶ X) : c ≫ (s + t) ▷ X' ≫ dagger c =
      c ≫ s ▷ X' ≫ dagger c + c ≫ t ▷ X' ≫ dagger c := by
    simp only [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]
  have hsm (r : ℂ) (s : X ⟶ X) : c ≫ (r • s) ▷ X' ≫ dagger c =
      r • (c ≫ s ▷ X' ≫ dagger c) := by
    simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
  refine ⟨{ toFun := fun h => L (c ≫ h ▷ X' ≫ dagger c)
            map_add' := fun s t => (congrArg L (hadd s t)).trans (map_add L _ _)
            map_smul' := fun r s => (congrArg L (hsm r s)).trans (map_smul L r _) },
    ⟨fun h => ?_, fun h => ?_⟩, fun Y f h => ?_⟩
  · change L (c ≫ dagger h ▷ X' ≫ dagger c) = starRingEnd ℂ (L (c ≫ h ▷ X' ≫ dagger c))
    have hh : c ≫ dagger h ▷ X' ≫ dagger c = dagger (c ≫ h ▷ X' ≫ dagger c) := by
      simp only [dagger_comp, dagger_dagger, hw, Category.assoc]
    rw [hh, hLd]
  · change 0 ≤ (L (c ≫ (h ≫ dagger h) ▷ X' ≫ dagger c)).re
    obtain ⟨r, hr0, e⟩ := hLn _ (c ≫ h ▷ X')
    rw [hv, e, Complex.ofReal_re]
    exact hr0
  · have h' : (L (c ≫ (f ≫ dagger f) ▷ X' ≫ dagger c)).re = 0 := h
    obtain ⟨r, hr0, e⟩ := hLn _ (c ≫ f ▷ X')
    rw [hv, e, Complex.ofReal_re] at h'
    have hz : (c ≫ f ▷ X') ≫ dagger (c ≫ f ▷ X') = 0 := by
      have h1 := hL ((c ≫ f ▷ X') ≫ dagger (c ≫ f ▷ X'))
      rw [e, h', Complex.ofReal_zero, zero_smul] at h1
      exact h1.symm
    refine hc Y f ?_
    generalize c ≫ f ▷ X' = w at hz
    have h1 : dagger w = 0 := hd _ _ (dagger w) (by rw [dagger_dagger]; exact hz)
    have h2 : dagger w = (0 : ℂ) • dagger w := by rw [h1, smul_zero]
    have h3 := congrArg dagger h2
    rw [dagger_smul, dagger_dagger, map_zero, zero_smul] at h3
    exact h3

omit [DaggerCategory C] [IsCStarFusion C] in
private theorem finite_hom_complex (X Y : C) : Module.Finite ℂ (X ⟶ Y) := by
  have hT : IsMultitensor ℂ C := inferInstance
  cases hT
  have hL : IsLocallyFinite ℂ C := by assumption
  first
    | infer_instance
    | (obtain ⟨h⟩ := hL; exact h ..)
    | (obtain ⟨h, _⟩ := hL; exact h ..)
    | (obtain ⟨_, h⟩ := hL; exact h ..)

/-- The values of the positive functionals are bounded by their values at the identity. -/
private theorem exists_posFunctional_le {X : C} (s : X ⟶ X) :
    ∃ K : ℝ, ∀ φ : (X ⟶ X) →ₗ[ℂ] ℂ, IsPosFunctional φ → (φ s).re ≤ K * (φ (𝟙 X)).re := by
  have := finite_hom_complex X X
  obtain ⟨n, ⟨e⟩⟩ : ∃ n : ℕ, Nonempty ((Fin n → ℂ) ≃ₗ[ℂ] ((X ⟶ X) →ₗ[ℂ] ℂ)) :=
    ⟨_, ⟨(Module.finBasis ℂ (X ⟶ X)).constr ℂ⟩⟩
  have hc (h : X ⟶ X) : Continuous fun x => e x h :=
    LinearMap.continuous_of_finiteDimensional
      ({ toFun := fun x => e x h
         map_add' := fun x y => by simp
         map_smul' := fun r x => by simp } : (Fin n → ℂ) →ₗ[ℂ] ℂ)
  have hS : IsClosed {x : Fin n → ℂ | IsPosFunctional (e x)} := by
    have h1 : IsClosed {x : Fin n → ℂ |
        ∀ h : X ⟶ X, e x (dagger h) = starRingEnd ℂ (e x h)} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun h => isClosed_eq (hc _) (Complex.continuous_conj.comp (hc h))
    have h2 : IsClosed {x : Fin n → ℂ | ∀ h : X ⟶ X, 0 ≤ (e x (h ≫ dagger h)).re} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun h =>
        isClosed_le continuous_const (Complex.continuous_re.comp (hc _))
    exact h1.inter h2
  have h0 (φ : (X ⟶ X) →ₗ[ℂ] ℂ) (hφ : IsPosFunctional φ) (h1 : (φ (𝟙 X)).re = 0) : φ = 0 := by
    have hre (h : X ⟶ X) : (φ h).re = 0 := by
      have h2 := posFunctional_cauchy_id hφ h
      rw [h1, mul_zero] at h2
      exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h2 (sq_nonneg _))
    refine LinearMap.ext fun h => Complex.ext ?_ ?_
    · rw [LinearMap.zero_apply, Complex.zero_re]
      exact hre h
    · have h3 := hre (Complex.I • h)
      rw [map_smul, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
        zero_sub, neg_eq_zero] at h3
      rw [LinearMap.zero_apply, Complex.zero_im]
      exact h3
  have hK : IsCompact (Metric.sphere (0 : Fin n → ℂ) 1 ∩ {x | IsPosFunctional (e x)}) :=
    (isCompact_sphere _ _).inter_right hS
  have hr : ContinuousOn (fun x => (e x s).re / (e x (𝟙 X)).re)
      (Metric.sphere (0 : Fin n → ℂ) 1 ∩ {x | IsPosFunctional (e x)}) := by
    refine ContinuousOn.div (Complex.continuous_re.comp (hc s)).continuousOn
      (Complex.continuous_re.comp (hc (𝟙 X))).continuousOn fun x hx h1 => ?_
    have hx0 : x = 0 := e.injective ((h0 _ hx.2 h1).trans (map_zero e).symm)
    have hx1 := hx.1
    rw [hx0] at hx1
    simp at hx1
  obtain ⟨K, hK'⟩ := (hK.image_of_continuousOn hr).bddAbove
  refine ⟨K, fun φ hφ => ?_⟩
  by_cases h1 : φ = 0
  · rw [h1]
    simp
  have hx : ‖e.symm φ‖ ≠ 0 := fun h =>
    h1 (e.symm.injective ((norm_eq_zero.1 h).trans (map_zero e.symm).symm))
  have hre (r : ℝ) (h : X ⟶ X) : (((r : ℂ) • φ) h).re = r * (φ h).re := by
    simp only [LinearMap.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hsm (r : ℝ) (hr0 : 0 ≤ r) : IsPosFunctional ((r : ℂ) • φ) :=
    ⟨fun h => by
      simp only [LinearMap.smul_apply, smul_eq_mul, hφ.1, map_mul, Complex.conj_ofReal],
    fun h => by
      rw [hre]
      exact mul_nonneg hr0 (hφ.2 h)⟩
  have he (r : ℝ) : e ((r : ℂ) • e.symm φ) = (r : ℂ) • φ := by
    rw [map_smul, e.apply_symm_apply]
  have hmem : ((‖e.symm φ‖⁻¹ : ℝ) : ℂ) • e.symm φ ∈
      Metric.sphere (0 : Fin n → ℂ) 1 ∩ {x | IsPosFunctional (e x)} := by
    refine ⟨?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm,
        inv_mul_cancel₀ hx]
    · change IsPosFunctional (e _)
      rw [he]
      exact hsm _ (inv_nonneg.2 (norm_nonneg _))
  have h2 : (e (((‖e.symm φ‖⁻¹ : ℝ) : ℂ) • e.symm φ) s).re /
      (e (((‖e.symm φ‖⁻¹ : ℝ) : ℂ) • e.symm φ) (𝟙 X)).re ≤ K := hK' ⟨_, hmem, rfl⟩
  rw [he, hre, hre, mul_div_mul_left _ _ (inv_ne_zero hx)] at h2
  have hpos : 0 < (φ (𝟙 X)).re :=
    lt_of_le_of_ne (posFunctional_id_nonneg hφ) fun h => h1 (h0 φ hφ h.symm)
  exact (div_le_iff₀ hpos).1 h2

private theorem exists_tendsto_of_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Module.Finite ℂ E] (u : ℕ → E)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ n, ∀ i, n ≤ i → ∀ j, n ≤ j → ‖u i - u j‖ < ε) :
    ∃ x, Filter.Tendsto (fun n => ‖u n - x‖) Filter.atTop (nhds 0) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have hc : CauchySeq u := Metric.cauchySeq_iff.2 fun ε hε => by
    obtain ⟨n, hn⟩ := hu ε hε
    refine ⟨n, fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    exact hn i hi j hj
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨x, tendsto_iff_norm_sub_tendsto_zero.1 hx⟩

private theorem exists_tendsto_of_seminorm {E : Type*} [AddCommGroup E] [Module ℂ E]
    [hfin : Module.Finite ℂ E] (p : Seminorm ℂ E) (hp : ∀ x, p x = 0 → x = 0) (u : ℕ → E)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ n, ∀ i, n ≤ i → ∀ j, n ≤ j → p (u i - u j) < ε) :
    ∃ x, Filter.Tendsto (fun n => p (u n - x)) Filter.atTop (nhds 0) := by
  letI i1 : NormedAddCommGroup E := AddGroupNorm.toNormedAddCommGroup
    { p.toAddGroupSeminorm with eq_zero_of_map_eq_zero' := hp }
  letI i2 : NormedSpace ℂ E := { norm_smul_le := fun r x => (map_smul_eq_mul p r x).le }
  exact @exists_tendsto_of_norm E i1 i2 hfin u hu

/-- `c` bounds the norm of `f`. -/
private def IsCStarBound {X Y : C} (f : X ⟶ Y) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ φ : (X ⟶ X) →ₗ[ℂ] ℂ, IsPosFunctional φ →
    (φ (f ≫ dagger f)).re ≤ c ^ 2 * (φ (𝟙 X)).re

private theorem exists_isLeast_bound {X Y : C} (f : X ⟶ Y) :
    ∃ c, IsLeast {c : ℝ | IsCStarBound f c} c := by
  obtain ⟨K, hK⟩ := exists_posFunctional_le (f ≫ dagger f)
  have hb : BddBelow {c : ℝ | IsCStarBound f c} := ⟨0, fun c hc => hc.1⟩
  have hne : Set.Nonempty {c : ℝ | IsCStarBound f c} := by
    refine ⟨|K| + 1, add_nonneg (abs_nonneg K) zero_le_one, fun φ hφ => ?_⟩
    refine (hK φ hφ).trans (mul_le_mul_of_nonneg_right ?_ (posFunctional_id_nonneg hφ))
    nlinarith [le_abs_self K, abs_nonneg K, sq_nonneg |K|]
  have hcl : IsClosed {c : ℝ | IsCStarBound f c} := by
    have h1 : IsClosed {c : ℝ | ∀ φ : (X ⟶ X) →ₗ[ℂ] ℂ, IsPosFunctional φ →
        (φ (f ≫ dagger f)).re ≤ c ^ 2 * (φ (𝟙 X)).re} := by
      have h2 : {c : ℝ | ∀ φ : (X ⟶ X) →ₗ[ℂ] ℂ, IsPosFunctional φ →
          (φ (f ≫ dagger f)).re ≤ c ^ 2 * (φ (𝟙 X)).re} =
          ⋂ φ : (X ⟶ X) →ₗ[ℂ] ℂ, ⋂ _ : IsPosFunctional φ,
            {c : ℝ | (φ (f ≫ dagger f)).re ≤ c ^ 2 * (φ (𝟙 X)).re} := by
        ext c
        simp only [Set.mem_setOf_eq, Set.mem_iInter]
      rw [h2]
      exact isClosed_iInter fun φ => isClosed_iInter fun _ =>
        isClosed_le continuous_const ((continuous_pow 2).mul continuous_const)
    have h3 : IsClosed {c : ℝ | 0 ≤ c} := isClosed_le continuous_const continuous_id
    exact h3.inter h1
  exact ⟨sInf {c : ℝ | IsCStarBound f c}, hcl.csInf_mem hne hb, fun c hc => csInf_le hb hc⟩

variable (C) in
/-- The morphisms of a C⋆-fusion category have a complete C⋆-norm. -/
private theorem exists_fusionCStarNorm : ∃ N : ∀ X Y : C, Seminorm ℂ (X ⟶ Y),
    (∀ (X Y : C) (f : X ⟶ Y), N X Y f = 0 → f = 0) ∧
    (∀ (X Y : C) (u : ℕ → (X ⟶ Y)),
      (∀ ε : ℝ, 0 < ε → ∃ n, ∀ p, n ≤ p → ∀ q, n ≤ q → N X Y (u p - u q) < ε) →
        ∃ f, Filter.Tendsto (fun n => N X Y (u n - f)) Filter.atTop (nhds 0)) ∧
    (∀ (X Y Z : C) (f : X ⟶ Y) (g : Y ⟶ Z), N X Z (f ≫ g) ≤ N X Y f * N Y Z g) ∧
    ∀ (X Y : C) (f : X ⟶ Y), N X X (f ≫ dagger f) = N X Y f ^ 2 := by
  have hex : ∀ (X Y : C) (f : X ⟶ Y), ∃ c, IsLeast {c : ℝ | IsCStarBound f c} c :=
    fun _ _ f => exists_isLeast_bound f
  choose N hN using hex
  have hB {X Y : C} (f : X ⟶ Y) : IsCStarBound f (N X Y f) := (hN X Y f).1
  have hle {X Y : C} (f : X ⟶ Y) (c : ℝ) (h : IsCStarBound f c) : N X Y f ≤ c := (hN X Y f).2 h
  have h0 {X Y : C} (f : X ⟶ Y) : 0 ≤ N X Y f := (hB f).1
  have hsq (x y : ℝ) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y :=
    not_lt.1 fun h1 => by
      nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h1), mul_nonneg hy (sub_nonneg.2 h1.le)]
  have hz (X Y : C) : N X Y 0 = 0 :=
    le_antisymm (hle _ _ ⟨le_rfl, fun φ _ => by simp⟩) (h0 _)
  have hadd {X Y : C} (f g : X ⟶ Y) : N X Y (f + g) ≤ N X Y f + N X Y g := by
    refine hle _ _ ⟨add_nonneg (h0 f) (h0 g), fun φ hφ => ?_⟩
    have hx := posFunctional_add_smul hφ f g 1
    rw [Complex.ofReal_one, one_smul] at hx
    have he := posFunctional_id_nonneg hφ
    have h1 := (hB f).2 φ hφ
    have h2 := (hB g).2 φ hφ
    have h3 := mul_le_mul h1 h2 (posFunctional_nonneg hφ g) (mul_nonneg (sq_nonneg _) he)
    have h4 : (φ (f ≫ dagger g)).re ≤ N X Y f * N X Y g * (φ (𝟙 X)).re := by
      refine hsq _ _ (mul_nonneg (mul_nonneg (h0 f) (h0 g)) he) ?_
      refine ((posFunctional_cauchy hφ f g).trans h3).trans (le_of_eq ?_)
      ring
    rw [hx]
    nlinarith [h1, h2, h4]
  have hsm {X Y : C} (z : ℂ) (f : X ⟶ Y) : N X Y (z • f) ≤ ‖z‖ * N X Y f := by
    refine hle _ _ ⟨mul_nonneg (norm_nonneg z) (h0 f), fun φ hφ => ?_⟩
    have h1 : (φ ((z • f) ≫ dagger (z • f))).re = ‖z‖ ^ 2 * (φ (f ≫ dagger f)).re := by
      rw [dagger_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, Complex.mul_conj, map_smul,
        smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg z)]
    rw [h1, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hB f).2 φ hφ) (sq_nonneg _)
  have hmul {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : N X Z (f ≫ g) ≤ N X Y f * N Y Z g := by
    refine hle _ _ ⟨mul_nonneg (h0 f) (h0 g), fun φ hφ => ?_⟩
    obtain ⟨ψ, hψ, hψe⟩ := posFunctional_conj hφ f
    have h1 := (hB g).2 ψ hψ
    rw [hψe, hψe, Category.id_comp] at h1
    have h2 := (hB f).2 φ hφ
    have h3 : (f ≫ g) ≫ dagger (f ≫ g) = f ≫ (g ≫ dagger g) ≫ dagger f := by
      simp only [dagger_comp, Category.assoc]
    rw [h3]
    refine (h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))).trans (le_of_eq ?_)
    ring
  have hlow {X Y : C} (f : X ⟶ Y) : N X Y f ^ 2 ≤ N X X (f ≫ dagger f) := by
    have h1 : N X Y f ≤ Real.sqrt (N X X (f ≫ dagger f)) := by
      refine hle _ _ ⟨Real.sqrt_nonneg _, fun φ hφ => ?_⟩
      have he := posFunctional_id_nonneg hφ
      rw [Real.sq_sqrt (h0 _)]
      refine hsq _ _ (mul_nonneg (h0 _) he) ?_
      refine ((posFunctional_cauchy_id hφ (f ≫ dagger f)).trans
        (mul_le_mul_of_nonneg_right ((hB (f ≫ dagger f)).2 φ hφ) he)).trans (le_of_eq ?_)
      ring
    have h2 := pow_le_pow_left₀ (h0 f) h1 2
    rwa [Real.sq_sqrt (h0 _)] at h2
  have hdag {X Y : C} (f : X ⟶ Y) : N Y X (dagger f) ≤ N X Y f := by
    have h1 := hlow (dagger f)
    rw [dagger_dagger] at h1
    have h2 := h1.trans (hmul (dagger f) f)
    exact not_lt.1 fun h => by
      nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 h), mul_nonneg (h0 f) (sub_nonneg.2 h.le)]
  have hstar {X Y : C} (f : X ⟶ Y) : N X X (f ≫ dagger f) = N X Y f ^ 2 := by
    refine le_antisymm ((hmul f (dagger f)).trans ?_) (hlow f)
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (hdag f) (h0 f)
  have hf {X Y : C} (f : X ⟶ Y) (h : N X Y f = 0) : f = 0 := by
    obtain ⟨φ, hφ, hφf⟩ := exists_faithful_posFunctional X
    have h1 := (hB f).2 φ hφ
    rw [h, zero_pow two_ne_zero, zero_mul] at h1
    exact hφf Y f (le_antisymm h1 (posFunctional_nonneg hφ f))
  obtain ⟨M, hM⟩ : ∃ M : ∀ X Y : C, Seminorm ℂ (X ⟶ Y),
      ∀ (X Y : C) (f : X ⟶ Y), M X Y f = N X Y f :=
    ⟨fun X Y => Seminorm.ofSMulLE (N X Y) (hz X Y) (fun f g => hadd f g) (fun z f => hsm z f),
      fun _ _ _ => rfl⟩
  refine ⟨M, fun X Y f h => hf f ((hM X Y f).symm.trans h), fun X Y u hu => ?_,
    fun X Y Z f g => ?_, fun X Y f => ?_⟩
  · have := finite_hom_complex X Y
    exact exists_tendsto_of_seminorm (M X Y) (fun f h => hf f ((hM X Y f).symm.trans h)) u hu
  · simp only [hM]
    exact hmul f g
  · simp only [hM]
    exact hstar f

/-- The pairing is a standard solution of the conjugate equations, and the quantum dimension is the
dimension that the dagger gives to `a`. -/
theorem isUnitaryDim (p : UnitaryDual a) : IsUnitaryDim a p.dim := by
  have := simple_dual p
  have := IsFusion.simple_unit ℂ C
  have hs (X : C) [Simple X] (h : ∀ f : X ⟶ X, ∃ c : ℂ, c • 𝟙 X = f) :
      IsSimpleObject ℂ X := by
    have h0 : 𝟙 X ≠ 0 := id_nonzero X
    first
      | infer_instance
      | exact (finrank_eq_one_iff_of_nonzero' (𝟙 X) h0).2 h
      | exact ⟨smul_id_injective ℂ h0, h⟩
      | exact ⟨h0, h⟩
      | exact ⟨h0, fun f => (h f).imp fun _ => Eq.symm⟩
      | exact ⟨fun hz => h0 (hz.eq_of_src _ _), h⟩
      | exact ⟨fun hz => h0 (hz.eq_of_src _ _), fun f => (h f).imp fun _ => Eq.symm⟩
      | exact ⟨(finrank_eq_one_iff_of_nonzero' (𝟙 X) h0).2 h⟩
      | exact ‹Simple X›
  have hC : IsCStarTensorCategory C := by
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
    have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
    have hN := exists_fusionCStarNorm C
    have hF : IsCStarFusion C := inferInstance
    have hU : IsUnitaryFusion C := inferInstance
    have hM : IsFusion ℂ C := inferInstance
    first
      | exact IsCStarTensorCategory.of_isCStarFusion
      | exact IsCStarTensorCategory.of_isCStarFusion C
      | exact IsCStarFusion.isCStarTensor
      | exact IsCStarFusion.isCStarTensor C
      | (cases hF
         cases hU
         cases hM
         try (have hT : IsMultitensor ℂ C := inferInstance
              cases hT)
         refine' @IsCStarTensorCategory.mk .. <;> first
          | infer_instance
          | assumption
          | exact Limits.HasFiniteBiproducts.of_hasFiniteProducts
          | exact (Idempotents.isIdempotentComplete_iff_idempotents_have_kernels C).2
              fun _ _ _ => inferInstance
          | (intros; simp; done)
          | (constructor <;> first
              | infer_instance
              | assumption
              | simpa using hN
              | (intros; simp; done)))
  refine ⟨⟨hC, hs (𝟙_ C) fun f => ⟨endScalar ℂ f, by
      rw [endScalar_smul_id_eq (IsFusion.unit_end (k := ℂ) (C := C))]⟩⟩,
    p.dual, exactPairing p, 1, fun _ => a, fun _ => p.dual, fun _ => 𝟙 a, fun _ => 𝟙 _,
    fun _ => exactPairing p, coevaluation_comp_dagger p, dagger_comp_evaluation p,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · first
      | exact fun _ => ⟨inferInstance, inferInstance⟩
      | have hd (X : C) [Simple X] : IsSimpleObject ℂ X := by
          have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
          have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
          obtain ⟨q⟩ := _root_.Anyon.nonempty_unitaryDual X
          let _ := exactPairing q
          have hi (f g : X ⟶ X) (h : ExactPairing.coevaluation X q.dual ≫ f ▷ q.dual =
              ExactPairing.coevaluation X q.dual ≫ g ▷ q.dual) : f = g := by
            have h1 := congrArg (tensorRightHomEquiv (𝟙_ C) X q.dual X).symm h
            rwa [tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight,
              tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight, cancel_epi] at h1
          have h0 : ExactPairing.coevaluation X q.dual ≠ 0 := fun h =>
            id_nonzero X (hi _ _ (by simp only [h, Limits.zero_comp]))
          refine hs X fun f => ?_
          obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h0).1
            (finrank_unit_hom_tensor_dual ℂ X q.dual)
            (ExactPairing.coevaluation X q.dual ≫ f ▷ q.dual)
          exact ⟨c, hi _ _ (by rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight,
            Linear.comp_smul, Category.comp_id, hc])⟩
        exact fun _ => ⟨hd a, hd p.dual⟩
  · intro i
    rw [dagger_id, Category.comp_id]
  · intro i j h
    exact absurd (Subsingleton.elim i j) h
  · rw [Fin.sum_univ_one, dagger_id, Category.comp_id]
  · intro i
    rw [dagger_id, Category.comp_id]
  · intro i j h
    exact absurd (Subsingleton.elim i j) h
  · rw [Fin.sum_univ_one, dagger_id, Category.comp_id]
  · intro i
    rw [coevaluation_comp_dagger, dagger_comp_evaluation]
  · rw [Fin.sum_univ_one, id_tensorHom_id, Category.comp_id]

/-! ### The states -/

/-- The quantum dimension is positive. -/
theorem dim_pos (p : UnitaryDual a) : 0 < p.dim := by
  rw [p.dim_eq_fpDim]
  exact FPdim_pos_of_not_isZero fun h => id_nonzero a (h.eq_of_src _ _)

/-- The other coevaluation has the same norm. -/
theorem coev'_comp_dagger (p : UnitaryDual a) :
    p.coev' ≫ dagger p.coev' = (p.dim : ℂ) • 𝟙 (𝟙_ C) := by
  rw [← p.balanced]
  exact coevaluation_comp_dagger p

/-- The pair has norm one. -/
theorem pairState_comp_dagger (p : UnitaryDual a) :
    pairState p ≫ dagger (pairState p) = 𝟙 (𝟙_ C) := by
  have h : p.coev ≫ dagger p.coev = (p.dim : ℂ) • 𝟙 (𝟙_ C) := coevaluation_comp_dagger p
  have hd := dim_pos p
  rw [pairState, dagger_smul, Linear.smul_comp, Linear.comp_smul, h, smul_smul, smul_smul,
    Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt hd.le, inv_mul_cancel₀ hd.ne', Complex.ofReal_one, one_smul]

/-- The pair in the other order has norm one. -/
theorem conjPairState_comp_dagger (p : UnitaryDual a) :
    conjPairState p ≫ dagger (conjPairState p) = 𝟙 (𝟙_ C) := by
  have hd := dim_pos p
  rw [conjPairState, dagger_smul, Linear.smul_comp, Linear.comp_smul, coev'_comp_dagger,
    smul_smul, smul_smul, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← mul_inv, Real.mul_self_sqrt hd.le, inv_mul_cancel₀ hd.ne', Complex.ofReal_one, one_smul]

omit [IsCStarFusion C] in
/-- A morphism from the vacuum is a unit state exactly when its norm is one. -/
theorem isUnitState_iff {X : C} (u : 𝟙_ C ⟶ X) : IsUnitState u ↔ u ≫ dagger u = 𝟙 (𝟙_ C) := by
  have := IsFusion.simple_unit ℂ C
  have h : u ≫ dagger u = (stateNormSq u : ℂ) • 𝟙 (𝟙_ C) := by
    rw [comp_dagger_eq_daggerInner_smul u u]
    congr 1
    exact (Complex.conj_eq_iff_re.1 (conj_daggerInner u u)).symm
  rw [h, IsUnitState]
  constructor
  · intro h1
    rw [h1, Complex.ofReal_one, one_smul]
  · intro h1
    have h2 := smul_id_injective ℂ (id_nonzero (𝟙_ C)) (h1.trans (one_smul ℂ _).symm)
    exact_mod_cast h2

/-- The pair is a unit state. -/
theorem isUnitState_pairState (p : UnitaryDual a) : IsUnitState (pairState p) :=
  (isUnitState_iff _).2 (pairState_comp_dagger p)

/-- The pair in the other order is a unit state. -/
theorem isUnitState_conjPairState (p : UnitaryDual a) : IsUnitState (conjPairState p) :=
  (isUnitState_iff _).2 (conjPairState_comp_dagger p)

/-- The coevaluation itself is a unit state only when the quantum dimension is `1`. -/
theorem isUnitState_coev_iff (p : UnitaryDual a) : IsUnitState p.coev ↔ p.dim = 1 := by
  have := IsFusion.simple_unit ℂ C
  have h : p.coev ≫ dagger p.coev = (p.dim : ℂ) • 𝟙 (𝟙_ C) := coevaluation_comp_dagger p
  rw [isUnitState_iff, h]
  constructor
  · intro h1
    have h2 := smul_id_injective ℂ (id_nonzero (𝟙_ C)) (h1.trans (one_smul ℂ _).symm)
    exact_mod_cast h2
  · intro h1
    rw [h1, Complex.ofReal_one, one_smul]

/-- Every unit state of total charge `0` of a particle and its antiparticle is the pair created from
the vacuum, up to a phase. -/
theorem exists_phase_smul_pairState (p : UnitaryDual a) (u : 𝟙_ C ⟶ a ⊗ p.dual)
    (hu : IsUnitState u) : ∃ z : ℂ, ‖z‖ = 1 ∧ u = z • pairState p := by
  have := IsFusion.simple_unit ℂ C
  let _ := exactPairing p
  have h0 : pairState p ≠ 0 := fun h => id_nonzero (𝟙_ C) (by
    rw [← pairState_comp_dagger p, h, Limits.zero_comp])
  obtain ⟨z, hz⟩ := (finrank_eq_one_iff_of_nonzero' (pairState p) h0).1
    (finrank_unit_hom_tensor_dual ℂ a p.dual) u
  refine ⟨z, ?_, hz.symm⟩
  have h1 := (isUnitState_iff u).1 hu
  rw [← hz, dagger_smul, Linear.smul_comp, Linear.comp_smul, pairState_comp_dagger, smul_smul,
    Complex.mul_conj] at h1
  have h2 := smul_id_injective ℂ (id_nonzero (𝟙_ C)) (h1.trans (one_smul ℂ _).symm)
  have h3 : Complex.normSq z = 1 := by exact_mod_cast h2
  rw [Complex.norm_def, h3, Real.sqrt_one]

/-- Finding a particle and its antiparticle with total charge `0` projects on the pair created from
the vacuum. -/
theorem chargeProj_unit_pair (p : UnitaryDual a) :
    chargeProj (SimpleClass.unit ℂ C) (a ⊗ p.dual) = dagger (pairState p) ≫ pairState p :=
  _root_.Anyon.chargeProj_unit_eq (exactPairing p) (pairState_comp_dagger p)

/-- The zigzag of the two pairs: the amplitude with which a particle passes from one pair to the
other is `1 / d`. -/
theorem pairState_zigzag (p : UnitaryDual a) :
    pairState p ▷ a ≫ (α_ a p.dual a).hom ≫ a ◁ dagger (conjPairState p) =
      ((p.dim⁻¹ : ℝ) : ℂ) • ((λ_ a).hom ≫ (ρ_ a).inv) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  rw [← p.zigzag, pairState, conjPairState, dagger_smul, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul,
    smul_smul, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (dim_pos p).le]

/-- The combined state from which teleportation starts holds the pair created from the vacuum. -/
theorem leftVacuumPairState_eq (p : UnitaryDual a) {t y : C} (ψ : t ⟶ y ⊗ a) :
    _root_.Anyon.leftVacuumPairState p ψ =
      ψ ≫ y ◁ ((λ_ a).inv ≫ pairState p ▷ a ≫ (α_ a p.dual a).hom) :=
  rfl

/-- The teleported state holds the pair in the other order. -/
theorem rightVacuumPairState_eq (p : UnitaryDual a) {t y : C} (ψ : t ⟶ y ⊗ a) :
    _root_.Anyon.rightVacuumPairState p ψ = ψ ≫ y ◁ ((ρ_ a).inv ≫ a ◁ conjPairState p) :=
  rfl

/-! ### Fibonacci anyons -/

open FSymbol.Fibonacci

attribute [local instance] Fib.isFusion Fib.isCStarFusion Fib.simple_tau

/-- The coevaluation of the pairing of two Fibonacci anyons is normalised. -/
theorem fibonacci_coevaluation (p : UnitaryDual (Fib.obj complexDatum 1)) :
    (exactPairing p).coevaluation' ≫ dagger (exactPairing p).coevaluation' =
      (p.dim : ℂ) • 𝟙 (𝟙_ (Fib complexDatum)) :=
  coevaluation_comp_dagger p

/-- The anyon `τ` has a unitary dual, and its coevaluation is not a unit state. -/
theorem fibonacci_coev :
    Nonempty (UnitaryDual (Fib.obj complexDatum 1)) ∧
      ∀ p : UnitaryDual (Fib.obj complexDatum 1), ¬ IsUnitState p.coev :=
  ⟨_root_.Anyon.nonempty_unitaryDual _, fun p h =>
    _root_.Anyon.UnitaryDual.dim_fibonacci_ne_one p ((isUnitState_coev_iff p).1 h)⟩

/-- A pair of Fibonacci anyons created from the vacuum is a unit state. -/
theorem fibonacci_pairState (p : UnitaryDual (Fib.obj complexDatum 1)) :
    pairState p ≫ dagger (pairState p) = 𝟙 (𝟙_ (Fib complexDatum)) :=
  pairState_comp_dagger p

/-- A pair of Fibonacci anyons in the other order is a unit state. -/
theorem fibonacci_conjPairState (p : UnitaryDual (Fib.obj complexDatum 1)) :
    conjPairState p ≫ dagger (conjPairState p) = 𝟙 (𝟙_ (Fib complexDatum)) :=
  conjPairState_comp_dagger p

end Published.Anyon

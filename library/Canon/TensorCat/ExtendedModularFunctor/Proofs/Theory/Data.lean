/-
The algebraic data of the surgery invariant of a modular category.
-/
import Canon.DGGPR.Proofs.NormalisedTrace
import Canon.DGGPR.Proofs.UniversalTQFT
import Canon.Lemmas.TensorCat.ModularityCriterion
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Theory.RegularIntegral

/-!
# The data of the surgery invariant of a modular category

A modular category over `ℂ` is a unimodular factorizable finite ribbon category, every object
is projective, the regular element is the integral and the normalised modified trace is the trace
of the ribbon structure.

## Main definitions

* `BordismPresentation.ModularFunctor.InvariantData θ`: coend, pairing, structure maps and trace
  with these properties.

## Main results

* `BordismPresentation.ModularFunctor.nonempty_invariantData`: a modular category has such data.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TensorCat

noncomputable section

namespace BordismPresentation.ModularFunctor

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]

omit [BraidedCategory C] in
/-- A fusion category is a finite tensor category. -/
theorem isFiniteTensorCategory_of_isFusion [IsFusion ℂ C] : IsFiniteTensorCategory ℂ C :=
  ⟨inferInstance, inferInstance⟩

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]

/-- The coend with its pairing, structure maps and trace, for which the regular element is the
integral and the trace is that of the ribbon structure `θ`. -/
structure InvariantData (θ : 𝟭 C ≅ 𝟭 C) [Fintype (TensorCat.SimpleClass C)] where
  /-- The coend. -/
  coend : C
  /-- Its legs. -/
  leg : ∀ X : C, X ⊗ (ᘁX : C) ⟶ coend
  /-- It is the coend of `X ⊗ ᘁX`. -/
  isCoend : IsDualCoend (𝟭 C) coend leg
  /-- The pairing. -/
  pairing : coend ⊗ coend ⟶ 𝟙_ C
  /-- It is the pairing of the coend. -/
  isPairing : IsLeftCoendPairing coend leg pairing
  /-- It is non-degenerate. -/
  isNondegenerate : IsNondegeneratePairing pairing
  /-- The product. -/
  mul : coend ⊗ coend ⟶ coend
  /-- It is the product of the coend. -/
  isMul : IsDualCoendMul (𝟭 C) isCoend mul
  /-- The counit. -/
  counit : coend ⟶ 𝟙_ C
  /-- It is the counit of the coend. -/
  isCounit : IsCoendCounit (𝟭 C) coend leg counit
  /-- The automorphism induced by the twist. -/
  twist : coend ≅ coend
  /-- It is the twist on the legs. -/
  leg_twist : ∀ X : C,
    leg X ≫ twist.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ leg X
  /-- The regular element is a nonzero integral. -/
  isIntegral : regularElement ℂ θ leg ≠ 0 ∧
    IsTwoSidedIntegral mul counit (regularElement ℂ θ leg)
  /-- The modified trace. -/
  modTrace : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ
  /-- It is a right trace. -/
  isTrace : ModifiedTrace.IsRightTrace θ (isProjective C) modTrace
  /-- It is the trace of the ribbon structure. -/
  trace_smul_id : ∀ (P : (isProjective C).FullSubcategory) (f : P.obj ⟶ P.obj),
    modTrace P f • 𝟙 (𝟙_ C) = ribbonTrace θ f
  /-- It is normalised at the cover of the unit. -/
  normalised : ∀ (P : C) (p : P ⟶ 𝟙_ C) (hp : IsUniversalProjectiveCover p) (L : P ⟶ P),
    leg P ≫ (λ_ coend).inv ≫ regularElement ℂ θ leg ▷ coend ≫ pairing =
      L ▷ (ᘁP : C) ≫ ε_ (ᘁP : C) P →
    modTrace ⟨P, hp.projective⟩ L = premodularDim ℂ θ

variable {θ : 𝟭 C ≅ 𝟭 C}

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The regular element of the data is a nonzero integral of the coend. -/
theorem InvariantData.isNonzeroIntegral [Fintype (TensorCat.SimpleClass C)]
    (I : InvariantData θ) :
    Lyubashenko.IsNonzeroIntegral I.isCoend (regularElement ℂ θ I.leg) :=
  ⟨I.isIntegral.1, I.mul, I.counit, I.isMul, I.isCounit, I.isIntegral.2⟩

/-- A modular category is unimodular. -/
theorem isDistinguishedInvertible_unit (h : IsModular ℂ θ) :
    IsDistinguishedInvertible (𝟙_ C) := by
  have := h.1.1
  obtain ⟨a, ha⟩ := (inferInstance : IsLocallyFinite ℂ C).abelian
  subst ha
  have := isFiniteTensorCategory_of_isTensor ℂ C
  have := IsFusion.simple_unit ℂ C
  exact isDistinguishedInvertible_unit_of_hasTrivialMugerCenter ℂ h.1.2
    ((isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter ℂ θ h.1
      fun X _ => IsLocallyFinite.bijective_algebraMap_end ℂ X).1 h).2

omit [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] in
/-- In a fusion category the identity of the unit is its projective cover. -/
theorem isUniversalProjectiveCover_id [IsFusion ℂ C] :
    IsUniversalProjectiveCover (𝟙 (𝟙_ C)) where
  projective := projective_of_isSemisimple_of_isLocallyFinite ℂ _
  epi := inferInstance
  exists_epi_fac g _ hg := ⟨g, hg, Category.comp_id g⟩

/-- **The data of the surgery invariant.** A modular category over `ℂ` has the coend data with
the regular element as integral and the trace of the ribbon structure. -/
theorem nonempty_invariantData [Fintype (TensorCat.SimpleClass C)] (h : IsModular ℂ θ) :
    Nonempty (InvariantData θ) := by
  have := h.1.1
  have h1 : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  have hC := isFiniteTensorCategory_of_isFusion (C := C)
  have hu := isDistinguishedInvertible_unit h
  obtain ⟨F, i, hF, w, m, ε, θF, hw, hm, hε, hθF⟩ := DGGPR.exists_coendPairingData hC h1 θ
  have hnd : IsNondegeneratePairing w := by
    obtain ⟨P, _, _, _, T, G, hG⟩ :=
      exists_isFactorizationFunctor (k := ℂ) (C := C) ⟨inferInstance⟩
    exact hG.isNondegeneratePairing_of_hasTrivialMugerCenter
      ((isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter ℂ θ h.1
        fun X _ => IsLocallyFinite.bijective_algebraMap_end ℂ X).1 h).2 hF hw.2
  obtain ⟨hR0, hR⟩ := isTwoSidedIntegral_regularElement hF h hC h1 hu hw hnd hm hε
  obtain ⟨t, ⟨ht, hN⟩, -⟩ := DGGPR.exists_normalisedTrace hC h1 h.1.2 hu hF hw hnd hm hε hR0 hR
    h.premodularDim_ne_zero
  have hone : isProjective C (𝟙_ C) := projective_of_isSemisimple_of_isLocallyFinite ℂ _
  have ht1 : t ⟨𝟙_ C, hone⟩ (𝟙 (𝟙_ C)) = 1 := by
    classical
    obtain ⟨L, hL⟩ := DGGPR.exists_loop (i := i)
      ((λ_ F).inv ≫ regularElement ℂ θ i ▷ F ≫ w) (𝟙_ C)
    have hval := hN (𝟙_ C) (𝟙 _) isUniversalProjectiveCover_id L hL
    obtain ⟨e⟩ := TensorCat.SimpleClass.nonempty_unit_out_iso (k := ℂ) (C := C)
    have hLid : L = premodularDim ℂ θ • 𝟙 (𝟙_ C) := by
      obtain ⟨G, -, hGΛ⟩ := DGGPR.exists_monodromyForm hw (TensorCat.SimpleClass.unit ℂ C).out
      obtain ⟨c, rfl⟩ := exists_smul_id_eq (IsFusion.unit_end (k := ℂ) (C := C)) L
      have hout := out_comp_form_regularElement h hw (TensorCat.SimpleClass.unit ℂ C)
      rw [if_pos rfl] at hout
      have hd : i (TensorCat.SimpleClass.unit ℂ C).out =
          e.hom ▷ (ᘁ(TensorCat.SimpleClass.unit ℂ C).out : C) ≫
            𝟙_ C ◁ (ᘁe.inv) ≫ i (𝟙_ C) := by
        have hdn : (e.inv ▷ (ᘁ(TensorCat.SimpleClass.unit ℂ C).out : C)) ≫
            i (TensorCat.SimpleClass.unit ℂ C).out = 𝟙_ C ◁ (ᘁe.inv) ≫ i (𝟙_ C) :=
          hF.1 e.inv
        rw [← hdn, ← comp_whiskerRight_assoc, e.hom_inv_id, id_whiskerRight, Category.id_comp]
      rw [hd] at hout
      simp only [Category.assoc] at hout
      rw [hL, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
        Category.id_comp, Linear.comp_smul, Linear.comp_smul, leftAdjointMate_comp_evaluation,
        ← comp_whiskerRight_assoc, e.hom_inv_id, id_whiskerRight, Category.id_comp] at hout
      have hne : ε_ (ᘁ(TensorCat.SimpleClass.unit ℂ C).out : C)
          (TensorCat.SimpleClass.unit ℂ C).out ≠ 0 := fun h0 =>
        id_nonzero (TensorCat.SimpleClass.unit ℂ C).out (by
          rw [← cancel_epi (ρ_ _).hom, comp_zero, Category.comp_id,
            show (ρ_ (TensorCat.SimpleClass.unit ℂ C).out).hom = _ ◁ η_ _ _ ≫ (α_ _ _ _).inv ≫
              ε_ (ᘁ(TensorCat.SimpleClass.unit ℂ C).out : C) _ ▷ _ ≫ (λ_ _).hom by simp, h0]
          simp)
      rw [smul_left_injective ℂ hne hout]
    rw [hLid, map_smul, smul_eq_mul] at hval
    exact mul_left_cancel₀ h.premodularDim_ne_zero (hval.trans (mul_one _).symm)
  refine ⟨⟨F, i, hF, w, hw, hnd, m, hm, ε, hε, θF, hθF, ⟨hR0, hR⟩, t, ht, fun P f => ?_, hN⟩⟩
  have hP' : isProjective C (𝟙_ C ⊗ P.obj) := projective_of_isSemisimple_of_isLocallyFinite ℂ _
  have hcyc := ht.2.2.1 P ⟨_, hP'⟩ (λ_ P.obj).inv ((λ_ P.obj).hom ≫ f)
  rw [Iso.inv_hom_id_assoc, Category.assoc] at hcyc
  rw [hcyc, ht.2.2.2 ⟨𝟙_ C, hone⟩ P.obj hP']
  have hpt : ModifiedTrace.rightPartialTrace θ P.obj
      ((λ_ P.obj).hom ≫ f ≫ (λ_ P.obj).inv) = ribbonTrace θ f := by
    rw [ribbonTrace_eq_braiding_comp_evaluation]
    dsimp only [ModifiedTrace.rightPartialTrace, ModifiedTrace.twistedEvaluation]
    calc _ = η_ P.obj P.objᘁ ≫ f ▷ P.objᘁ ≫ θ.hom.app P.obj ▷ P.objᘁ ≫
          (β_ P.obj P.objᘁ).hom ≫ ε_ P.obj P.objᘁ := by monoidal
      _ = _ := by simp
  rw [hpt]
  obtain ⟨c, hc⟩ := exists_smul_id_eq (IsFusion.unit_end (k := ℂ) (C := C)) (ribbonTrace θ f)
  rw [← hc, map_smul, ht1, smul_eq_mul, mul_one]

end BordismPresentation.ModularFunctor

end

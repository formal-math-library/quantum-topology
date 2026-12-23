import Canon.CategoryTheory.Monoidal.AlgebraObject.Braided
import Mathlib.Algebra.Category.FGModuleCat.Basic

universe u

open CategoryTheory MonoidalCategory BraidedCategory

namespace QT.Witnesses.CategoryTheory.Monoidal.AlgebraObject.Braided

section General

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- The evaluations `ev_V` satisfy the product formula of `F̄` with target `1`. -/
theorem leftEvaluation_mul (V W : C) [HasLeftDual V] [HasLeftDual W] :
    (ε_ (ᘁV) V ⊗ₘ ε_ (ᘁW) W) ≫ (λ_ (𝟙_ C)).hom =
      (α_ V (ᘁV) (W ⊗ (ᘁW))).hom ≫ V ◁ (β_ (ᘁV) (W ⊗ (ᘁW))).hom ≫
        V ◁ (α_ W (ᘁW) (ᘁV)).hom ≫ (α_ V W ((ᘁW) ⊗ (ᘁV))).inv ≫
        @ExactPairing.evaluation C _ _ _ (V ⊗ W)
          (@HasLeftDual.exact C _ _ _ hasLeftDualTensor) := by
  calc _ = 𝟙 _ ⊗≫ V ◁ ((ᘁV : C) ◁ ε_ (ᘁW) W ≫ (β_ (ᘁV : C) (𝟙_ C)).hom) ⊗≫
          ε_ (ᘁV) V := by
          rw [braiding_tensorUnit_right, tensorHom_def']; monoidal
    _ = 𝟙 _ ⊗≫ V ◁ ((β_ (ᘁV : C) (W ⊗ (ᘁW))).hom ≫ ε_ (ᘁW) W ▷ (ᘁV : C)) ⊗≫
          ε_ (ᘁV) V := by
          rw [braiding_naturality_right]
    _ = _ := by
          erw [ExactPairing.tensor_evaluation]; monoidal

omit [BraidedCategory C] in
/-- The evaluations `ev_V` satisfy the coproduct formula of `F̄` with `F̄ = 1`. -/
theorem leftEvaluation_comul (V : C) [HasLeftDual V] :
    ε_ (ᘁV) V ≫ (λ_ (𝟙_ C)).inv =
      (ρ_ V).inv ▷ (ᘁV) ≫ (V ◁ η_ (ᘁV) V) ▷ (ᘁV) ≫ (α_ V (ᘁV) V).inv ▷ (ᘁV) ≫
        (α_ (V ⊗ (ᘁV)) V (ᘁV)).hom ≫ (ε_ (ᘁV) V ⊗ₘ ε_ (ᘁV) V) := by
  calc _ = ((ρ_ V).inv ≫ (V ◁ η_ (ᘁV) V ≫ (α_ _ _ _).inv ≫ ε_ (ᘁV) V ▷ V) ≫ (λ_ V).hom) ▷ (ᘁV)
        ≫ ε_ (ᘁV) V ≫ (λ_ (𝟙_ C)).inv := by
          rw [ExactPairing.coevaluation_evaluation]; monoidal
    _ = _ := by rw [tensorHom_def]; monoidal

/-- The evaluations `ev_V` satisfy the co-R-matrix formula of `F̄` with target `1`. -/
theorem leftEvaluation_coR (V W : C) [HasLeftDual V] [HasLeftDual W] :
    (ε_ (ᘁV) V ⊗ₘ ε_ (ᘁW) W) ≫ (λ_ (𝟙_ C)).hom =
      (α_ V (ᘁV) (W ⊗ (ᘁW))).hom ≫ V ◁ (α_ (ᘁV) W (ᘁW)).inv ≫ V ◁ (β_ (ᘁV) W).hom ▷ (ᘁW) ≫
        V ◁ (α_ W (ᘁV) (ᘁW)).hom ≫ (α_ V W ((ᘁV) ⊗ (ᘁW))).inv ≫
        (β_ V W).hom ▷ ((ᘁV) ⊗ (ᘁW)) ≫
        @ExactPairing.evaluation C _ _ _ (W ⊗ V)
          (@HasLeftDual.exact C _ _ _ hasLeftDualTensor) := by
  calc _ = 𝟙 _ ⊗≫ (ε_ (ᘁV : C) V ▷ W ≫ (β_ (𝟙_ C) W).hom) ▷ (ᘁW : C) ⊗≫ ε_ (ᘁW) W := by
          rw [braiding_tensorUnit_left, tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ ((β_ (V ⊗ (ᘁV : C)) W).hom ≫ W ◁ ε_ (ᘁV : C) V) ▷ (ᘁW : C) ⊗≫ ε_ (ᘁW) W := by
          rw [braiding_naturality_left]
    _ = _ := by
          rw [braiding_tensor_left_hom]; erw [ExactPairing.tensor_evaluation]; monoidal

end General

section FGModuleCat

variable {k : Type u} [Field k]

/-- In `FGModuleCat k`, maps out of `V ⊗ A` are determined by their restrictions along the maps
`1 ⊗ A → V ⊗ A` given by vectors of `V`. -/
theorem ext_whiskerRight {A V M : FGModuleCat.{u} k} (u₁ u₂ : V ⊗ A ⟶ M)
    (h : ∀ f : 𝟙_ (FGModuleCat k) ⟶ V, f ▷ A ≫ u₁ = f ▷ A ≫ u₂) : u₁ = u₂ := by
  ext : 1
  apply TensorProduct.ext'
  intro v a
  have h1 := congrArg (fun φ => φ.hom.hom ((1 : k) ⊗ₜ a))
    (h (ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton k V v))))
  simp only [ObjectProperty.homMk, ObjectProperty.FullSubcategory.comp_hom,
    ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  erw [ModuleCat.MonoidalCategory.whiskerRight_apply, LinearMap.toSpanSingleton_apply,
    one_smul] at h1
  exact h1

variable (k)

/-- Lyubashenko's coend `F̄` of `FGModuleCat k`: the unit `1 = k`, with coend maps the
evaluations `ev_V : V ⊗ ᘁV → 1`; it is the trivial Hopf algebra `k` (counit `id`, coproduct
`λ⁻¹`; `λ` meets the co-R-matrix formula by `leftEvaluation_coR`, which is not a field).
See more: Korinman, Stated skein algebras and their representations (survey), Remark 4.12. -/
noncomputable def lyubashenkoCoendFGModuleCat :
    CategoryTheory.BraidedCategory.LyubashenkoCoend (FGModuleCat.{u} k) where
  X := 𝟙_ _
  ι V _ := ε_ (ᘁV) V
  dinatural V W _ _ f := leftAdjointMate_comp_evaluation f
  universal M g hg := by
    refine ⟨(ρ_ _).inv ≫ g (𝟙_ _), fun V _ => ?_, fun h' hh' => ?_⟩
    · refine ext_whiskerRight _ _ fun f => ?_
      rw [← hg _ _ f, ← leftAdjointMate_comp_evaluation_assoc f]
      change _ ≫ (ρ_ _).hom ≫ _ = _
      erw [Iso.hom_inv_id_assoc]
    · have h1 := hh' (𝟙_ _)
      change (ρ_ _).hom ≫ h' = _ at h1
      rw [← h1, Iso.inv_hom_id_assoc]
  mul := (λ_ _).hom
  mul_ι V W _ _ := leftEvaluation_mul V W
  one := (ρ_ _).inv ≫ (ρ_ _).hom
  one_eq := rfl
  one_mul := by monoidal
  mul_one := by monoidal
  mul_assoc := by monoidal
  counit := 𝟙 _
  ι_counit V _ := Category.comp_id _
  comul := (λ_ _).inv
  ι_comul V _ := leftEvaluation_comul V

end FGModuleCat

/-- Lyubashenko's coend `F̄ ≅ ℚ` of finite-dimensional rational vector spaces.
See more: Korinman, Stated skein algebras and their representations (survey), Remark 4.12. -/
noncomputable def lyubashenkoCoendRat :
    CategoryTheory.BraidedCategory.LyubashenkoCoend (FGModuleCat.{0} ℚ) :=
  lyubashenkoCoendFGModuleCat ℚ

end QT.Witnesses.CategoryTheory.Monoidal.AlgebraObject.Braided


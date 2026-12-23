import Canon.Lemmas.TensorCat.FRS.FGFrobenius
import Canon.Lemmas.TensorCat.FRS.GradedActions
import Canon.Models.KleinGroupAlgebra
import Canon.TensorCat.FRS.InductionBimodule
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Tests for induced bimodules

Bimodule morphisms are Mathlib's morphisms of bimodule objects; those from an algebra to itself
are given by the central elements.  The induced actions have the crossings of the sources, induce
back the bimodule at the unit and agree in a symmetric category.  For the trivial algebra the
multiplicity is that of the dual, and for the matrix algebra at the unit it is `1`.  For the group
algebra of the Klein group in a non-symmetric braiding it tells over from under on either side.
-/

namespace TensorCat.InductionBimoduleSanity

universe w v u

open CategoryTheory MonoidalCategory MonObj

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B M N : C} [MonObj A] [MonObj B]

/-- The bundled bimodule object. -/
def bundle (P : BimoduleStructure A B M) : Bimod (Mon.mk A) (Mon.mk B) where
  X := M
  actLeft := P.actLeft
  one_actLeft := P.one_actLeft
  left_assoc := P.mul_actLeft
  actRight := P.actRight
  actRight_one := P.actRight_one
  right_assoc := P.actRight_mul
  middle_assoc := P.actLeft_actRight

/-- The algebra as a bimodule over itself is Mathlib's regular bimodule object. -/
theorem bundle_self : bundle (BimoduleStructure.self A) = Bimod.regular (Mon.mk A) :=
  rfl

section Linear

variable (k : Type w) [Field k] [Preadditive C] [MonoidalPreadditive C] [Linear k C]
  [MonoidalLinear k C]

/-- The bimodule morphisms are the underlying morphisms of Mathlib's morphisms of bimodule
objects. -/
theorem mem_homSubmodule_iff_exists_hom (P : BimoduleStructure A B M)
    (Q : BimoduleStructure A B N) (f : M ⟶ N) :
    f ∈ P.homSubmodule k Q ↔ ∃ g : bundle P ⟶ bundle Q, g.hom = f := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨f, h1.symm, h2.symm⟩, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g.left_act_hom.symm, g.right_act_hom.symm⟩

/-- The identity is a bimodule morphism. -/
theorem id_mem_homSubmodule (P : BimoduleStructure A B M) : 𝟙 M ∈ P.homSubmodule k P :=
  ⟨by simp, by simp⟩

/-- A bimodule endomorphism of an algebra is multiplication by its value at the unit, on either
side, so it is given by a central element. -/
theorem eq_mul_of_mem_homSubmodule_self (f : A ⟶ A)
    (hf : f ∈ (BimoduleStructure.self A).homSubmodule k (BimoduleStructure.self A)) :
    f = (λ_ A).inv ≫ (η[A] ≫ f) ▷ A ≫ μ[A] ∧ f = (ρ_ A).inv ≫ A ◁ (η[A] ≫ f) ≫ μ[A] := by
  obtain ⟨h1, h2⟩ := hf
  change A ◁ f ≫ μ[A] = μ[A] ≫ f at h1
  change f ▷ A ≫ μ[A] = μ[A] ≫ f at h2
  constructor
  · rw [comp_whiskerRight, Category.assoc, h2, one_mul_assoc, Iso.inv_hom_id_assoc]
  · rw [whiskerLeft_comp, Category.assoc, h1, mul_one_assoc, Iso.inv_hom_id_assoc]

end Linear

variable [BraidedCategory C]

/-- The bimodule `U ⊗⁺ A ⊗⁻ V` of Fjelstad, Fuchs, Runkel and Schweigert: left crossing
`c_{U,A}⁻¹`, right crossing `c_{A,V}⁻¹`. -/
theorem induce_false_true (U V : C) :
    ((BimoduleStructure.self A).induce false true U V).actLeft =
        (α_ A (U ⊗ A) V).inv ≫ ((α_ A U A).inv ≫ (β_ U A).inv ▷ A ≫ (α_ U A A).hom ≫
          U ◁ μ[A]) ▷ V ∧
      ((BimoduleStructure.self A).induce false true U V).actRight =
        (α_ (U ⊗ A) V A).hom ≫ (U ⊗ A) ◁ (β_ A V).inv ≫ (α_ (U ⊗ A) A V).inv ≫
          ((α_ U A A).hom ≫ U ◁ μ[A]) ▷ V :=
  ⟨rfl, rfl⟩

/-- The opposite pair of crossings: left `c_{A,U}`, right `c_{V,A}`. -/
theorem induce_true_false (U V : C) :
    ((BimoduleStructure.self A).induce true false U V).actLeft =
        (α_ A (U ⊗ A) V).inv ≫ ((α_ A U A).inv ≫ (β_ A U).hom ▷ A ≫ (α_ U A A).hom ≫
          U ◁ μ[A]) ▷ V ∧
      ((BimoduleStructure.self A).induce true false U V).actRight =
        (α_ (U ⊗ A) V A).hom ≫ (U ⊗ A) ◁ (β_ V A).hom ≫ (α_ (U ⊗ A) A V).inv ≫
          ((α_ U A A).hom ≫ U ◁ μ[A]) ▷ V :=
  ⟨rfl, rfl⟩

/-- Induction by two units gives the bimodule back. -/
theorem induce_unit (s t : Bool) (P : BimoduleStructure A B M) :
    let e : (𝟙_ C ⊗ M) ⊗ 𝟙_ C ≅ M := ρ_ _ ≪≫ λ_ M
    A ◁ e.hom ≫ P.actLeft = (P.induce s t (𝟙_ C) (𝟙_ C)).actLeft ≫ e.hom ∧
      e.hom ▷ B ≫ P.actRight = (P.induce s t (𝟙_ C) (𝟙_ C)).actRight ≫ e.hom := by
  intro e
  have hl : (BraidedCategory.crossRightwards s A (𝟙_ C)).hom = (ρ_ A).hom ≫ (λ_ A).inv := by
    cases s <;> simp [BraidedCategory.crossRightwards, braiding_tensorUnit_right,
      braiding_inv_tensorUnit_left]
  have hr : (BraidedCategory.crossLeftwards t B (𝟙_ C)).hom = (λ_ B).hom ≫ (ρ_ B).inv := by
    cases t <;> simp [BraidedCategory.crossLeftwards, braiding_tensorUnit_left,
      braiding_inv_tensorUnit_right]
  constructor
  · simp only [e, BimoduleStructure.induce, BimoduleStructure.induceRight,
      BimoduleStructure.induceLeft, hl, Iso.trans_hom]
    monoidal
  · simp only [e, BimoduleStructure.induce, BimoduleStructure.induceRight,
      BimoduleStructure.induceLeft, hr, Iso.trans_hom]
    monoidal

end General

/-- In a symmetric category the crossings do not matter. -/
theorem induce_eq_of_symmetric {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] {A B M : C} [MonObj A] [MonObj B] (P : BimoduleStructure A B M)
    (s t s' t' : Bool) (U V : C) : P.induce s t U V = P.induce s' t' U V := by
  have hl : ∀ b, BraidedCategory.crossRightwards b A U = β_ A U := by
    intro b; cases b
    · exact Iso.ext (SymmetricCategory.braiding_swap_eq_inv_braiding U A).symm |>.trans rfl
    · rfl
  have hr : ∀ b, BraidedCategory.crossLeftwards b B V = β_ V B := by
    intro b; cases b
    · rfl
    · exact Iso.ext (SymmetricCategory.braiding_swap_eq_inv_braiding B V).symm |>.trans rfl
  simp only [BimoduleStructure.induce, BimoduleStructure.induceRight,
    BimoduleStructure.induceLeft, hl, hr]

section Multiplicity

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]

/-- For the trivial algebra all morphisms commute with the actions, so the multiplicity at
`(U, V)` is the dimension of the morphisms `U ⊗ V ⟶ 𝟙`. -/
theorem inductionMultiplicity_unit (s t : Bool) (U V : C) :
    inductionMultiplicity k s t (𝟙_ C) U V = Module.finrank k (U ⊗ V ⟶ 𝟙_ C) := by
  have h : ((BimoduleStructure.self (𝟙_ C)).induce s t U V).homSubmodule k
      (BimoduleStructure.self (𝟙_ C)) = ⊤ := by
    rw [eq_top_iff]
    rintro f -
    constructor
    · have h1 := ((BimoduleStructure.self (𝟙_ C)).induce s t U V).one_actLeft
      have h2 := (BimoduleStructure.self (𝟙_ C)).one_actLeft
      simp only [MonObj.one_def, id_whiskerRight, Category.id_comp] at h1 h2
      rw [h1, h2]
      simp
    · have h1 := ((BimoduleStructure.self (𝟙_ C)).induce s t U V).actRight_one
      have h2 := (BimoduleStructure.self (𝟙_ C)).actRight_one
      simp only [MonObj.one_def, MonoidalCategory.whiskerLeft_id, Category.id_comp] at h1 h2
      rw [h1, h2]
      simp
  rw [inductionMultiplicity, h, finrank_top]
  exact (Linear.homCongr k (whiskerRightIso (ρ_ U) V) (Iso.refl (𝟙_ C))).finrank_eq

/-- The multiplicity depends on the two objects only up to isomorphism. -/
theorem inductionMultiplicity_eq_of_iso (s t : Bool) (A : C) [MonObj A] {U U' V V' : C}
    (e : U ≅ U') (f : V ≅ V') :
    inductionMultiplicity k s t A U V = inductionMultiplicity k s t A U' V' := by
  let g : (U ⊗ A) ⊗ V ≅ (U' ⊗ A) ⊗ V' := tensorIso (whiskerRightIso e A) f
  have hU : ∀ {X Y : C} (a : X ⟶ Y), A ◁ a ≫ (BraidedCategory.crossRightwards s A Y).hom =
      (BraidedCategory.crossRightwards s A X).hom ≫ a ▷ A := by
    intro X Y a; cases s <;> simp [BraidedCategory.crossRightwards]
  have hV : ∀ {X Y : C} (a : X ⟶ Y), a ▷ A ≫ (BraidedCategory.crossLeftwards t A Y).hom =
      (BraidedCategory.crossLeftwards t A X).hom ≫ A ◁ a := by
    intro X Y a; cases t <;> simp [BraidedCategory.crossLeftwards]
  set P := (BimoduleStructure.self A).induce s t U V
  set P' := (BimoduleStructure.self A).induce s t U' V'
  set Q := (BimoduleStructure.self A).induceLeft s U
  set Q' := (BimoduleStructure.self A).induceLeft s U'
  have ha : A ◁ e.hom ▷ A ≫ Q'.actLeft = Q.actLeft ≫ e.hom ▷ A := by
    change A ◁ e.hom ▷ A ≫ (α_ A U' A).inv ≫ (BraidedCategory.crossRightwards s A U').hom ▷ A ≫
      (α_ U' A A).hom ≫ U' ◁ μ[A] = ((α_ A U A).inv ≫
      (BraidedCategory.crossRightwards s A U).hom ▷ A ≫ (α_ U A A).hom ≫ U ◁ μ[A]) ≫ e.hom ▷ A
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, hU,
      comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange]
    simp only [Category.assoc]
  have hb : e.hom ▷ A ▷ A ≫ Q'.actRight = Q.actRight ≫ e.hom ▷ A := by
    change e.hom ▷ A ▷ A ≫ (α_ U' A A).hom ≫ U' ◁ μ[A] =
      ((α_ U A A).hom ≫ U ◁ μ[A]) ≫ e.hom ▷ A
    rw [associator_naturality_left_assoc, ← whisker_exchange, Category.assoc]
  have hl : A ◁ g.hom ≫ P'.actLeft = P.actLeft ≫ g.hom := by
    change A ◁ g.hom ≫ (α_ A (U' ⊗ A) V').inv ≫ Q'.actLeft ▷ V' =
      ((α_ A (U ⊗ A) V).inv ≫ Q.actLeft ▷ V) ≫ g.hom
    simp only [g, tensorIso_hom, whiskerRightIso_hom, MonoidalCategory.tensorHom_def, whiskerLeft_comp,
      Category.assoc]
    rw [associator_inv_naturality_right_assoc, whisker_exchange,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, ha,
      comp_whiskerRight_assoc]
  have hr : g.hom ▷ A ≫ P'.actRight = P.actRight ≫ g.hom := by
    change g.hom ▷ A ≫ (α_ (U' ⊗ A) V' A).hom ≫ (U' ⊗ A) ◁
        (BraidedCategory.crossLeftwards t A V').hom ≫ (α_ (U' ⊗ A) A V').inv ≫
        Q'.actRight ▷ V' =
      ((α_ (U ⊗ A) V A).hom ≫ (U ⊗ A) ◁ (BraidedCategory.crossLeftwards t A V).hom ≫
        (α_ (U ⊗ A) A V).inv ≫ Q.actRight ▷ V) ≫ g.hom
    simp only [g, tensorIso_hom, whiskerRightIso_hom, MonoidalCategory.tensorHom_def, comp_whiskerRight,
      Category.assoc]
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, hV,
      whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc, whisker_exchange,
      associator_naturality_left_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hb,
      comp_whiskerRight_assoc]
  refine (LinearEquiv.ofSubmodules (Linear.homCongr k g (Iso.refl A))
    (P.homSubmodule k (BimoduleStructure.self A))
    (P'.homSubmodule k (BimoduleStructure.self A)) ?_).finrank_eq
  ext u
  simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [Linear.homCongr_apply, Iso.refl_hom, Category.comp_id]
      rw [← cancel_epi (A ◁ g.hom)]
      rw [reassoc_of% hl, Iso.hom_inv_id_assoc, ← whiskerLeft_comp_assoc, Iso.hom_inv_id_assoc, h1]
    · simp only [Linear.homCongr_apply, Iso.refl_hom, Category.comp_id]
      rw [← cancel_epi (g.hom ▷ A)]
      rw [reassoc_of% hr, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id_assoc, h2]
  · rintro ⟨h1, h2⟩
    refine ⟨g.hom ≫ u, ⟨?_, ?_⟩, by simp [Linear.homCongr_apply]⟩
    · rw [whiskerLeft_comp, Category.assoc, h1, reassoc_of% hl]
    · rw [comp_whiskerRight, Category.assoc, h2, reassoc_of% hr]

end Multiplicity

section Matrices

-- the matrix algebra as a monoid object
attribute [local instance] FGModuleCat.matrixFrobenius

/-- The bimodule endomorphisms of the matrix algebra are the scalars, so its multiplicity at the
unit is `1`. -/
theorem finrank_homSubmodule_matrix :
    Module.finrank ℚ
      ((@BimoduleStructure.self _ _ _ (FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))
        FGModuleCat.matrixFrobenius.toMonObj).homSubmodule ℚ
      (@BimoduleStructure.self _ _ _ (FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))
        FGModuleCat.matrixFrobenius.toMonObj)) = 1 := by
  rw [finrank_eq_one_iff']
  refine ⟨⟨𝟙 _, id_mem_homSubmodule ℚ _⟩, fun h => ?_, fun ⟨f, hf⟩ => ?_⟩
  · have h1 := congrArg (fun f => f.1.hom.hom (1 : Matrix (Fin 2) (Fin 2) ℚ)) h
    exact one_ne_zero (α := Matrix (Fin 2) (Fin 2) ℚ) h1
  · obtain ⟨h1, h2⟩ := hf
    have hl : ∀ a b : Matrix (Fin 2) (Fin 2) ℚ, a * f.hom.hom b = f.hom.hom (a * b) := fun a b =>
      congrArg (fun g => g.hom.hom (a ⊗ₜ[ℚ] b)) h1
    have hr : ∀ a b : Matrix (Fin 2) (Fin 2) ℚ, f.hom.hom a * b = f.hom.hom (a * b) := fun a b =>
      congrArg (fun g => g.hom.hom (a ⊗ₜ[ℚ] b)) h2
    have hc : ∀ a, Commute a (f.hom.hom (1 : Matrix (Fin 2) (Fin 2) ℚ)) := fun a => by
      rw [Commute, SemiconjBy, hl, hr, _root_.mul_one, _root_.one_mul]
    obtain ⟨c, hc'⟩ := Matrix.mem_range_scalar_iff_commute_single'.2 fun i j => hc _
    refine ⟨c, Subtype.ext (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun a => ?_)))⟩
    change c • a = f.hom.hom a
    rw [← _root_.one_mul a, ← hr, ← hc', _root_.one_mul]
    simp [Matrix.smul_eq_diagonal_mul]

/-- The multiplicity of the matrix algebra at the two units is `1`. -/
theorem inductionMultiplicity_matrix_unit :
    @inductionMultiplicity ℚ _ (FGModuleCat ℚ) _ _ _ _ _ _ _ false true
      (FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) FGModuleCat.matrixFrobenius.toMonObj
      (𝟙_ (FGModuleCat ℚ)) (𝟙_ (FGModuleCat ℚ)) = 1 := by
  let A := FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)
  let := FGModuleCat.matrixFrobenius.toMonObj
  let e : (𝟙_ (FGModuleCat ℚ) ⊗ A) ⊗ 𝟙_ (FGModuleCat ℚ) ≅ A := ρ_ _ ≪≫ λ_ A
  obtain ⟨hl, hr⟩ := induce_unit (A := A) (B := A) false true (BimoduleStructure.self A)
  change A ◁ e.hom ≫ _ = _ ≫ e.hom at hl
  change e.hom ▷ A ≫ _ = _ ≫ e.hom at hr
  rw [← finrank_homSubmodule_matrix]
  refine (LinearEquiv.ofSubmodules (Linear.homCongr ℚ e (Iso.refl A)) _ _ ?_).finrank_eq
  ext u
  simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
    simp only [Linear.homCongr_apply, Iso.refl_hom, Category.comp_id]
    refine ⟨?_, ?_⟩
    · rw [← cancel_epi (A ◁ e.hom)]
      rw [reassoc_of% hl, Iso.hom_inv_id_assoc, ← whiskerLeft_comp_assoc, Iso.hom_inv_id_assoc, h1]
    · rw [← cancel_epi (e.hom ▷ A)]
      rw [reassoc_of% hr, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id_assoc, h2]
  · rintro ⟨h1, h2⟩
    refine ⟨e.hom ≫ u, ⟨?_, ?_⟩, by simp [Linear.homCongr_apply]⟩
    · rw [whiskerLeft_comp, Category.assoc, h1, reassoc_of% hl]
    · rw [comp_whiskerRight, Category.assoc, h2, reassoc_of% hr]

end Matrices

section Values

open GradedAction

/-- Crossed under, `U` keeps its element, crossed over it is shifted by the degree of the algebra
element; `V` is shifted back when crossed over from the right and keeps its element otherwise. -/
theorem induce_crossed_values :
    let P := (BimoduleStructure.self group).induce false true torsor torsor
    let R := (BimoduleStructure.self group).induce true false torsor torsor
    P.actLeft.map ((1 : ZMod 3), (((0 : ZMod 3), (0 : ZMod 3)), (0 : ZMod 3))) =
        (((0 : ZMod 3), (1 : ZMod 3)), (0 : ZMod 3)) ∧
      P.actRight.map ((((0 : ZMod 3), (0 : ZMod 3)), (0 : ZMod 3)), (1 : ZMod 3)) =
        (((0 : ZMod 3), (1 : ZMod 3)), (2 : ZMod 3)) ∧
      R.actLeft.map ((1 : ZMod 3), (((0 : ZMod 3), (0 : ZMod 3)), (0 : ZMod 3))) =
        (((1 : ZMod 3), (1 : ZMod 3)), (0 : ZMod 3)) ∧
      R.actRight.map ((((0 : ZMod 3), (0 : ZMod 3)), (0 : ZMod 3)), (1 : ZMod 3)) =
        (((0 : ZMod 3), (1 : ZMod 3)), (0 : ZMod 3)) :=
  ⟨rfl, rfl, rfl, rfl⟩

end Values

section Crossings

open KleinGroupAlgebra PointedFusion
open scoped PointedFusion.HMat PointedFusion.GMat

/-- With `U` of degree `(0, 1)` crossed under and `V` of degree `(1, 0)` crossed over, both
crossings are trivial, so the morphism with all coefficients one spans the bimodule morphisms. -/
theorem inductionMultiplicity_klein_false_true :
    inductionMultiplicity ℂ false true algebra (line (0, 1)) (line (1, 0)) = 1 := by
  have hL : (BraidedCategory.crossRightwards false algebra (line (0, 1))).hom.1 =
      HMat.wperm (X := HMat.tensorObj algebra.X (line (0, 1)).X)
        (Y := HMat.tensorObj (line (0, 1)).X algebra.X) Prod.swap (fun _ => (1 : ℂ)) := by
    refine (braiding_inv_val _ _).trans (HMat.wperm_congr (fun _ => rfl) fun p => ?_)
    have h : ∀ a : K, form.b (0, 1) a = 1 := by decide
    exact (congrArg Int.cast (h p.1)).trans Int.cast_one
  have hR : (BraidedCategory.crossLeftwards true algebra (line (1, 0))).hom.1 =
      HMat.wperm (X := HMat.tensorObj (line (1, 0)).X algebra.X)
        (Y := HMat.tensorObj algebra.X (line (1, 0)).X) Prod.swap (fun _ => (1 : ℂ)) := by
    refine (braiding_inv_val _ _).trans (HMat.wperm_congr (fun _ => rfl) fun p => ?_)
    have h : ∀ a : K, form.b a (1, 0) = 1 := by decide
    exact (congrArg Int.cast (h p.2)).trans Int.cast_one
  have hspan : ((BimoduleStructure.self algebra).induce false true (line (0, 1))
      (line (1, 0))).homSubmodule ℂ (BimoduleStructure.self algebra) =
        Submodule.span ℂ {total (0, 1) (1, 0)} := by
    refine le_antisymm (fun f hf => ?_) ?_
    · refine Submodule.mem_span_singleton.2 ⟨coeff f 0, hom_ext_coeff fun a => ?_⟩
      rw [coeff_smul, coeff_total, _root_.mul_one]
      have h := coeff_mul_left (w := fun _ => 1) hL hf.1 a 0
      rwa [_root_.one_mul, add_zero] at h
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact total_commutes hL hR
  rw [inductionMultiplicity, hspan, finrank_span_singleton (total_ne_zero _ _)]

/-- With both crossed over, the left crossing has a sign, so no bimodule morphism is left. -/
theorem inductionMultiplicity_klein_true_true :
    inductionMultiplicity ℂ true true algebra (line (0, 1)) (line (1, 0)) = 0 := by
  have h0 : ((BimoduleStructure.self algebra).induce true true (line (0, 1))
      (line (1, 0))).homSubmodule ℂ (BimoduleStructure.self algebra) = ⊥ := by
    rw [eq_bot_iff]
    intro f hf
    have hl : ∀ a b : K, coeff f b = (form.b a (0, 1) : ℂ) * coeff f (a + b) :=
      coeff_mul_left (L := β_ algebra (line (0, 1))) (w := fun a => GMat.bc form a (0, 1)) rfl hf.1
    have hr : ∀ a b : K, coeff f b = (form.b a (1, 0) : ℂ) * coeff f (b + a) :=
      coeff_mul_right (R := (β_ algebra (line (1, 0))).symm)
        (w := fun a => GMat.bc form a (1, 0)) (braiding_inv_val _ _) hf.2
    have hb : ∀ a : K, form.b a (1, 0) = 1 := by decide
    have h1 : ∀ a : K, coeff f a = coeff f 0 := fun a => by
      have h := hr a 0
      rw [hb a, Int.cast_one, _root_.one_mul, zero_add] at h
      exact h.symm
    have h2 : coeff f 0 = 0 := by
      have h := hl (1, 0) 0
      rw [show form.b ((1, 0) : K) (0, 1) = -1 by decide, h1 ((1, 0) + 0)] at h
      push_cast at h
      linear_combination h / 2
    refine Submodule.mem_bot ℂ |>.2 (hom_ext_coeff fun a => ?_)
    rw [h1, h2]
    rfl
  rw [inductionMultiplicity, h0, finrank_bot]

end Crossings

end TensorCat.InductionBimoduleSanity

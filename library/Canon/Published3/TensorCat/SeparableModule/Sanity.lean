/-
Tests for separable module categories and separable bimodule categories.
-/
import Canon.Lemmas.Bimod.LeftModSemisimple
import Canon.Lemmas.DefectTQFT.DualNumberNotSemisimple
import Canon.Lemmas.FusionFieldTheory.Converse.UniversalObject
import Canon.Lemmas.FurtherNotions.TensorCat.SeparableBimodule
import Canon.Published3.TensorCat.SeparableModule
import Canon.TensorCat.Basic.Sanity
import Canon.TensorCat.ModuleEquivalent.Sanity
import Canon.TensorCat.SeparableAlgebra.Sanity

/-!
# Tests for separable module categories

* A monoidal category acting on itself, from the left or from the right, is separable.
* Over a fusion category a separable module category is semisimple, and over a separable tensor
  category the separable ones among the finite module categories are exactly the semisimple ones.
* The modules over the dual numbers are a module category over the finite-dimensional vector
  spaces that is not separable, on either side.
* A finite semisimple tensor category `C` over a perfect field is separable exactly when the
  bimodule category `C` from `C ⊠ Cᵐᵒᵖ` to the vector spaces is separable.
* The representations of the group of order two over the field with two elements, as a bimodule
  category with vector spaces on one side, are separable on one side only.
-/

namespace Published3.SeparableModuleSanity

open CategoryTheory MonoidalCategory MonObj TensorCat
open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

section Regular

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- A linear monoidal category acting on itself from the left is separable. -/
theorem left_regular : IsSeparableLeftModuleCategory k C C := by
  obtain ⟨F, hF, hadd, hlin, heq⟩ :=
    ModuleEquivalentSanity.isModuleEquivalent_rightMod_unit k C
  let _ : F.asEquivalence.functor.LeftLinear C := hF
  have : F.asEquivalence.functor.Additive := hadd
  have : F.asEquivalence.functor.Linear k := hlin
  exact ⟨⟨𝟙_ C⟩, isSeparableAlgebra_trivial, F.asEquivalence.inverse,
    inverseLeftLinear F.asEquivalence, Equivalence.inverse_additive _,
    Equivalence.inverseLinear k _, inferInstance⟩

/-- A linear monoidal category acting on itself from the right is separable. -/
theorem right_regular : IsSeparableRightModuleCategory k C C := by
  let N (X : C) : Mod C (𝟙_ C) := ⟨X⟩
  let F : C ⥤ Mod C (𝟙_ C) :=
    { obj := N
      map := fun f => Mod.Hom.mk' (M := N _) (N := N _) f (leftUnitor_naturality f).symm
      map_id := fun _ => Mod.hom_ext _ _ rfl
      map_comp := fun _ _ => Mod.hom_ext _ _ rfl }
  have hact (X d : C) : (α_ (𝟙_ C) X d).inv ≫ (λ_ X).hom ▷ d = (λ_ (X ⊗ d)).hom := by
    monoidal
  let _ : F.RightLinear C :=
    { μᵣ := fun X d => Mod.Hom.mk' (M := N X ⊙ᵣ d) (N := N (X ⊗ d)) (𝟙 (X ⊗ d)) (by
        change ((α_ (𝟙_ C) X d).inv ≫ (λ_ X).hom ▷ d) ≫ 𝟙 _ = 𝟙_ C ◁ 𝟙 _ ≫ (λ_ (X ⊗ d)).hom
        rw [hact]; simp)
      δᵣ := fun X d => Mod.Hom.mk' (M := N (X ⊗ d)) (N := N X ⊙ᵣ d) (𝟙 (X ⊗ d)) (by
        change (λ_ (X ⊗ d)).hom ≫ 𝟙 _ = 𝟙_ C ◁ 𝟙 _ ≫ (α_ (𝟙_ C) X d).inv ≫ (λ_ X).hom ▷ d
        rw [hact]; simp)
      μᵣ_naturality_right := fun _ _ _ _ =>
        Mod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)
      μᵣ_naturality_left := fun _ _ =>
        Mod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)
      μᵣ_associativity := fun X d d' => Mod.hom_ext _ _ (by
        change 𝟙 _ ≫ (α_ X d d').inv = (α_ X d d').inv ≫ 𝟙 (X ⊗ d) ▷ d' ≫ 𝟙 _
        simp)
      μᵣ_unitality := fun _ => Mod.hom_ext _ _ (Category.id_comp _).symm
      δᵣ_naturality_right := fun _ _ _ _ =>
        Mod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)
      δᵣ_naturality_left := fun _ _ =>
        Mod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)
      δᵣ_associativity := fun X d d' => Mod.hom_ext _ _ (by
        change 𝟙 _ ≫ (α_ X d d').inv = (α_ X d d').inv ≫ 𝟙 _ ≫ 𝟙 (X ⊗ d) ▷ d'
        simp)
      δᵣ_unitality_inv := fun _ => Mod.hom_ext _ _ (Category.comp_id _).symm
      μᵣ_comp_δᵣ := fun _ _ => Mod.hom_ext _ _ (Category.comp_id _)
      δᵣ_comp_μᵣ := fun _ _ => Mod.hom_ext _ _ (Category.comp_id _) }
  have : F.Full := ⟨fun f => ⟨f.hom, Mod.hom_ext _ _ rfl⟩⟩
  have : F.Faithful := ⟨fun h => congrArg Mod.Hom.hom h⟩
  have hsmul (Y : Mod C (𝟙_ C)) : Y.mod.smul = (λ_ Y.X).hom := by
    have h : 𝟙 (𝟙_ C) ▷ Y.X ≫ Y.mod.smul = (λ_ Y.X).hom := Y.mod.one_smul
    rwa [id_whiskerRight, Category.id_comp] at h
  have : F.EssSurj := ⟨fun Y => ⟨Y.X, ⟨{
    hom := Mod.Hom.mk' (M := N Y.X) (N := Y) (𝟙 Y.X) (by
      change (λ_ Y.X).hom ≫ 𝟙 _ = 𝟙_ C ◁ 𝟙 _ ≫ Y.mod.smul
      rw [hsmul Y]
      simp)
    inv := Mod.Hom.mk' (M := Y) (N := N Y.X) (𝟙 Y.X) (by
      change Y.mod.smul ≫ 𝟙 _ = 𝟙_ C ◁ 𝟙 _ ≫ (λ_ Y.X).hom
      rw [hsmul Y]
      simp)
    hom_inv_id := Mod.hom_ext _ _ (Category.comp_id _)
    inv_hom_id := Mod.hom_ext _ _ (Category.comp_id _) }⟩⟩⟩
  exact ⟨⟨𝟙_ C⟩, isSeparableAlgebra_trivial, F, inferInstance,
    ⟨fun {_ _ _ _} => Mod.hom_ext _ _ rfl⟩, ⟨fun {_ _} _ _ => Mod.hom_ext _ _ rfl⟩, {}⟩

end Regular

section Semisimple

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {M : Type u}
  [Category.{v} M] [Preadditive M] [Linear k M]

/-- A separable left module category over a fusion category is semisimple. -/
theorem isSemisimple_of_left [IsFusion k C] [MonoidalLeftAction C M]
    (h : IsSeparableLeftModuleCategory k C M) : IsSemisimple M := by
  obtain ⟨A, hA, F, -, -, -, heq⟩ := h
  have := RightMod.isSemisimple_of_isSeparableAlgebra k hA
  exact IsSemisimple.of_isEquivalence F.inv

/-- A separable right module category over a multifusion category is semisimple. -/
theorem isSemisimple_of_right [IsMultifusion k C] [MonoidalRightAction C M]
    (h : IsSeparableRightModuleCategory k C M) : IsSemisimple M := by
  obtain ⟨B, hB, F, -, -, -, heq⟩ := h
  have := _root_.Bimod.isSemisimple_leftMod k hB
  exact IsSemisimple.of_isEquivalence F.inv

/-- Over a separable fusion category the separable ones among the finite left module categories
are the semisimple ones. -/
theorem left_iff_isSemisimple [IsFusion k C] (hC : IsSeparable k C) [MonoidalLeftAction C M]
    [IsFiniteAbelian k M]
    (hact : IsRightExactBilinear k (MonoidalLeftAction.curriedAction C M)) :
    IsSeparableLeftModuleCategory k C M ↔ IsSemisimple M :=
  ⟨isSemisimple_of_left, fun _ =>
    FurtherNotions.SeparableBimodule.exists_isSeparableAlgebra_isModuleEquivalent hC hact⟩

/-- Over a separable tensor category the separable ones among the finite right module categories
are the semisimple ones. -/
theorem right_iff_isSemisimple (hC : IsSeparable k C) [MonoidalRightAction C M]
    [IsFiniteAbelian k M]
    (hact : IsRightExactBilinear k (MonoidalRightAction.curriedAction C M)) :
    IsSeparableRightModuleCategory k C M ↔ IsSemisimple M :=
  ⟨fun h => have := hC.2.1; isSemisimple_of_right h, fun _ =>
    FurtherNotions.SeparableBimodule.exists_isSeparableAlgebra_leftMod hC hact⟩

end Semisimple

section Bimodule

open FinTensorCat

variable {k : Type w} [Field k]

/-- A finite tensor category as a bimodule category over itself is separable. -/
theorem bimodule_regular (C : FinTensorCat.{w, v, u} k) :
    IsSeparableBimoduleCategory (FinBimodCat.regular C) :=
  ⟨left_regular k C.carrier, right_regular k C.carrier⟩

/-- A finite semisimple tensor category `C` over a perfect field is separable exactly when the
bimodule category `C` from `C ⊠ Cᵐᵒᵖ` to the vector spaces is separable. -/
theorem bimodule_evaluation_iff [PerfectField k] {C E : FinTensorCat.{w, w, w + 1} k}
    (hC : IsSemisimple C.carrier) (P : Product C C.mop E) :
    IsSeparableBimoduleCategory P.evaluation ↔ IsSeparable k C.carrier :=
  (FurtherNotions.SeparableBimodule.isSeparable_iff_evaluation hC P).symm

end Bimodule

section Commutative

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {A : C}
  [MonObj A] [IsCommMonObj A]

open BraidedCategory

/-- A left action of a commutative algebra, moved to the right by the braiding, is associative. -/
theorem braiding_smul_assoc (X : C) (a : A ⊗ X ⟶ X)
    (hm : μ[A] ▷ X ≫ a = (α_ A A X).hom ≫ A ◁ a ≫ a) :
    X ◁ μ[A] ≫ (β_ X A).hom ≫ a =
      (α_ X A A).inv ≫ ((β_ X A).hom ≫ a) ▷ A ≫ (β_ X A).hom ≫ a := by
  have hc : (β_ A A).hom ▷ X ≫ (α_ A A X).hom ≫ A ◁ a ≫ a = (α_ A A X).hom ≫ A ◁ a ≫ a := by
    rw [← hm, ← comp_whiskerRight_assoc, IsCommMonObj.mul_comm]
  rw [braiding_naturality_right_assoc, hm, comp_whiskerRight_assoc,
    braiding_naturality_left_assoc, braiding_tensor_right_hom, braiding_tensor_left_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [hc, Iso.inv_hom_id_assoc]

/-- The left modules over a commutative algebra are equivalent to the right ones. -/
theorem exists_mod_equivalence : ∃ F : Mod C A ⥤ RightMod A, F.IsEquivalence := by
  let F : Mod C A ⥤ RightMod A :=
    { obj := fun Y =>
        { X := Y.X
          act := (β_ Y.X A).hom ≫ Y.mod.smul
          act_one := by
            have h : η[A] ▷ Y.X ≫ Y.mod.smul = (λ_ Y.X).hom := Y.mod.one_smul
            rw [braiding_naturality_right_assoc, h, braiding_leftUnitor]
          act_mul := braiding_smul_assoc Y.X Y.mod.smul Y.mod.mul_smul }
      map := fun {Y Y'} f => ⟨f.hom, by
        have h : Y.mod.smul ≫ f.hom = A ◁ f.hom ≫ Y'.mod.smul := f.isModHom.smul_hom
        rw [Category.assoc, h, braiding_naturality_left_assoc]⟩ }
  have : F.Faithful := ⟨fun h => Mod.hom_ext _ _ (congrArg Subtype.val h)⟩
  have : F.Full := ⟨fun {Y Y'} g => ⟨Mod.Hom.mk' g.1 (by
    have h : ((β_ Y.X A).hom ≫ Y.mod.smul) ≫ g.1 =
      g.1 ▷ A ≫ (β_ Y'.X A).hom ≫ Y'.mod.smul := g.2
    rw [Category.assoc, braiding_naturality_left_assoc] at h
    exact (cancel_epi _).1 h), rfl⟩⟩
  have : F.EssSurj := ⟨fun M =>
    let Y : Mod C A :=
      { X := M.X
        mod :=
          { smul := (β_ A M.X).hom ≫ M.act
            one_smul := M.lact_one
            mul_smul := M.lact_mul } }
    have h : (β_ M.X A).hom ≫ (β_ A M.X).hom ≫ M.act = M.act := by
      rw [SymmetricCategory.symmetry_assoc]
    ⟨Y, ⟨{
      hom := ⟨𝟙 M.X, by
        change ((β_ M.X A).hom ≫ (β_ A M.X).hom ≫ M.act) ≫ 𝟙 M.X = 𝟙 M.X ▷ A ≫ M.act
        rw [h, id_whiskerRight, Category.id_comp, Category.comp_id]⟩
      inv := ⟨𝟙 M.X, by
        change M.act ≫ 𝟙 M.X = 𝟙 M.X ▷ A ≫ (β_ M.X A).hom ≫ (β_ A M.X).hom ≫ M.act
        rw [h, id_whiskerRight, Category.id_comp, Category.comp_id]⟩
      hom_inv_id := RightMod.hom_ext (Category.comp_id _)
      inv_hom_id := RightMod.hom_ext (Category.comp_id _) }⟩⟩⟩
  exact ⟨F, {}⟩

end Commutative

section Examples

/-- Non-example. The right modules over the dual numbers are a left module category over the
finite-dimensional rational vector spaces that is not separable. -/
theorem exists_not_left : ∃ (A : FGModuleCat.{0} ℚ) (_ : MonObj A),
    ¬ IsSeparableLeftModuleCategory ℚ (FGModuleCat.{0} ℚ) (RightMod A) :=
  have := fgModuleCat_isFusion (k := ℚ)
  ⟨_, DefectTQFT.DualNumbers.monObj, fun h =>
    DefectTQFT.DualNumbers.rightMod_not_isSemisimple (isSemisimple_of_left h)⟩

/-- Non-example. The left modules over the dual numbers are a right module category over the
finite-dimensional rational vector spaces that is not separable. -/
theorem exists_not_right : ∃ (B : FGModuleCat.{0} ℚ) (_ : MonObj B),
    ¬ IsSeparableRightModuleCategory ℚ (FGModuleCat.{0} ℚ) (Mod (FGModuleCat.{0} ℚ) B) := by
  have := fgModuleCat_isFusion (k := ℚ)
  let _ := DefectTQFT.DualNumbers.monObj
  have : IsCommMonObj DefectTQFT.DualNumbers.algebra :=
    ⟨ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext'
      fun (a b : DualNumber ℚ) => (mul_comm b a : b * a = a * b)))⟩
  refine ⟨_, DefectTQFT.DualNumbers.monObj, fun h => ?_⟩
  obtain ⟨F, hF⟩ := exists_mod_equivalence (A := DefectTQFT.DualNumbers.algebra)
  have := isSemisimple_of_right h
  exact DefectTQFT.DualNumbers.rightMod_not_isSemisimple (IsSemisimple.of_isEquivalence F)

/-- The finite-dimensional representations of the group of order two over the field with two
elements, a finite tensor category that is not semisimple. -/
noncomputable def repTwo : FinTensorCat.{0, 0, 1} (ZMod 2) where
  carrier := FDRep (ZMod 2) (Multiplicative (ZMod 2))
  isFiniteAbelian := BasicSanity.isFiniteAbelian_fdRep_cyclicTwo (ZMod 2)
  tensor_bilinear := isRightExactBilinear_curriedTensor_of_rigid (ZMod 2) _
    (BasicSanity.isTensor_fdRep (ZMod 2) (Multiplicative (ZMod 2))).rigid
  rigid := (BasicSanity.isTensor_fdRep (ZMod 2) (Multiplicative (ZMod 2))).rigid

/-- The category `repTwo` is not semisimple. -/
theorem not_isSemisimple_repTwo : ¬ IsSemisimple repTwo.carrier :=
  BasicSanity.not_isSemisimple_fdRep_cyclicTwo (ZMod 2)

/-- Some bimodule category is separable as a left module category and not separable. -/
theorem exists_left_not_bimodule :
    ∃ (C D : FinTensorCat.{0, 0, 1} (ZMod 2)) (M : FinBimodCat (ZMod 2) C D),
      IsSeparableLeftModuleCategory (ZMod 2) C.carrier M.carrier ∧
        ¬ IsSeparableBimoduleCategory M :=
  ⟨repTwo, FinTensorCat.vect (ZMod 2), FusionFieldTheory.regularVect repTwo,
    left_regular (ZMod 2) repTwo.carrier, fun h =>
      have : IsFusion (ZMod 2) (FinTensorCat.vect (ZMod 2)).carrier := fgModuleCat_isFusion
      not_isSemisimple_repTwo
        (isSemisimple_of_right (M := (FusionFieldTheory.regularVect repTwo).carrier) h.2)⟩

/-- Some bimodule category is separable as a right module category and not separable. -/
theorem exists_right_not_bimodule :
    ∃ (C D : FinTensorCat.{0, 0, 1} (ZMod 2)) (M : FinBimodCat (ZMod 2) C D),
      IsSeparableRightModuleCategory (ZMod 2) D.carrier M.carrier ∧
        ¬ IsSeparableBimoduleCategory M :=
  ⟨FinTensorCat.vect (ZMod 2), repTwo, FusionFieldTheory.vectRegular repTwo,
    right_regular (ZMod 2) repTwo.carrier, fun h =>
      have : IsFusion (ZMod 2) (FinTensorCat.vect (ZMod 2)).carrier := fgModuleCat_isFusion
      not_isSemisimple_repTwo
        (isSemisimple_of_left (M := (FusionFieldTheory.vectRegular repTwo).carrier) h.1)⟩

end Examples

end Published3.SeparableModuleSanity

import Canon.CategoryTheory.Monoidal.Module.Opposite
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.VecFusion
import Canon.TensorCat.ModuleCategory
import Canon.TensorCat.RightModule.LeftAction
import Canon.TensorCat.RightModule.Sanity

/-!
# Tests for the action on right modules

* the action tensors underlying objects, acts through the second factor and has the associator
  and the unitor of the category as constraints;
* it takes the free module on `X` and `c` to the free module on `c ⊗ X`;
* forgetting the action of the algebra is a module functor;
* it agrees with the action on Mathlib's modules over the opposite algebra;
* it is bilinear over every ring of scalars of a linear category;
* over a matrix algebra `X ⊗ X*` the modules `Z ⊗ X*` form a module functor from the regular
  module category, and `X` acting doubles their dimension for `X = ℚ²`;
* the maps out of `Z ⊙ A` are the morphisms out of `Z`;
* it is not the trivial action;
* in the toric code the magnetic line moves the free module `𝟙 ⊕ e`, which is local, to one that
  is not local, and the electric line moves it to a local one.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonObj

namespace TensorCat.RightMod.LeftActionSanity

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]

/-- The object, the action of the algebra and the two constraints. -/
theorem components (c c' : C) (M : RightMod A) :
    (c ⊙ₗ M).X = c ⊗ M.X ∧ HEq (c ⊙ₗ M).act ((α_ c M.X A).hom ≫ c ◁ M.act) ∧
      HEq (αₗ c c' M).hom.1 (α_ c c' M.X).hom ∧ HEq (λₗ[C] M).hom.1 (λ_ M.X).hom :=
  ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- The action instance has this object. -/
theorem leftAction_obj (c : C) (M : RightMod A) :
    ((leftAction A).toMonoidalLeftActionStruct.actionObj c M).X = c ⊗ M.X :=
  rfl

/-- Morphisms of both kinds act by whiskering. -/
theorem components_hom {c c' : C} (f : c ⟶ c') {M N : RightMod A} (g : M ⟶ N) :
    HEq (f ⊵ₗ M).1 (f ▷ M.X) ∧ HEq (c ⊴ₗ g).1 (c ◁ g.1) :=
  ⟨HEq.rfl, HEq.rfl⟩

/-- An object and the free module on `X` give the free module on the tensor product. -/
theorem exists_iso_free (c X : C) :
    ∃ e : c ⊙ₗ free A X ≅ free A (c ⊗ X), HEq e.hom.1 (α_ c X A).inv := by
  have h₁ : (c ⊙ₗ free A X).act ≫ (α_ c X A).inv =
      (α_ c X A).inv ▷ A ≫ (free A (c ⊗ X)).act := by
    change ((α_ c (X ⊗ A) A).hom ≫ c ◁ ((α_ X A A).hom ≫ X ◁ μ[A])) ≫ (α_ c X A).inv =
      (α_ c X A).inv ▷ A ≫ (α_ (c ⊗ X) A A).hom ≫ (c ⊗ X) ◁ μ[A]
    monoidal
  have h₂ : (free A (c ⊗ X)).act ≫ (α_ c X A).hom =
      (α_ c X A).hom ▷ A ≫ (c ⊙ₗ free A X).act := by
    change ((α_ (c ⊗ X) A A).hom ≫ (c ⊗ X) ◁ μ[A]) ≫ (α_ c X A).hom =
      (α_ c X A).hom ▷ A ≫ (α_ c (X ⊗ A) A).hom ≫ c ◁ ((α_ X A A).hom ≫ X ◁ μ[A])
    monoidal
  exact ⟨⟨⟨_, h₁⟩, ⟨_, h₂⟩, hom_ext (α_ c X A).inv_hom_id, hom_ext (α_ c X A).hom_inv_id⟩,
    HEq.rfl⟩

/-- Forgetting the action of the algebra is a module functor to the regular module category. -/
theorem nonempty_leftLinear_forget : Nonempty ((forget A).LeftLinear C) :=
  ⟨{ μₗ := fun c M => 𝟙 (c ⊗ M.X)
     δₗ := fun c M => 𝟙 (c ⊗ M.X)
     μₗ_naturality_left := fun f M => (Category.comp_id _).trans (Category.id_comp _).symm
     μₗ_naturality_right := fun c _ _ g => (Category.comp_id _).trans (Category.id_comp _).symm
     μₗ_associativity := fun c c' M => by
       change 𝟙 _ ≫ (α_ c c' M.X).hom = (α_ c c' M.X).hom ≫ c ◁ 𝟙 _ ≫ 𝟙 _
       simp
     μₗ_unitality := fun M => (Category.id_comp _).symm
     δₗ_naturality_left := fun f M => (Category.comp_id _).trans (Category.id_comp _).symm
     δₗ_naturality_right := fun c _ _ g => (Category.comp_id _).trans (Category.id_comp _).symm
     δₗ_associativity := fun c c' M => by
       change 𝟙 _ ≫ (α_ c c' M.X).hom = (α_ c c' M.X).hom ≫ 𝟙 _ ≫ c ◁ 𝟙 _
       simp
     δₗ_unitality_inv := fun M => (Category.comp_id _).symm
     μₗ_comp_δₗ := fun c M => Category.comp_id _
     δₗ_comp_μₗ := fun c M => Category.comp_id _ }⟩

open MonoidalOpposite in
open scoped CategoryTheory.RightMod in
/-- The same module category as Mathlib's modules over the opposite algebra with their action. -/
theorem exists_equivalence_mod_mop :
    ∃ F : RightMod A ⥤ CategoryTheory.RightMod C A, F.IsEquivalence ∧
      (∀ M, Nonempty ((F.obj M).X ≅ M.X)) ∧ Nonempty (F.LeftLinear C) := by
  let F : RightMod A ⥤ CategoryTheory.RightMod C A :=
    { obj := fun M =>
        letI : ModObj (mop A) M.X :=
          { smul := M.act
            one_smul := M.act_one
            mul_smul := M.act_mul }
        ⟨M.X⟩
      map := fun f => Mod.Hom.mk' f.1 f.2
      map_id := fun M => Mod.hom_ext _ _ rfl
      map_comp := fun f g => Mod.hom_ext _ _ rfl }
  let G : CategoryTheory.RightMod C A ⥤ RightMod A :=
    { obj := fun N =>
        { X := N.X
          act := ModObj.smul (M := mop A) (X := N.X)
          act_one := ModObj.one_smul (M := mop A) N.X
          act_mul := ModObj.mul_smul (M := mop A) N.X }
      map := fun f => ⟨f.hom, IsModHom.smul_hom⟩
      map_id := fun N => rfl
      map_comp := fun f g => rfl }
  refine ⟨F, (CategoryTheory.Equivalence.mk F G (Iso.refl _) (Iso.refl _)).isEquivalence_functor,
    fun M => ⟨Iso.refl M.X⟩, ⟨?_⟩⟩
  exact
    { μₗ := fun c M => 𝟙 (F.obj (c ⊙ₗ M))
      δₗ := fun c M => 𝟙 (F.obj (c ⊙ₗ M))
      μₗ_naturality_left := fun f M =>
        Mod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)
      μₗ_naturality_right := fun c _ _ g =>
        Mod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)
      μₗ_associativity := fun c c' M => Mod.hom_ext _ _ (by
        change 𝟙 _ ≫ (α_ c c' M.X).hom = (α_ c c' M.X).hom ≫ c ◁ 𝟙 _ ≫ 𝟙 _
        simp)
      μₗ_unitality := fun M => Mod.hom_ext _ _ (Category.id_comp _).symm
      δₗ_naturality_left := fun f M =>
        Mod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)
      δₗ_naturality_right := fun c _ _ g =>
        Mod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)
      δₗ_associativity := fun c c' M => Mod.hom_ext _ _ (by
        change 𝟙 _ ≫ (α_ c c' M.X).hom = (α_ c c' M.X).hom ≫ 𝟙 _ ≫ c ◁ 𝟙 _
        simp)
      δₗ_unitality_inv := fun M => Mod.hom_ext _ _ (Category.comp_id _).symm
      μₗ_comp_δₗ := fun c M => Mod.hom_ext _ _ (Category.comp_id _)
      δₗ_comp_μₗ := fun c M => Mod.hom_ext _ _ (Category.comp_id _) }

/-- In a linear category the action is bilinear: the linear module category of the source. -/
theorem actionLinear (k : Type*) [Semiring k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] : ActionLinear k C (RightMod A) :=
  RightMod.actionLinear k A

section EndAlgebra

variable (X Y : C) [ExactPairing X Y]

/-- The algebra `X ⊗ X*` of a dual pair: the unit is the coevaluation, the product the evaluation
in the middle (EGNO Example 7.8.4). -/
@[instance_reducible]
def endAlgebra : MonObj (X ⊗ Y) where
  one := η_ X Y
  mul := (α_ X Y (X ⊗ Y)).hom ≫ X ◁ ((α_ Y X Y).inv ≫ ε_ X Y ▷ Y ≫ (λ_ Y).hom)
  one_mul := by
    calc η_ X Y ▷ (X ⊗ Y) ≫ (α_ X Y (X ⊗ Y)).hom ≫
          X ◁ ((α_ Y X Y).inv ≫ ε_ X Y ▷ Y ≫ (λ_ Y).hom)
        = 𝟙 _ ⊗≫ (η_ X Y ▷ X ⊗≫ X ◁ ε_ X Y) ▷ Y ⊗≫ 𝟙 _ := by monoidal
      _ = (λ_ (X ⊗ Y)).hom := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  mul_one := by
    calc (X ⊗ Y) ◁ η_ X Y ≫ (α_ X Y (X ⊗ Y)).hom ≫
          X ◁ ((α_ Y X Y).inv ≫ ε_ X Y ▷ Y ≫ (λ_ Y).hom)
        = 𝟙 _ ⊗≫ X ◁ (Y ◁ η_ X Y ⊗≫ ε_ X Y ▷ Y) ⊗≫ 𝟙 _ := by monoidal
      _ = (ρ_ (X ⊗ Y)).hom := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
  mul_assoc := by
    calc _ = 𝟙 _ ⊗≫ X ◁ ((ε_ X Y ▷ ((Y ⊗ X) : C) ≫ (𝟙_ C) ◁ ε_ X Y) ▷ Y) ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (((Y ⊗ X) ◁ ε_ X Y ≫ ε_ X Y ▷ 𝟙_ C) ▷ Y) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = _ := by monoidal

attribute [local instance] endAlgebra

/-- The module `M_Z = Z ⊗ X*` over `X ⊗ X*` (EGNO Example 7.8.11). -/
def endModule (Z : C) : RightMod (X ⊗ Y) where
  X := Z ⊗ Y
  act := (α_ Z Y (X ⊗ Y)).hom ≫ Z ◁ ((α_ Y X Y).inv ≫ ε_ X Y ▷ Y ≫ (λ_ Y).hom)
  act_one := by
    calc (Z ⊗ Y) ◁ η_ X Y ≫ (α_ Z Y (X ⊗ Y)).hom ≫
          Z ◁ ((α_ Y X Y).inv ≫ ε_ X Y ▷ Y ≫ (λ_ Y).hom)
        = 𝟙 _ ⊗≫ Z ◁ (Y ◁ η_ X Y ⊗≫ ε_ X Y ▷ Y) ⊗≫ 𝟙 _ := by monoidal
      _ = (ρ_ (Z ⊗ Y)).hom := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
  act_mul := by
    change (Z ⊗ Y) ◁ ((α_ X Y (X ⊗ Y)).hom ≫
      X ◁ ((α_ Y X Y).inv ≫ ε_ X Y ▷ Y ≫ (λ_ Y).hom)) ≫ _ = _
    calc _ = 𝟙 _ ⊗≫ Z ◁ (((Y ⊗ X) ◁ ε_ X Y ≫ ε_ X Y ▷ 𝟙_ C) ▷ Y) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ Z ◁ ((ε_ X Y ▷ ((Y ⊗ X) : C) ≫ (𝟙_ C) ◁ ε_ X Y) ▷ Y) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = _ := by monoidal

/-- `c ⊙ M_Z ≅ M_(c ⊗ Z)` by the associator, naturally in `Z`: `Z ↦ M_Z` is a module functor
from the regular module category. -/
theorem exists_endModule_iso :
    ∃ e : ∀ c Z : C, c ⊙ₗ endModule X Y Z ≅ endModule X Y (c ⊗ Z),
      (∀ c Z, HEq (e c Z).hom.1 (α_ c Z Y).inv) ∧
        ∀ c {Z Z' : C} (g : Z ⟶ Z'),
          (e c Z).hom.1 ≫ (c ◁ g) ▷ Y = c ◁ (g ▷ Y) ≫ (e c Z').hom.1 := by
  have h₁ : ∀ c Z : C, (c ⊙ₗ endModule X Y Z).act ≫ (α_ c Z Y).inv =
      (α_ c Z Y).inv ▷ (X ⊗ Y) ≫ (endModule X Y (c ⊗ Z)).act := fun c Z => by
    simp only [endModule]
    change ((α_ c (Z ⊗ Y) (X ⊗ Y)).hom ≫ c ◁ _) ≫ _ = _
    monoidal
  have h₂ : ∀ c Z : C, (endModule X Y (c ⊗ Z)).act ≫ (α_ c Z Y).hom =
      (α_ c Z Y).hom ▷ (X ⊗ Y) ≫ (c ⊙ₗ endModule X Y Z).act := fun c Z => by
    simp only [endModule]
    change _ = _ ≫ (α_ c (Z ⊗ Y) (X ⊗ Y)).hom ≫ c ◁ _
    monoidal
  refine ⟨fun c Z => ⟨⟨_, h₁ c Z⟩, ⟨_, h₂ c Z⟩, hom_ext (α_ c Z Y).inv_hom_id,
    hom_ext (α_ c Z Y).hom_inv_id⟩, fun c Z => HEq.rfl, fun c Z Z' g => ?_⟩
  exact (associator_inv_naturality_middle c g Y).symm

end EndAlgebra

/-- The algebra as a right module over itself. -/
def regular (A : C) [MonObj A] : RightMod A where
  X := A
  act := μ[A]
  act_one := MonObj.mul_one A
  act_mul := by rw [MonObj.mul_assoc, Iso.inv_hom_id_assoc]

/-- A module map out of `Z ⊙ A` is the same as a morphism out of `Z` (EGNO Lemma 7.8.12): the
free modules are the orbit of the regular module, left adjoint to forgetting the action. -/
theorem existsUnique_hom_action_regular (Z : C) (L : RightMod A) (g : Z ⟶ L.X) :
    ∃! f : Z ⊙ₗ regular A ⟶ L, (ρ_ Z).inv ≫ Z ◁ η[A] ≫ f.1 = g :=
  free_hom_unique Z L g

open ZeroObject in
/-- The action is not trivial: the zero vector space sends the free module of rank one to zero. -/
theorem isZero_zero_action :
    IsZero ((0 : FGModuleCat.{0} ℚ) ⊙ₗ free (𝟙_ (FGModuleCat.{0} ℚ)) (𝟙_ (FGModuleCat.{0} ℚ))).X ∧
      ¬ IsZero (free (𝟙_ (FGModuleCat.{0} ℚ)) (𝟙_ (FGModuleCat.{0} ℚ))).X := by
  refine ⟨Functor.map_isZero (tensorRight _) (isZero_zero _), fun h => ?_⟩
  exact id_ne_zero_of_bijective_algebraMap (fgModuleCat_isFusion (k := ℚ)).unit_end
    ((h.of_iso (ρ_ (𝟙_ (FGModuleCat.{0} ℚ))).symm).eq_of_src _ _)

open ToricRep in
/-- Over the algebra `𝟙 ⊕ e` of the toric code the action by the magnetic line makes a module that is
not local out of the free one of rank one, and the action by the electric line a local one. -/
theorem toric_action_isLocal_iff :
    ¬ isLocal chargeAlg (m ⊙ₗ free chargeAlg (𝟙_ ToricRep)) ∧
      isLocal chargeAlg (e ⊙ₗ free chargeAlg (𝟙_ ToricRep)) := by
  have iso : ∀ x : ToricRep, Nonempty (x ⊙ₗ free chargeAlg (𝟙_ ToricRep) ≅
      free chargeAlg (x ⊗ 𝟙_ ToricRep)) := fun x => (exists_iso_free x _).nonempty
  obtain ⟨i⟩ := iso m
  obtain ⟨j⟩ := iso e
  have r : ∀ x : ToricRep, Nonempty (free chargeAlg (x ⊗ 𝟙_ ToricRep) ≅ free chargeAlg x) :=
    fun x => by
      refine ⟨{ hom := ⟨(ρ_ x).hom ▷ chargeAlg, ?_⟩
                inv := ⟨(ρ_ x).inv ▷ chargeAlg, ?_⟩
                hom_inv_id := hom_ext (hom_inv_whiskerRight _ _)
                inv_hom_id := hom_ext (inv_hom_whiskerRight _ _) }⟩ <;>
        simp only [free] <;> monoidal
  obtain ⟨i'⟩ := r m
  obtain ⟨j'⟩ := r e
  refine ⟨fun h => toric_free_m_not_isLocal ?_, ?_⟩
  · exact isLocal_of_retract (i ≪≫ i').symm.retract h
  · exact isLocal_of_retract (j ≪≫ j').retract toric_free_e_isLocal

attribute [local instance] endAlgebra in
/-- A matrix algebra `X ⊗ X*` with `X = ℚ²`: `X` sends its module `X*` to the module `X ⊗ X*`,
of dimension `4` in place of `2`. -/
theorem matrixAlgebra_action :
    let X : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ (Fin 2 → ℚ)
    Module.finrank ℚ (X ⊙ₗ endModule X Xᘁ (𝟙_ _)).X = 4 ∧
      Module.finrank ℚ (endModule X Xᘁ (𝟙_ _)).X = 2 := by
  intro X
  have hd : Module.finrank ℚ (Xᘁ : FGModuleCat.{0} ℚ) = 2 := by
    change Module.finrank ℚ (Module.Dual ℚ (Fin 2 → ℚ)) = 2
    simp
  have hu : Module.finrank ℚ ((𝟙_ (FGModuleCat.{0} ℚ)) ⊗ Xᘁ : FGModuleCat.{0} ℚ) = 2 := by
    change Module.finrank ℚ (TensorProduct ℚ ℚ (Xᘁ : FGModuleCat.{0} ℚ)) = 2
    rw [Module.finrank_tensorProduct, Module.finrank_self, hd]
  refine ⟨?_, hu⟩
  change Module.finrank ℚ (TensorProduct ℚ (Fin 2 → ℚ)
    ((𝟙_ (FGModuleCat.{0} ℚ)) ⊗ Xᘁ : FGModuleCat.{0} ℚ)) = 4
  rw [Module.finrank_tensorProduct, hu]
  simp

end TensorCat.RightMod.LeftActionSanity

end

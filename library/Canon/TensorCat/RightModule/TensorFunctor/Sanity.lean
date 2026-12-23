import Canon.TensorCat.RightModule.TensorFunctor
import Canon.Lemmas.TensorCat.TensorFunctorModels

/-!
# Tests for tensoring right modules with a bimodule

For an algebra as a bimodule over itself the identity functor is a presentation, and for a
bimodule over the unit algebra tensoring with the object is one.  Every presentation sends the
regular module to the bimodule, with the left action as projection.
-/

namespace TensorCat.TensorFunctorSanity

open CategoryTheory MonoidalCategory Limits MonObj TensorFunctorModels

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The identity commutes with the action through identities. -/
@[instance_reducible]
def idLeftLinear (A : C) [MonObj A] : (𝟭 (RightMod A)).LeftLinear C where
  μₗ _ _ := 𝟙 _
  δₗ _ _ := 𝟙 _
  μₗ_comp_δₗ _ _ := Category.id_comp _
  δₗ_comp_μₗ _ _ := Category.id_comp _

attribute [local instance] idLeftLinear

/-- The identity functor tensors with an algebra as a bimodule over itself. -/
def selfTensorFunctor (A : C) [MonObj A] :
    RightMod.TensorFunctor (BimoduleStructure.self A) where
  functor := 𝟭 _
  leftLinear := idLeftLinear A
  proj N := N.act
  proj_natural f := f.2.symm
  condition N := by
    change N.act ▷ A ≫ N.act = ((α_ N.X A A).hom ≫ N.X ◁ μ[A]) ≫ N.act
    rw [Category.assoc, N.act_mul, Iso.hom_inv_id_assoc]
  isCoequalizer N :=
    ⟨Cofork.IsColimit.mk _ (fun s => (ρ_ N.X).inv ≫ N.X ◁ η[A] ≫ s.π)
      (fun s => by
        have h : N.act ▷ A ≫ s.π = ((α_ N.X A A).hom ≫ N.X ◁ μ[A]) ≫ s.π := s.condition
        rw [Category.assoc] at h
        change N.act ≫ (ρ_ N.X).inv ≫ N.X ◁ η[A] ≫ s.π = s.π
        rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, h,
          associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
          MonObj.mul_one]
        simp)
      fun s m hm => by
        change N.act ≫ m = s.π at hm
        rw [← hm, ← Category.assoc (N.X ◁ η[A]), N.act_one, Iso.inv_hom_id_assoc]⟩
  proj_act N := by
    change N.act ▷ A ≫ N.act = (α_ N.X A A).hom ≫ N.X ◁ μ[A] ≫ N.act
    rw [N.act_mul, Iso.hom_inv_id_assoc]
  proj_lineator c N := by
    change ((α_ c N.X A).hom ≫ c ◁ N.act) ≫ 𝟙 _ = _
    rw [Category.comp_id]

/-- Over the unit algebra tensoring with the object is a presentation. -/
def unitTensorFunctor (X : C) : RightMod.TensorFunctor (unitBimodule X) where
  functor := tensorRightFunctor X
  leftLinear := tensorRightLeftLinear X
  proj N := 𝟙 (N.X ⊗ X)
  proj_natural f := (Category.comp_id _).trans (Category.id_comp _).symm
  condition N := by
    change N.act ▷ X ≫ 𝟙 _ = ((α_ N.X (𝟙_ C) X).hom ≫ N.X ◁ (λ_ X).hom) ≫ 𝟙 _
    have h : N.act = (ρ_ N.X).hom := by
      have h1 : N.X ◁ (𝟙 (𝟙_ C)) ≫ N.act = (ρ_ N.X).hom := N.act_one
      simpa using h1
    rw [h]
    simp
  isCoequalizer N :=
    ⟨Cofork.IsColimit.mk _ (fun s => s.π) (fun s => Category.id_comp _)
      fun s m hm => (Category.id_comp m).symm.trans hm⟩
  proj_act N := by
    change 𝟙 (N.X ⊗ X) ▷ 𝟙_ C ≫ (ρ_ (N.X ⊗ X)).hom =
      (α_ N.X X (𝟙_ C)).hom ≫ N.X ◁ (ρ_ X).hom ≫ 𝟙 _
    simp
  proj_lineator c N := by
    change 𝟙 _ ≫ (α_ c N.X X).hom = (α_ c N.X X).hom ≫ c ◁ 𝟙 _
    simp

/-- An algebra as a right module over itself. -/
def regular (A : C) [MonObj A] : RightMod A where
  X := A
  act := μ[A]
  act_one := MonObj.mul_one A
  act_mul := by rw [MonObj.mul_assoc, Iso.inv_hom_id_assoc]

/-- Every presentation sends the regular module to the bimodule, through the left action. -/
theorem exists_iso_regular {A B X : C} [MonObj A] [MonObj B] (P : BimoduleStructure A B X)
    (T : RightMod.TensorFunctor P) :
    ∃ e : (T.functor.obj (regular A)).X ≅ X, T.proj (regular A) ≫ e.hom = P.actLeft := by
  obtain ⟨hT⟩ := T.isCoequalizer (regular A)
  have hc : μ[A] ▷ X ≫ P.actLeft = ((α_ A A X).hom ≫ A ◁ P.actLeft) ≫ P.actLeft := by
    rw [Category.assoc]; exact P.mul_actLeft
  have hP : IsColimit (Cofork.ofπ P.actLeft hc) :=
    Cofork.IsColimit.mk _ (fun s => (λ_ X).inv ≫ η[A] ▷ X ≫ s.π)
      (fun s => by
        have h : μ[A] ▷ X ≫ s.π = ((α_ A A X).hom ≫ A ◁ P.actLeft) ≫ s.π := s.condition
        rw [Category.assoc] at h
        change P.actLeft ≫ (λ_ X).inv ≫ η[A] ▷ X ≫ s.π = s.π
        rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
          ← (Iso.inv_comp_eq (α_ A A X)).2 h, associator_inv_naturality_left_assoc,
          ← comp_whiskerRight_assoc, MonObj.one_mul]
        simp)
      fun s m hm => by
        change P.actLeft ≫ m = s.π at hm
        rw [← hm, ← Category.assoc (η[A] ▷ X), P.one_actLeft, Iso.inv_hom_id_assoc]
  refine ⟨hT.coconePointUniqueUpToIso hP, ?_⟩
  exact IsColimit.comp_coconePointUniqueUpToIso_hom hT hP WalkingParallelPair.one

/-- For the truth values as a bimodule over the point, every presentation sends the point to
two elements. -/
theorem bool_regular (T : RightMod.TensorFunctor (unitBimodule (C := Type) Bool)) :
    Nonempty ((T.functor.obj (regular (𝟙_ Type))).X ≅ Bool) :=
  ⟨(exists_iso_regular _ T).choose⟩

/-- **Non-example.**  A functor that sends the point to a space with at most one element has no
presentation as tensoring with the truth values: every presented functor sends it to two
elements. -/
theorem not_subsingleton_bool_regular
    (T : RightMod.TensorFunctor (unitBimodule (C := Type) Bool)) :
    ¬ Subsingleton (T.functor.obj (regular (𝟙_ Type))).X := fun h =>
  let ⟨e⟩ := bool_regular T
  Bool.false_ne_true (e.toEquiv.symm.injective (@Subsingleton.elim _ h _ _))

/-- The truth values have a presentation. -/
theorem bool_exists : Nonempty (RightMod.TensorFunctor (unitBimodule (C := Type) Bool)) :=
  ⟨unitTensorFunctor _⟩

end TensorCat.TensorFunctorSanity

import Canon.TensorCat.GCentre
import Canon.Lemmas.TensorCat.GCentre.CrossingExists
import Canon.Lemmas.TensorCat.GCentre.FusionAnchor
import Canon.Lemmas.TensorCat.GCentre.Pivotal
import Canon.Lemmas.TensorCat.GCentre.Structure
import Canon.Lemmas.TensorCat.VecG.CharacterHalfBraiding
import Canon.Lemmas.TensorCat.VecG.NeutralHalfBraiding
import Canon.Lemmas.TensorCat.VecG.NeutralHalfBraidingHom
import Canon.TensorCat.GFusion.Sanity

/-!
# Tests for the centre of a graded category

* The forgetful functor keeps the object and the morphism, is strict (`forget_tensor`,
  `forget_unit`, `forget_strict_vecG`), faithful and linear and reflects isomorphisms
  (`forget_reflectsIsomorphisms`, `forget_linear`), and is strictly pivotal for the duals lifted
  from the category
  (`exists_forget_strictPivotal`), and it keeps traces and dimensions (`forget_trace`).
* The tensor product of two half-braidings passes an object by the second and then by the first
  (`tensor_halfBraiding`), and the unit passes by the unit constraints (`unit_halfBraiding`).
* Degrees multiply (`tensor_component_mul`) and grade the centre when idempotents
  split (`exists_grading`); the centre has finite direct sums (`hasFiniteBiproducts`) and is pure
  (`pure_of_pure`) with the category; a dual passes by the inverse half-braiding, bent
  (`dual_halfBraiding`).
* When every object has degree `1` the `G`-centre is the Drinfeld centre, monoidal structure
  included (`exists_equivalence_center`, `exists_monoidal_equivalence_center`), and in general its
  part of degree `1` is the Drinfeld centre of the neutral component
  (`exists_monoidal_equivalence_neutral`).
* The centre of a faithfully graded fusion category is `G`-braided (`exists_isGCentreStructure`).
* For the vector spaces graded by a group and graded by their degrees the forgetful functor is an
  equivalence (`isEquivalence_forget_vecG`): only the trivial component must be passed, whereas
  in the Drinfeld centre only central elements give lines. For the trivial grading it is not
  full (`forget_not_full`), and the half-braidings of the unit line multiply as the characters of
  the group (`exists_characterLines`).
-/

noncomputable section

namespace TensorCat.GCentreSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u

section General

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {γ : Grading G C}

omit [MonoidalPreadditive C] in
/-- The forgetful functor sends a half-braiding to its object and a tensor product to the tensor
product, by identities. -/
theorem forget_tensor (A B : γ.GCentre) :
    (Grading.GCentre.forget γ).obj (A ⊗ B) = A.1 ⊗ B.1 ∧
      μ (Grading.GCentre.forget γ) A B = 𝟙 (A.1 ⊗ B.1) :=
  ⟨rfl, rfl⟩

omit [MonoidalPreadditive C] in
/-- The forgetful functor is strict on objects. -/
theorem forget_strict_obj (γ : Grading G C) :
    (Grading.GCentre.forget γ).obj (𝟙_ γ.GCentre) = 𝟙_ C ∧
      ∀ A B : γ.GCentre, (Grading.GCentre.forget γ).obj (A ⊗ B) =
        (Grading.GCentre.forget γ).obj A ⊗ (Grading.GCentre.forget γ).obj B :=
  ⟨rfl, fun _ _ => rfl⟩

omit [MonoidalPreadditive C] in
/-- The underlying morphism of a morphism is that morphism. -/
theorem forget_map {A B : γ.GCentre} (f : A ⟶ B) : (Grading.GCentre.forget γ).map f = f.f :=
  rfl

omit [MonoidalPreadditive C] in
/-- The half-braiding of a tensor product applies the second half-braiding and then the first. -/
theorem tensor_halfBraiding (A B : γ.GCentre) (V : C) (hV : γ.component 1 V) :
    ((A ⊗ B).2.β V hV).hom = (α_ A.1 B.1 V).hom ≫ A.1 ◁ (B.2.β V hV).hom ≫
      (α_ A.1 V B.1).inv ≫ (A.2.β V hV).hom ▷ B.1 ≫ (α_ V A.1 B.1).hom :=
  rfl

omit [MonoidalPreadditive C] in
/-- The half-braiding of the unit is the exchange by the unit constraints. -/
theorem unit_halfBraiding (V : C) (hV : γ.component 1 V) :
    ((𝟙_ γ.GCentre).2.β V hV).hom = (λ_ V).hom ≫ (ρ_ V).inv :=
  rfl

omit [MonoidalPreadditive C] in
/-- The forgetful functor sends the unit to the unit by the identity and the constraints of the
centre to those of the category. -/
theorem forget_unit (A B E : γ.GCentre) :
    ε (Grading.GCentre.forget γ) = 𝟙 (𝟙_ C) ∧
      (Grading.GCentre.forget γ).map (α_ A B E).hom = (α_ A.1 B.1 E.1).hom ∧
      (Grading.GCentre.forget γ).map (λ_ A).hom = (λ_ A.1).hom ∧
      (Grading.GCentre.forget γ).map (ρ_ A).hom = (ρ_ A.1).hom :=
  ⟨rfl, rfl, rfl, rfl⟩

omit [MonoidalPreadditive C] in
/-- The forgetful functor is faithful and reflects isomorphisms. -/
theorem forget_reflectsIsomorphisms {A B : γ.GCentre} (f : A ⟶ B) :
    (Grading.GCentre.forget γ).Faithful ∧
      (IsIso ((Grading.GCentre.forget γ).map f) → IsIso f) := by
  refine ⟨⟨fun h => RelativeCenter.Hom.ext h⟩, fun h => ?_⟩
  let i := @asIso C _ _ _ ((Grading.GCentre.forget γ).map f) h
  exact (RelativeCenter.isoMk i f.comm).isIso_hom

/-- The forgetful functor is linear. -/
theorem forget_linear {A B : γ.GCentre} (f f' : A ⟶ B) (r : k) :
    (Grading.GCentre.forget γ).map (f + f') =
        (Grading.GCentre.forget γ).map f + (Grading.GCentre.forget γ).map f' ∧
      (Grading.GCentre.forget γ).map (r • f) = r • (Grading.GCentre.forget γ).map f :=
  ⟨rfl, rfl⟩

omit [Linear k C] [MonoidalLinear k C] in
/-- For a pivotal category the centre has duals over the duals of the category and pivotal
isomorphisms over those of the category, for which the forgetful functor is pivotal. -/
theorem exists_forget_strictPivotal [RightRigidCategory C] [PivotalCategoryB C] :
    ∃ (_ : RightRigidCategory γ.GCentre) (_ : PivotalCategoryB γ.GCentre),
      IsPivotalFunctor (Grading.GCentre.forget γ) ∧
        ∀ A : γ.GCentre, ∃ e : (Grading.GCentre.forget γ).obj (Aᘁ : γ.GCentre) = (A.1ᘁ : C),
          (Grading.GCentre.forget γ).map (PivotalCategoryB.pivotalIso A).hom ≍
              (PivotalCategoryB.pivotalIso A.1).hom ∧
            eqToHom e ▷ A.1 ≫ ε_ A.1 (A.1ᘁ : C) =
              (Grading.GCentre.forget γ).map (ε_ A (Aᘁ : γ.GCentre)) :=
  ⟨Grading.GCentre.rightRigid γ, Grading.GCentre.pivotal γ,
    Grading.GCentre.isPivotalFunctor_forget γ,
    fun _ => ⟨rfl, HEq.rfl,
      (congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)⟩⟩

omit [Linear k C] [MonoidalLinear k C] in
/-- For the duals and pivotal isomorphisms lifted from the category the forgetful functor keeps
the traces of endomorphisms and so the dimensions, left and right. -/
theorem forget_trace [RightRigidCategory C] [PivotalCategoryB C] (A : γ.GCentre) (f : A ⟶ A) :
    letI := Grading.GCentre.rightRigid γ
    letI := Grading.GCentre.pivotal γ
    (Grading.GCentre.forget γ).map (PivotalCategoryB.leftTrace f) =
        PivotalCategoryB.leftTrace ((Grading.GCentre.forget γ).map f) ∧
      (Grading.GCentre.forget γ).map (PivotalCategoryB.rightTrace f) =
        PivotalCategoryB.rightTrace ((Grading.GCentre.forget γ).map f) ∧
      (Grading.GCentre.forget γ).map (PivotalCategoryB.dim A) = PivotalCategoryB.dim A.1 :=
  ⟨Grading.GCentre.leftTrace_f γ f, Grading.GCentre.rightTrace_f γ f,
    Grading.GCentre.leftTrace_f γ (𝟙 A)⟩

omit [MonoidalPreadditive C] in
/-- When every object has degree `1`, the `G`-centre is the Drinfeld centre, over the category. -/
theorem exists_equivalence_center (hall : ∀ X : C, γ.component 1 X) :
    ∃ e : γ.GCentre ≌ Center C,
      Nonempty (e.functor ⋙ Center.forget C ≅ Grading.GCentre.forget γ) :=
  ⟨{ functor :=
      { obj := fun A => ⟨A.1,
          { β := fun U => A.2.β U (hall U)
            monoidal := fun U U' => A.2.monoidal U U' (hall U) (hall U') (hall _)
            naturality := fun f => A.2.naturality (hall _) (hall _) f }⟩
        map := fun f => ⟨f.f, fun U => f.comm U (hall U)⟩ }
     inverse :=
      { obj := fun A => ⟨A.1,
          { β := fun U _ => A.2.β U
            monoidal := fun U U' _ _ _ => A.2.monoidal U U'
            naturality := fun _ _ f => A.2.naturality f }⟩
        map := fun f => ⟨f.f, fun U _ => f.comm U⟩ }
     unitIso := Iso.refl _
     counitIso := Iso.refl _
     functor_unitIso_comp := fun _ => Center.ext _ _ (Category.comp_id _) }, ⟨Iso.refl _⟩⟩

omit [MonoidalPreadditive C] in
/-- The product of objects of degrees `g` and `h` has degree `g * h`, in this order. -/
theorem tensor_component_mul (A B : γ.GCentre) {g h : G} (hA : γ.component g A.1)
    (hB : γ.component h B.1) : γ.component (g * h) ((Grading.GCentre.forget γ).obj (A ⊗ B)) :=
  γ.tensor_mem hA hB

omit [Linear k C] [MonoidalLinear k C] in
/-- The dual of a half-braiding is the inverse half-braiding, bent by the coevaluation and
evaluation of the object. -/
theorem dual_halfBraiding [RightRigidCategory C] [PivotalCategoryB C] (A : γ.GCentre) (U : C)
    (hU : γ.component 1 U) :
    letI := Grading.GCentre.rightRigid γ
    ((Aᘁ : γ.GCentre).2.β U hU).hom =
      (𝟙 _ ⊗≫ ((A.1ᘁ : C) ⊗ U) ◁ η_ A.1 (A.1ᘁ : C) ⊗≫
        (A.1ᘁ : C) ◁ (A.2.β U hU).inv ▷ (A.1ᘁ : C) ⊗≫
          ε_ A.1 (A.1ᘁ : C) ▷ (U ⊗ (A.1ᘁ : C)) ⊗≫ 𝟙 _ : (A.1ᘁ : C) ⊗ U ⟶ U ⊗ (A.1ᘁ : C)) :=
  (Grading.GCentre.rightDual_β_hom A U hU).trans (ExactPairing.rotate_eq _ _ _)

omit [MonoidalPreadditive C] in
/-- With split idempotents the centre is graded: an object has the degree of the object under it,
and every object is a finite direct sum of homogeneous ones. -/
theorem exists_grading [MonoidalPreadditive C] [IsIdempotentComplete C] :
    ∃ δ : Grading G γ.GCentre, ∀ g (A : γ.GCentre), δ.component g A ↔ γ.component g A.1 :=
  ⟨Grading.GCentre.grading γ, fun _ _ => Iff.rfl⟩

omit [Linear k C] [MonoidalLinear k C] in
/-- The centre has finite direct sums when the category has them. -/
theorem hasFiniteBiproducts [HasFiniteBiproducts C] : HasFiniteBiproducts γ.GCentre :=
  Grading.GCentre.hasFiniteBiproducts

omit [MonoidalPreadditive C] in
/-- The centre of a pure graded category is pure. -/
theorem pure_of_pure
    (hpure : ∀ (f : 𝟙_ C ⟶ 𝟙_ C) (X : C),
      f ▷ X ≫ (λ_ X).hom ≫ (ρ_ X).inv = (λ_ X).hom ≫ (ρ_ X).inv ≫ X ◁ f)
    (f : 𝟙_ γ.GCentre ⟶ 𝟙_ γ.GCentre) (A : γ.GCentre) :
    f ▷ A ≫ (λ_ A).hom ≫ (ρ_ A).inv = (λ_ A).hom ≫ (ρ_ A).inv ≫ A ◁ f :=
  RelativeCenter.Hom.ext (hpure f.f A.1)

omit [MonoidalPreadditive C] in
/-- When every object has degree `1`, the monoidal structure of the `G`-centre is that of the
Drinfeld centre: the comparison is a monoidal equivalence over the category. -/
theorem exists_monoidal_equivalence_center (hall : ∀ X : C, γ.component 1 X) :
    ∃ (e : γ.GCentre ≌ Center C) (_ : e.functor.Monoidal),
      Nonempty (e.functor ⋙ Center.forget C ≅ Grading.GCentre.forget γ) ∧
        ∀ A B : γ.GCentre, IsIso ((Center.forget C).map (μ e.functor A B)) ∧
          (Center.forget C).map (μ e.functor A B) ≍ 𝟙 (A.1 ⊗ B.1) := by
  let F : γ.GCentre ⥤ Center C :=
    { obj := fun A => ⟨A.1,
        { β := fun U => A.2.β U (hall U)
          monoidal := fun U U' => A.2.monoidal U U' (hall U) (hall U') (hall _)
          naturality := fun f => A.2.naturality (hall _) (hall _) f }⟩
      map := fun f => ⟨f.f, fun U => f.comm U (hall U)⟩ }
  let e : γ.GCentre ≌ Center C :=
    { functor := F
      inverse :=
        { obj := fun A => ⟨A.1,
            { β := fun U _ => A.2.β U
              monoidal := fun U U' _ _ _ => A.2.monoidal U U'
              naturality := fun _ _ f => A.2.naturality f }⟩
          map := fun f => ⟨f.f, fun U _ => f.comm U⟩ }
      unitIso := Iso.refl _
      counitIso := Iso.refl _
      functor_unitIso_comp := fun _ => Center.ext _ _ (Category.comp_id _) }
  let u₀ : 𝟙_ (Center C) ⟶ F.obj (𝟙_ γ.GCentre) := ⟨𝟙 (𝟙_ C), fun U => by
    show 𝟙 (𝟙_ C) ▷ U ≫ ((λ_ U).hom ≫ (ρ_ U).inv) = ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ 𝟙 _
    simp⟩
  have hu₀ : IsIso u₀.f := IsIso.id (𝟙_ C)
  let u₂ : ∀ A B : γ.GCentre, F.obj A ⊗ F.obj B ⟶ F.obj (A ⊗ B) := fun A B =>
    ⟨𝟙 (A.1 ⊗ B.1), fun U => by
      show 𝟙 (A.1 ⊗ B.1) ▷ U ≫ ((α_ A.1 B.1 U).hom ≫ A.1 ◁ (B.2.β U (hall U)).hom ≫
          (α_ A.1 U B.1).inv ≫ (A.2.β U (hall U)).hom ▷ B.1 ≫ (α_ U A.1 B.1).hom) =
        ((α_ A.1 B.1 U).hom ≫ A.1 ◁ (B.2.β U (hall U)).hom ≫
          (α_ A.1 U B.1).inv ≫ (A.2.β U (hall U)).hom ▷ B.1 ≫ (α_ U A.1 B.1).hom) ≫
            U ◁ 𝟙 (A.1 ⊗ B.1)
      simp⟩
  have hu₂ : ∀ A B, IsIso (u₂ A B).f := fun A B => IsIso.id (A.1 ⊗ B.1)
  let i : F.Monoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Center.isoMk u₀
      μIso := fun A B => Center.isoMk (u₂ A B)
      μIso_hom_natural_left := fun f A => Center.ext _ _ ((Category.comp_id _).trans
        (Category.id_comp _).symm)
      μIso_hom_natural_right := fun A f => Center.ext _ _ ((Category.comp_id _).trans
        (Category.id_comp _).symm)
      associativity := fun A B E => Center.ext _ _ (by
        show 𝟙 _ ▷ E.1 ≫ 𝟙 _ ≫ (α_ A.1 B.1 E.1).hom = (α_ A.1 B.1 E.1).hom ≫ A.1 ◁ 𝟙 _ ≫ 𝟙 _
        simp)
      left_unitality := fun A => Center.ext _ _ (by
        show (λ_ A.1).hom = 𝟙 (𝟙_ C) ▷ A.1 ≫ 𝟙 _ ≫ (λ_ A.1).hom
        simp)
      right_unitality := fun A => Center.ext _ _ (by
        show (ρ_ A.1).hom = A.1 ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ (ρ_ A.1).hom
        simp) }
  exact ⟨e, i, ⟨Iso.refl _⟩, fun A B => ⟨IsIso.id (A.1 ⊗ B.1), HEq.rfl⟩⟩

omit [MonoidalPreadditive C] in
/-- The part of degree `1` of the `G`-centre is the Drinfeld centre of the neutral component,
monoidal structure included, over the category. -/
theorem exists_monoidal_equivalence_neutral (γ : Grading G C) :
    ∃ (_ : ((γ.component 1).inverseImage (Grading.GCentre.forget γ)).IsMonoidal)
      (e : ((γ.component 1).inverseImage (Grading.GCentre.forget γ)).FullSubcategory ≌
        Center (γ.component 1).FullSubcategory) (_ : e.functor.Monoidal),
      Nonempty (e.functor ⋙ Center.forget _ ⋙ (γ.component 1).ι ≅
        ObjectProperty.ι _ ⋙ Grading.GCentre.forget γ) := by
  let P := (γ.component 1).inverseImage (Grading.GCentre.forget γ)
  have hP : P.IsMonoidal :=
    { prop_unit := γ.unit_mem
      prop_tensor := fun A B hA hB => by
        have h := γ.tensor_mem hA hB
        rwa [mul_one] at h }
  let F : P.FullSubcategory ⥤ Center (γ.component 1).FullSubcategory :=
    { obj := fun A => ⟨⟨A.obj.1, A.property⟩,
        { β := fun U => (γ.component 1).isoMk (A.obj.2.β U.obj U.property)
          monoidal := fun U U' => ObjectProperty.hom_ext _
            (A.obj.2.monoidal U.obj U'.obj U.property U'.property (U ⊗ U').property)
          naturality := fun {U U'} f => ObjectProperty.hom_ext _
            (A.obj.2.naturality U.property U'.property f.hom) }⟩
      map := fun {A B} f => ⟨ObjectProperty.homMk f.hom.f, fun U => ObjectProperty.hom_ext _
        (f.hom.comm U.obj U.property)⟩ }
  let e : P.FullSubcategory ≌ Center (γ.component 1).FullSubcategory :=
    { functor := F
      inverse :=
        { obj := fun A => ⟨⟨A.1.obj,
            { β := fun U hU => (γ.component 1).ι.mapIso (A.2.β ⟨U, hU⟩)
              monoidal := fun U U' hU hU' _ => congrArg (fun f => f.hom)
                (A.2.monoidal ⟨U, hU⟩ ⟨U', hU'⟩)
              naturality := fun {U U'} hU hU' f => congrArg (fun g => g.hom)
                (A.2.naturality (ObjectProperty.homMk (X := ⟨U, hU⟩) (Y := ⟨U', hU'⟩) f)) }⟩,
            A.1.property⟩
          map := fun f => ObjectProperty.homMk ⟨f.f.hom, fun U hU => congrArg (fun g => g.hom)
            (f.comm ⟨U, hU⟩)⟩ }
      unitIso := Iso.refl _
      counitIso := Iso.refl _
      functor_unitIso_comp := fun _ => Center.ext _ _ (Category.comp_id _) }
  let u₀ : 𝟙_ (Center (γ.component 1).FullSubcategory) ⟶ F.obj (𝟙_ P.FullSubcategory) :=
    ⟨𝟙 (𝟙_ (γ.component 1).FullSubcategory), fun U => ObjectProperty.hom_ext _ <| by
      show 𝟙 (𝟙_ C) ▷ U.obj ≫ ((λ_ U.obj).hom ≫ (ρ_ U.obj).inv) =
        ((λ_ U.obj).hom ≫ (ρ_ U.obj).inv) ≫ U.obj ◁ 𝟙 _
      simp⟩
  have hu₀ : IsIso u₀.f := IsIso.id (𝟙_ (γ.component 1).FullSubcategory)
  let u₂ : ∀ A B : P.FullSubcategory, F.obj A ⊗ F.obj B ⟶ F.obj (A ⊗ B) := fun A B =>
    ⟨𝟙 ((F.obj A).1 ⊗ (F.obj B).1), fun U => ObjectProperty.hom_ext _ <| by
      exact (congrArg (· ≫ _) (id_whiskerRight (A.obj.1 ⊗ B.obj.1) U.obj)).trans
        ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
          (congrArg (_ ≫ ·) (whiskerLeft_id U.obj (A.obj.1 ⊗ B.obj.1)).symm)))⟩
  have hu₂ : ∀ A B, IsIso (u₂ A B).f := fun A B => IsIso.id ((F.obj A).1 ⊗ (F.obj B).1)
  let i : F.Monoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Center.isoMk u₀
      μIso := fun A B => Center.isoMk (u₂ A B)
      μIso_hom_natural_left := fun f A => Center.ext _ _ ((Category.comp_id _).trans
        (Category.id_comp _).symm)
      μIso_hom_natural_right := fun A f => Center.ext _ _ ((Category.comp_id _).trans
        (Category.id_comp _).symm)
      associativity := fun A B E => Center.ext _ _ (ObjectProperty.hom_ext _ (by
        show 𝟙 _ ▷ E.obj.1 ≫ 𝟙 _ ≫ (α_ A.obj.1 B.obj.1 E.obj.1).hom =
          (α_ A.obj.1 B.obj.1 E.obj.1).hom ≫ A.obj.1 ◁ 𝟙 _ ≫ 𝟙 _
        simp))
      left_unitality := fun A => Center.ext _ _ (ObjectProperty.hom_ext _ (by
        show (λ_ A.obj.1).hom = 𝟙 (𝟙_ C) ▷ A.obj.1 ≫ 𝟙 _ ≫ (λ_ A.obj.1).hom
        simp))
      right_unitality := fun A => Center.ext _ _ (ObjectProperty.hom_ext _ (by
        show (ρ_ A.obj.1).hom = A.obj.1 ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ (ρ_ A.obj.1).hom
        simp)) }
  exact ⟨hP, e, i, ⟨Iso.refl _⟩⟩

/-- The centre of a fusion category with a faithful grading is `G`-braided: it has a canonical
crossing and a `G`-braiding that extends the half-braidings. -/
theorem exists_isGCentreStructure [IsAlgClosed k] [IsFusion k C] (hγ : γ.IsFaithful) :
    ∃ S : BraidedGCrossed k G γ.GCentre, γ.IsGCentreStructure S := by
  have := IsFusion.isIdempotentComplete k (C := C)
  obtain ⟨a⟩ := Grading.nonempty_anchor_of_isFaithful k γ hγ
  exact ⟨_, Grading.Crossing.isGCentreStructure a fun g A => Grading.Crossing.ofAnchor (a g) A⟩

end General

section VecG

variable {G : Type u} [Group G]

/-- For the vector spaces graded by a group and graded by the degrees, forgetting the
half-braidings with the objects of degree `1` is an equivalence. -/
theorem isEquivalence_forget_vecG :
    (Grading.GCentre.forget (VecG.gradingOfHom (k := ℂ)
      (ω := (1 : groupCohomology.mulCocycles₃ G ℂˣ)) (MonoidHom.id G))).IsEquivalence where
  faithful := ⟨fun h => RelativeCenter.Hom.ext h⟩
  full := ⟨fun {A B} f =>
    ⟨⟨f, fun V hV => VecG.comm_relativeHalfBraiding (fun _ h i => h i) A.2 B.2 f V hV⟩, rfl⟩⟩
  essSurj := ⟨fun X => ⟨⟨X, VecG.neutralHalfBraiding (fun _ h i => h i) X⟩, ⟨Iso.refl _⟩⟩⟩

/-- For graded vector spaces the constraints of forgetting are identities, not merely
isomorphisms. -/
theorem forget_strict_vecG
    (A B : (VecG.gradingOfHom (k := ℂ) (ω := (1 : groupCohomology.mulCocycles₃ G ℂˣ))
      (MonoidHom.id G)).GCentre) :
    μ (Grading.GCentre.forget (VecG.gradingOfHom (k := ℂ)
      (ω := (1 : groupCohomology.mulCocycles₃ G ℂˣ)) (MonoidHom.id G))) A B = 𝟙 (A.1 ⊗ B.1) :=
  rfl

/-- Forgetting is not full: for the trivial grading of the vector spaces graded by the group of
order two the unit line has two half-braidings, by the two characters, and its identity is no
morphism between them. -/
theorem forget_not_full :
    ∃ (A B : (VecG.gradingOfHom (k := ℂ) (ω := (1 : groupCohomology.mulCocycles₃ ℤˣ ℂˣ))
        (1 : ℤˣ →* Unit)).GCentre)
      (f : (Grading.GCentre.forget _).obj A ⟶ (Grading.GCentre.forget _).obj B),
      ∀ h : A ⟶ B, (Grading.GCentre.forget _).map h ≠ f := by
  let ω : groupCohomology.mulCocycles₃ ℤˣ ℂˣ := 1
  let γ := VecG.gradingOfHom (k := ℂ) (ω := ω) (1 : ℤˣ →* Unit)
  let χ : ℤˣ →* ℂˣ := Units.map (Int.castRingHom ℂ : ℤ →* ℂ)
  obtain ⟨β, hβ⟩ := VecG.exists_halfBraiding_unit (ω := ω) χ
  obtain ⟨β', hβ'⟩ := VecG.exists_halfBraiding_unit (ω := ω) (1 : ℤˣ →* ℂˣ)
  let mk : HalfBraiding (𝟙_ (VecG ℂ ω)) → γ.GCentre := fun b =>
    ⟨𝟙_ _, { β := fun V _ => b.β V
             monoidal := fun V V' _ _ _ => b.monoidal V V'
             naturality := fun _ _ f => b.naturality f }⟩
  refine ⟨mk β, mk β', 𝟙 (𝟙_ _), fun h hf => ?_⟩
  let V := VecG.single ℂ ω (-1)
  have hV : γ.component 1 V := VecG.fibre_single _ _
  have hc := h.comm V hV
  replace hf : h.f = 𝟙 (𝟙_ _) := hf
  rw [hf] at hc
  change 𝟙 _ ▷ V ≫ (β'.β V).hom = (β.β V).hom ≫ V ◁ 𝟙 _ at hc
  rw [id_whiskerRight, Category.id_comp, whiskerLeft_id, Category.comp_id, hβ, hβ'] at hc
  have h2 : (2 : ℂ) • ((λ_ V).hom ≫ (ρ_ V).inv) = 0 := by
    have : ((λ_ V).hom ≫ (ρ_ V).inv) = -((λ_ V).hom ≫ (ρ_ V).inv) := by simpa [χ] using hc
    rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 this
  have h0 := (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have : 𝟙 V = 0 := by
    have := congrArg (fun m => (λ_ V).inv ≫ m ≫ (ρ_ V).hom) h0
    simpa using this
  exact VecG.not_isZero_single _ ((Limits.IsZero.iff_id_eq_zero _).2 this)

/-- The unit line of the vector spaces graded by a group, with the trivial grading, has one
half-braiding for each character, up to isomorphism, and their tensor product is the product of
the characters. -/
theorem exists_characterLines :
    ∃ L : (G →* ℂˣ) → (VecG.gradingOfHom (k := ℂ) (ω := (1 : groupCohomology.mulCocycles₃ G ℂˣ))
        (1 : G →* Unit)).GCentre,
      (∀ χ, (Grading.GCentre.forget _).obj (L χ) = 𝟙_ _) ∧ Nonempty (L 1 ≅ 𝟙_ _) ∧
      (∀ χ χ', Nonempty (L χ ⊗ L χ' ≅ L (χ * χ'))) ∧
        ∀ χ χ', Nonempty (L χ ≅ L χ') ↔ χ = χ' := by
  let ω : groupCohomology.mulCocycles₃ G ℂˣ := 1
  let γ := VecG.gradingOfHom (k := ℂ) (ω := ω) (1 : G →* Unit)
  let L : (G →* ℂˣ) → γ.GCentre := fun χ => ⟨𝟙_ _,
    { β := fun V _ => λ_ V ≪≫ VecG.characterAut χ V ≪≫ (ρ_ V).symm
      monoidal := fun V V' _ _ _ => by
        simp only [Iso.trans_hom, Iso.symm_hom, VecG.characterAut_hom_tensor,
          MonoidalCategory.tensorHom_def,
          comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        monoidal
      naturality := fun _ _ f => by
        simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
        rw [leftUnitor_naturality_assoc, reassoc_of% VecG.characterAut_hom_naturality χ f,
          rightUnitor_inv_naturality] }⟩
  have ha : ∀ (χ χ' : G →* ℂˣ) (V : VecG ℂ ω), (VecG.characterAut (χ * χ') V).hom =
      (VecG.characterAut χ' V).hom ≫ (VecG.characterAut χ V).hom := fun χ χ' V => by
    refine VecG.hom_ext fun i j => ?_
    have h : VecG.mat ((VecG.characterAut χ' V).hom ≫ (VecG.characterAut χ V).hom) i j =
        (χ' (V.deg i) : ℂ) * VecG.mat (VecG.characterAut χ V).hom i j :=
      VecG.mat_mono_comp _ (VecG.Obj.DegPreserving.refl V) _ _ _ _
    rw [h, VecG.mat_characterAut_hom, VecG.mat_characterAut_hom]
    split_ifs
    exacts [mul_comm (χ _ : ℂ) _, (mul_zero _).symm]
  have h1 : ∀ V : VecG ℂ ω, (VecG.characterAut 1 V).hom = 𝟙 V := fun V =>
    VecG.hom_ext fun i j => (Matrix.one_apply (i := i) (j := j)).symm
  refine ⟨L, fun _ => rfl, ?_, fun χ χ' => ?_, fun χ χ' => ⟨fun ⟨i⟩ => ?_, ?_⟩⟩
  · refine ⟨RelativeCenter.isoMk (Iso.refl (𝟙_ _)) fun V hV => ?_⟩
    show 𝟙 (𝟙_ _) ▷ V ≫ (λ_ V).hom ≫ (ρ_ V).inv =
      ((λ_ V).hom ≫ (VecG.characterAut 1 V).hom ≫ (ρ_ V).inv) ≫ V ◁ 𝟙 (𝟙_ _)
    rw [h1]
    simp
  · refine ⟨RelativeCenter.isoMk (λ_ (𝟙_ _)) fun V hV => ?_⟩
    show (λ_ (𝟙_ _)).hom ▷ V ≫ (λ_ V).hom ≫ (VecG.characterAut (χ * χ') V).hom ≫ (ρ_ V).inv =
      ((α_ (𝟙_ _) (𝟙_ _) V).hom ≫
        𝟙_ _ ◁ ((λ_ V).hom ≫ (VecG.characterAut χ' V).hom ≫ (ρ_ V).inv) ≫
        (α_ (𝟙_ _) V (𝟙_ _)).inv ≫
        ((λ_ V).hom ≫ (VecG.characterAut χ V).hom ≫ (ρ_ V).inv) ▷ 𝟙_ _ ≫
        (α_ V (𝟙_ _) (𝟙_ _)).hom) ≫ V ◁ (λ_ (𝟙_ _)).hom
    rw [ha]
    monoidal
  · ext g
    have hf : ∀ (V : VecG ℂ ω) (_ : V ≅ VecG.single ℂ ω g) (f f' : 𝟙_ (VecG ℂ ω) ⟶ 𝟙_ _),
        f ≫ f' = 𝟙 _ → f ▷ V ≫ (λ_ V).hom ≫ (VecG.characterAut χ' V).hom ≫ (ρ_ V).inv =
          ((λ_ V).hom ≫ (VecG.characterAut χ V).hom ≫ (ρ_ V).inv) ≫ V ◁ f →
        (χ g : ℂ) = χ' g := fun V j f f' hff h => by
      obtain ⟨c, hc⟩ : ∃ c : ℂ, f = c • 𝟙 (𝟙_ _) := ⟨_, VecG.single_hom_eq_smul_id f⟩
      rw [VecG.characterAut_hom_of_iso_single χ j, VecG.characterAut_hom_of_iso_single χ' j, hc,
        MonoidalLinear.smul_whiskerRight, MonoidalCategory.id_whiskerRight,
        MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id] at h
      simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id,
        smul_smul] at h
      have hu : (λ_ V).hom ≫ (ρ_ V).inv ≠ 0 := fun h0 => by
        have := congrArg (fun m => j.inv ≫ (λ_ V).inv ≫ m ≫ (ρ_ V).hom ≫ j.hom) h0
        exact VecG.id_single_ne_zero g (by simpa using this)
      have hc0 : c ≠ 0 := fun h0 => VecG.id_single_ne_zero (k := ℂ) (ω := ω) (1 : G) <| by
        rw [hc, h0, zero_smul, zero_comp] at hff
        exact hff.symm
      rw [← sub_eq_zero, ← sub_smul] at h
      have h2 := sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right hu)
      exact mul_left_cancel₀ hc0 (h2.symm.trans (mul_comm _ _))
    exact hf _ (Iso.refl _) i.hom.f i.inv.f (congrArg (fun m => m.f) i.hom_inv_id)
      (i.hom.comm _ fun _ => rfl)
  · rintro rfl
    exact ⟨Iso.refl _⟩

end VecG

end TensorCat.GCentreSanity

end

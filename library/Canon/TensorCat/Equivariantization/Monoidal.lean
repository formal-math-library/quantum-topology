/-
The monoidal structure on the category of equivariant objects.
-/
import Canon.TensorCat.Equivariantization.Basic
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# The tensor product of equivariant objects

For an action `T` of a group on a monoidal category `C`, the category `Equivariant T` is
monoidal: the tensor product of `(X, u)` and `(Y, v)` is `X ⊗ Y` with the isomorphisms
`T_g (X ⊗ Y) ≅ T_g X ⊗ T_g Y ≅ X ⊗ Y` given by the monoidal structure of `T_g` followed by
`u_g ⊗ v_g`, the unit is the unit of `C` with the unit isomorphisms of the `T_g`, and
morphisms, associator and unitors are those of `C`. The forgetful functor is monoidal.

* `TensorCat.Equivariant.monoidalCategory`: this monoidal structure.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

universe w v u

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace GroupAction

variable (T : GroupAction G C)

theorem γ_app_tensor (g h : G) (X Y : C) :
    (T.γ g h).hom.app (X ⊗ Y) ≫ δ (T.F (g * h)) X Y =
      (T.F g).map (δ (T.F h) X Y) ≫ δ (T.F g) _ _ ≫
        ((T.γ g h).hom.app X ⊗ₘ (T.γ g h).hom.app Y) := by
  have h1 := NatTrans.IsMonoidal.tensor (τ := (T.γ g h).hom) (X := X) (Y := Y)
  rw [← cancel_epi (μ (T.F h ⋙ T.F g) X Y), reassoc_of% h1]
  simp

theorem γ_app_unit (g h : G) :
    (T.γ g h).hom.app (𝟙_ C) ≫ η (T.F (g * h)) = (T.F g).map (η (T.F h)) ≫ η (T.F g) := by
  have h1 := NatTrans.IsMonoidal.unit (τ := (T.γ g h).hom)
  rw [← cancel_epi (ε (T.F h ⋙ T.F g)), reassoc_of% h1]
  simp

end GroupAction

namespace Equivariant

variable {T : GroupAction G C}

theorem tensor_comm (X Y : Equivariant T) (g h : G) :
    (T.F g).map ((μIso (T.F h) X.obj Y.obj).symm ≪≫ (X.u h ⊗ᵢ Y.u h)).hom ≫
        ((μIso (T.F g) X.obj Y.obj).symm ≪≫ (X.u g ⊗ᵢ Y.u g)).hom =
      (T.γ g h).hom.app (X.obj ⊗ Y.obj) ≫
        ((μIso (T.F (g * h)) X.obj Y.obj).symm ≪≫ (X.u (g * h) ⊗ᵢ Y.u (g * h))).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, μIso_inv, tensorIso_hom]
  rw [reassoc_of% T.γ_app_tensor g h]
  simp only [Functor.map_comp, Category.assoc]
  rw [← δ_natural_assoc, tensorHom_comp_tensorHom, X.comm, Y.comm, ← tensorHom_comp_tensorHom]

theorem whiskerLeft_comm (X : Equivariant T) {Y Z : Equivariant T} (f : Y ⟶ Z) (g : G) :
    (T.F g).map (X.obj ◁ f.1) ≫ ((μIso (T.F g) X.obj Z.obj).symm ≪≫ (X.u g ⊗ᵢ Z.u g)).hom =
      ((μIso (T.F g) X.obj Y.obj).symm ≪≫ (X.u g ⊗ᵢ Y.u g)).hom ≫ X.obj ◁ f.1 := by
  have := f.2 g
  simp [tensorHom_def, ← δ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp, this,
    whisker_exchange_assoc]

theorem whiskerRight_comm {X Y : Equivariant T} (f : X ⟶ Y) (Z : Equivariant T) (g : G) :
    (T.F g).map (f.1 ▷ Z.obj) ≫ ((μIso (T.F g) Y.obj Z.obj).symm ≪≫ (Y.u g ⊗ᵢ Z.u g)).hom =
      ((μIso (T.F g) X.obj Z.obj).symm ≪≫ (X.u g ⊗ᵢ Z.u g)).hom ≫ f.1 ▷ Z.obj := by
  have := f.2 g
  simp [tensorHom_def', ← δ_natural_left_assoc, ← MonoidalCategory.comp_whiskerRight, this,
    ← whisker_exchange_assoc]

theorem associator_comm (X Y Z : Equivariant T) (g : G) :
    (T.F g).map (α_ X.obj Y.obj Z.obj).hom ≫
        ((μIso (T.F g) X.obj (Y.obj ⊗ Z.obj)).symm ≪≫
          (X.u g ⊗ᵢ ((μIso (T.F g) Y.obj Z.obj).symm ≪≫ (Y.u g ⊗ᵢ Z.u g)))).hom =
      ((μIso (T.F g) (X.obj ⊗ Y.obj) Z.obj).symm ≪≫
          (((μIso (T.F g) X.obj Y.obj).symm ≪≫ (X.u g ⊗ᵢ Y.u g)) ⊗ᵢ Z.u g)).hom ≫
        (α_ X.obj Y.obj Z.obj).hom := by
  have h1 : (X.u g).hom ⊗ₘ (δ (T.F g) Y.obj Z.obj ≫ ((Y.u g).hom ⊗ₘ (Z.u g).hom)) =
      (T.F g).obj X.obj ◁ δ (T.F g) Y.obj Z.obj ≫
        ((X.u g).hom ⊗ₘ ((Y.u g).hom ⊗ₘ (Z.u g).hom)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  have h2 : (δ (T.F g) X.obj Y.obj ≫ ((X.u g).hom ⊗ₘ (Y.u g).hom)) ⊗ₘ (Z.u g).hom =
      δ (T.F g) X.obj Y.obj ▷ (T.F g).obj Z.obj ≫
        (((X.u g).hom ⊗ₘ (Y.u g).hom) ⊗ₘ (Z.u g).hom) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  simp only [Iso.trans_hom, Iso.symm_hom, μIso_inv, tensorIso_hom, Category.assoc]
  rw [h1, h2, Category.assoc, associator_naturality,
    Functor.OplaxMonoidal.associativity_assoc (T.F g)]

theorem leftUnitor_comm (X : Equivariant T) (g : G) :
    (T.F g).map (λ_ X.obj).hom ≫ (X.u g).hom =
      ((μIso (T.F g) (𝟙_ C) X.obj).symm ≪≫ ((εIso (T.F g)).symm ⊗ᵢ X.u g)).hom ≫
        (λ_ X.obj).hom := by
  simp [δ_comp_η_tensorHom_assoc]

theorem rightUnitor_comm (X : Equivariant T) (g : G) :
    (T.F g).map (ρ_ X.obj).hom ≫ (X.u g).hom =
      ((μIso (T.F g) X.obj (𝟙_ C)).symm ≪≫ (X.u g ⊗ᵢ (εIso (T.F g)).symm)).hom ≫
        (ρ_ X.obj).hom := by
  simp [δ_comp_tensorHom_η_assoc]

/-- The tensor product, the unit object, the associator and the unitors of equivariant
objects. -/
abbrev monoidalCategoryStruct : MonoidalCategoryStruct (Equivariant T) where
  tensorObj X Y :=
    { obj := X.obj ⊗ Y.obj
      u := fun g => (μIso (T.F g) X.obj Y.obj).symm ≪≫ (X.u g ⊗ᵢ Y.u g)
      comm := tensor_comm X Y }
  whiskerLeft X _ _ f := ⟨X.obj ◁ f.1, whiskerLeft_comm X f⟩
  whiskerRight f Z := ⟨f.1 ▷ Z.obj, whiskerRight_comm f Z⟩
  tensorUnit :=
    { obj := 𝟙_ C
      u := fun g => (εIso (T.F g)).symm
      comm := fun g h => (T.γ_app_unit g h).symm }
  associator X Y Z := isoMk (α_ X.obj Y.obj Z.obj) (associator_comm X Y Z)
  leftUnitor X := isoMk (λ_ X.obj) (leftUnitor_comm X)
  rightUnitor X := isoMk (ρ_ X.obj) (rightUnitor_comm X)

/-- The monoidal structure of the category of equivariant objects: the tensor product of
`(X, u)` and `(Y, v)` is `X ⊗ Y` with the isomorphisms
`T_g (X ⊗ Y) ≅ T_g X ⊗ T_g Y ≅ X ⊗ Y` given by the inverse of the tensorator of `T_g`
followed by `u_g ⊗ v_g`; the unit object is the unit of `C` with the inverses of the unit
isomorphisms `𝟙 ≅ T_g 𝟙`; tensor products of morphisms, the associator and the unitors are
those of `C`. It is the monoidal structure for which the forgetful functor to `C` is
monoidal with identity structure isomorphisms.

See more: egno-tensor-categories p.53 -/
instance monoidalCategory : MonoidalCategory (Equivariant T) :=
  letI : MonoidalCategoryStruct (Equivariant T) := monoidalCategoryStruct
  Monoidal.induced (forget T)
    { μIso := fun _ _ => Iso.refl _
      εIso := Iso.refl _
      whiskerLeft_eq := fun _ _ _ _ => (Category.id_comp _).symm.trans
        (congrArg _ (Category.comp_id _).symm)
      whiskerRight_eq := fun _ _ => (Category.id_comp _).symm.trans
        (congrArg _ (Category.comp_id _).symm)
      tensorHom_eq := fun f g => by
        change f.1 ▷ _ ≫ _ ◁ g.1 = 𝟙 _ ≫ (f.1 ⊗ₘ g.1) ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id, tensorHom_def]
      associator_eq := fun X Y Z => by
        change (α_ X.obj Y.obj Z.obj).hom =
          (𝟙 _ ≫ (𝟙 (X.obj ⊗ Y.obj) ⊗ₘ 𝟙 Z.obj)) ≫ (α_ X.obj Y.obj Z.obj).hom ≫
            (𝟙 X.obj ⊗ₘ 𝟙 (Y.obj ⊗ Z.obj)) ≫ 𝟙 _
        simp
      leftUnitor_eq := fun X => by
        change (λ_ X.obj).hom = (𝟙 _ ≫ (𝟙 (𝟙_ C) ⊗ₘ 𝟙 X.obj)) ≫ (λ_ X.obj).hom
        simp
      rightUnitor_eq := fun X => by
        change (ρ_ X.obj).hom = (𝟙 _ ≫ (𝟙 X.obj ⊗ₘ 𝟙 (𝟙_ C))) ≫ (ρ_ X.obj).hom
        simp }

end Equivariant

end TensorCat

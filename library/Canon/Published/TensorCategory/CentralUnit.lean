/-
Central objects over the unit object and tensor automorphisms of the identity functor.
-/
import Canon.Lemmas.Center.LaxHalfBraiding
import Canon.Published.TensorCategory.IdentityAut
import Canon.TensorCat.DrinfeldCenter
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Central objects over the unit object

A half-braiding on the unit object of a monoidal category `C` is the same as a tensor automorphism
of the identity functor of `C`. So the objects of the Drinfeld centre that lie over the unit object
are classified by these automorphisms. For a fusion category they are the invertible subobjects of
the image of the unit object under the right adjoint of the forgetful functor.

## Main definitions

* `Published.TensorCategory.centralUnit ψ`: the unit object with the half-braiding given by a
  tensor automorphism `ψ` of the identity functor.
* `Published.TensorCategory.centralUnitAut Z e`: the tensor automorphism of the identity functor
  given by an object `Z` of the Drinfeld centre and an isomorphism `e` from its underlying object
  to the unit object.
-/

noncomputable section

namespace Published.TensorCategory

open CategoryTheory MonoidalCategory TensorCat

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ### From automorphisms to central objects -/

/-- The unit object of `C` as an object of the Drinfeld centre, with the half-braiding that a tensor
automorphism `ψ` of the identity functor gives: at an object `U` it is `𝟙 ⊗ U ≅ U ≅ U ≅ U ⊗ 𝟙`, with
the component of `ψ` at `U` in the middle.

See more: eno-weakly-group-theoretical p.7
See more: egno-tensor-categories p.296
Convention: `C` is any monoidal category and `ψ` any tensor automorphism; in the first source `C` is a graded fusion category and `ψ` is the scalar `π(g)` in degree `g`, for a representation `π` of the group, here one of dimension one. -/
def centralUnit (ψ : Aut (LaxMonoidalFunctor.of (𝟭 C))) : DrinfeldCenter C :=
  DrinfeldCenter.mk (𝟙_ C)
    { β := fun U => λ_ U ≪≫ identityAutApp ψ U ≪≫ (ρ_ U).symm
      monoidal := fun U V => by
        simp only [Iso.trans_hom, Iso.symm_hom, identityAutApp_tensor, tensorHom_def]
        monoidal
      naturality := fun {U V} f => by
        simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, leftUnitor_naturality_assoc]
        rw [reassoc_of% identityAutApp_naturality ψ f, rightUnitor_inv_naturality] }

/-! ### From central objects to automorphisms -/

/-- For an object `Z` of the Drinfeld centre whose underlying object is identified with the unit
object by `e`, the isomorphism `U ≅ 𝟙 ⊗ U ≅ Z ⊗ U ≅ U ⊗ Z ≅ U ⊗ 𝟙 ≅ U` formed with the half-braiding
of `Z` at `U`. -/
def centralUnitIso (Z : DrinfeldCenter C) (e : (DrinfeldCenter.forget C).obj Z ≅ 𝟙_ C) (U : C) :
    U ≅ U :=
  (λ_ U).symm ≪≫ whiskerRightIso e.symm U ≪≫ DrinfeldCenter.halfBraiding Z U ≪≫
    whiskerLeftIso U e ≪≫ ρ_ U

/-- The isomorphism of a central object over the unit object, as a morphism. -/
theorem centralUnitIso_hom (Z : DrinfeldCenter C) (e : (DrinfeldCenter.forget C).obj Z ≅ 𝟙_ C)
    (U : C) :
    (centralUnitIso Z e U).hom = (λ_ U).inv ≫ e.inv ▷ U ≫ (DrinfeldCenter.halfBraiding Z U).hom ≫
      U ◁ e.hom ≫ (ρ_ U).hom :=
  rfl

/-- The isomorphisms of a central object over the unit object commute with every morphism. -/
theorem centralUnitIso_naturality (Z : DrinfeldCenter C)
    (e : (DrinfeldCenter.forget C).obj Z ≅ 𝟙_ C) {U V : C} (f : U ⟶ V) :
    f ≫ (centralUnitIso Z e V).hom = (centralUnitIso Z e U).hom ≫ f := by
  have h := DrinfeldCenter.halfBraiding_naturality Z f
  simp only [centralUnitIso_hom, Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, reassoc_of% h,
    ← whisker_exchange_assoc, rightUnitor_naturality]

/-- The unit constraint of an object isomorphic to the unit object, carried to the unit object, is
trivial. -/
theorem centralUnitIso_unit_aux {X : C} (e : X ≅ 𝟙_ C) :
    (λ_ (𝟙_ C)).inv ≫ e.inv ▷ 𝟙_ C ≫ ((ρ_ X).hom ≫ (λ_ X).inv) ≫ 𝟙_ C ◁ e.hom ≫
      (ρ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C) := by
  simp [unitors_inv_equal]

/-- The isomorphism of a central object over the unit object is trivial at the unit object. -/
theorem centralUnitIso_unit (Z : DrinfeldCenter C) (e : (DrinfeldCenter.forget C).obj Z ≅ 𝟙_ C) :
    (centralUnitIso Z e (𝟙_ C)).hom = 𝟙 (𝟙_ C) := by
  have h : (DrinfeldCenter.halfBraiding Z (𝟙_ C)).hom = (ρ_ _).hom ≫ (λ_ _).inv :=
    HalfBraiding.β_unit_hom (Sigma.snd (show Center C from Z))
  rw [centralUnitIso_hom, h]
  exact centralUnitIso_unit_aux e

/-- The composite of two exchanges with an object isomorphic to the unit object, carried to the unit
object, is the tensor product of the two. -/
theorem centralUnitIso_tensor_aux {X U V : C} (e : X ≅ 𝟙_ C) (b : X ⊗ U ⟶ U ⊗ X)
    (c : X ⊗ V ⟶ V ⊗ X) :
    (λ_ (U ⊗ V)).inv ≫ e.inv ▷ (U ⊗ V) ≫ ((α_ X U V).inv ≫ b ▷ V ≫ (α_ U X V).hom ≫ U ◁ c ≫
        (α_ U V X).inv) ≫ (U ⊗ V) ◁ e.hom ≫ (ρ_ (U ⊗ V)).hom =
      ((λ_ U).inv ≫ e.inv ▷ U ≫ b ≫ U ◁ e.hom ≫ (ρ_ U).hom) ⊗ₘ
        ((λ_ V).inv ≫ e.inv ▷ V ≫ c ≫ V ◁ e.hom ≫ (ρ_ V).hom) := by
  have h : (U ◁ e.hom ≫ (ρ_ U).hom) ▷ V ≫ U ◁ ((λ_ V).inv ≫ e.inv ▷ V) = (α_ U X V).hom := by
    calc
      _ = (α_ U X V).hom ≫ U ◁ ((e.hom ≫ e.inv) ▷ V) := by monoidal
      _ = _ := by simp
  calc
    _ = ((λ_ U).inv ≫ e.inv ▷ U ≫ b) ▷ V ≫ (α_ U X V).hom ≫
        U ◁ (c ≫ V ◁ e.hom ≫ (ρ_ V).hom) := by monoidal
    _ = _ := by
      rw [← h, tensorHom_def]
      simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]

/-- The isomorphism of a central object over the unit object at a tensor product is the tensor
product of the isomorphisms at the factors. -/
theorem centralUnitIso_tensor (Z : DrinfeldCenter C) (e : (DrinfeldCenter.forget C).obj Z ≅ 𝟙_ C)
    (U V : C) :
    (centralUnitIso Z e (U ⊗ V)).hom =
      (centralUnitIso Z e U).hom ⊗ₘ (centralUnitIso Z e V).hom := by
  rw [centralUnitIso_hom, DrinfeldCenter.halfBraiding_tensor]
  exact centralUnitIso_tensor_aux e _ _

/-- The tensor automorphism of the identity functor of `C` given by an object `Z` of the Drinfeld
centre and an isomorphism `e` from its underlying object to the unit object: at an object `U` it is
the composite `U ≅ 𝟙 ⊗ U ≅ Z ⊗ U ≅ U ⊗ Z ≅ U ⊗ 𝟙 ≅ U`, with the half-braiding of `Z` in the middle.

See more: eno-weakly-group-theoretical p.7
See more: egno-tensor-categories p.296
Convention: the half-braiding is taken in the direction `Z ⊗ U ≅ U ⊗ Z` of formula (2) of the first source, so that the central object of a tensor automorphism gives this automorphism back; the other direction, which the same page also uses, gives the inverse automorphism. -/
def centralUnitAut (Z : DrinfeldCenter C) (e : (DrinfeldCenter.forget C).obj Z ≅ 𝟙_ C) :
    Aut (LaxMonoidalFunctor.of (𝟭 C)) :=
  identityAutMk (centralUnitIso Z e) (centralUnitIso_naturality Z e) (centralUnitIso_unit Z e)
    (centralUnitIso_tensor Z e)

end Published.TensorCategory

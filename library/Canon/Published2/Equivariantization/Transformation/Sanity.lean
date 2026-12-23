/-
Tests for the transformation of equivariantizations induced by a transformation.
-/
import Canon.Lemmas.TensorCat.Gauging.RepRestriction
import Canon.Lemmas.TensorCat.Gauging.TwistedIdentity
import Canon.Published2.Equivariantization.Transformation
import Canon.Published2.EquivariantFunctor.Equivariantization

/-!
# Tests for the equivariantization on transformations

* The underlying transformation, the monoidal structure, identities and composites.
* The induced transformation is the one that a morphism of equivariant functors induces.
* The representations of the group with two elements: the sign acts on every representation and
  gives a transformation of the identity; on the sign representation the induced transformation is
  `-1`.
-/

namespace Published2.Equivariantization.TransformationSanity

open CategoryTheory MonoidalCategory TensorCat BraidedGCrossed

universe w w' v u

section General

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {X Y : BraidedGCrossedFusion.{w, w', v, u} k G}

/-- The underlying natural transformation is the given one. -/
theorem transformation_forget {F F' : X ⟶ Y} (τ : F ⟶ F') :
    Functor.whiskerRight (transformation τ) (Equivariant.forget Y.crossed.action) =
      Functor.whiskerLeft (Equivariant.forget X.crossed.action) τ.app :=
  rfl

/-- The induced transformation is monoidal. -/
theorem transformation_isMonoidal {F F' : X ⟶ Y} (τ : F ⟶ F') :
    NatTrans.IsMonoidal (transformation τ) where
  unit := Equivariant.hom_ext τ.isMonoidal.unit
  tensor A B := Equivariant.hom_ext ((τ.isMonoidal.tensor A.obj B.obj).trans
    (congrArg (· ≫ _) (tensorHom_def (τ.app.app A.obj) (τ.app.app B.obj))))

/-- An identity induces the identity, and a composite the composite. -/
theorem transformation_id_comp {F F' F'' : X ⟶ Y} (τ : F ⟶ F') (τ' : F' ⟶ F'') :
    transformation (𝟙 F) = 𝟙 (BraidedGCrossed.Hom.equivariantFunctor F) ∧
      transformation (τ ≫ τ') = transformation τ ≫ transformation τ' :=
  ⟨rfl, rfl⟩

end General

section Equivariant

universe v' u'

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {S : BraidedGCrossed k G C} {S' : BraidedGCrossed k G D}

/-- A functor of braided `G`-crossed categories, as an equivariant functor between the underlying
categories with their actions of `G`. -/
def toEquivariantFunctor (F : Hom S S') :
    EquivariantFunctor S.action.toCategoryGroupAction S'.action.toCategoryGroupAction where
  functor := F.functor
  iso := F.η
  isEquivariant g h X := (F.η_γ g h X).symm

/-- At every equivariant object, the induced transformation is the one that the transformation
induces as a morphism of equivariant functors. -/
theorem transformation_eq_equivariantizationMap {F F' : Hom S S'} (τ : Hom₂ F F')
    (X : Equivariant S.action) :
    ((transformation τ).app X).1 =
      ((EquivariantFunctor.equivariantizationMap
        (show toEquivariantFunctor F ⟶ toEquivariantFunctor F' from ⟨τ.app, τ.comm⟩)).app
          ((EquivariantObject.equivalenceEquivariant S.action).functor.obj X)).hom :=
  rfl

end Equivariant

open BraidedGCrossedFusion BraidedFusionContainingRep

/-- The transformation induced by the identity fixes the elements of the sign representation. -/
theorem transformation_id_apply (x : ℚ) :
    ((transformation (𝟙 (𝟙 (repTrivial ℚ ℤˣ)))).app
      (withTrivialStructure Gauging.signRep)).1.hom.hom x = x :=
  rfl

/-- The sign of the group with two elements, acting on all representations, is a transformation of
the identity functor. -/
noncomputable def sign : 𝟙 (repTrivial ℚ ℤˣ) ⟶ 𝟙 (repTrivial ℚ ℤˣ) :=
  show Hom₂ _ _ from
  { app := (centralIso (-1) fun h => mul_comm h _).hom
    isMonoidal := centralIso_isMonoidal _ _
    comm := fun _ _ => (Category.id_comp _).trans (Category.comp_id _).symm }

/-- The transformation induced by the sign is multiplication by `-1` on the sign representation. -/
theorem transformation_sign_apply (x : ℚ) :
    ((transformation sign).app (withTrivialStructure Gauging.signRep)).1.hom.hom x = -x := by
  change (((-1 : ℤˣ) : ℤ) : ℚ) • x = -x
  simp

end Published2.Equivariantization.TransformationSanity

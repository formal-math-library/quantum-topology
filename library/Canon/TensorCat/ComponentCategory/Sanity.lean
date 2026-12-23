import Canon.TensorCat.ComponentCategory
import Canon.TensorCat.Component.Sanity
import Canon.Lemmas.TensorCat.ComponentFusion
import Canon.Lemmas.TensorCat.ComponentRing
import Canon.Lemmas.TensorCat.PairUnitComponent
import Canon.Lemmas.TensorCat.UnitComponentFamily
import Canon.TensorCat.Witnesses.PairCategory
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Tests for the monoidal structure of a diagonal component

The component `C_pp` of a direct summand `U` of the unit object, `p = r ≫ i`: its unit object
is `U`, its tensor product and associativity constraint are those of `C`, its unit
constraints restrict those of `C`, and duals in `C` are duals in the component. Its objects
are those isomorphic to `U ⊗ Y ⊗ U`, equivalently those on which `U` acts as a unit from both
sides; the inclusion into `C` is a monoidal functor only when `p` is the identity, in which
case the component is `C` itself. For the first summand of the unit of a direct sum `C₁ × C₂`
the component is `C₁`, and objects `(X, Y)` with `Y` non-zero lie outside it. Two retracts with
the same idempotent give monoidally equivalent components, and the units of the components of
orthogonal idempotents have zero tensor product (Exercise 4.3.3). The diagonal components of
a multifusion category are multifusion categories, and fusion categories exactly when the
summand of the unit object is simple (Remark 4.3.4 (3)); for a simple summand the tensor
product of non-zero objects of the component is non-zero (Exercise 4.3.11 (1)).

In a multiring category (locally finite, tensor product bilinear and exact in each variable)
the endomorphisms of the unit object form a semisimple algebra (Theorem 4.3.1), a complete
orthogonal family of summands of the unit object decomposes every object and the morphisms
between different components vanish (4.1), duals send `C_ij` to `C_ji`, the component of an
indecomposable summand is a ring category (Remark 4.3.4 (3)), and with duals that summand is
simple (Theorem 4.3.8).
-/

namespace TensorCat

namespace ComponentCategorySanity

open CategoryTheory MonoidalCategory Limits

universe w v u

section Structure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {U : C} (R : Retract U (𝟙_ C))

/-- The unit object of the component is the summand `U` of the unit object of `C`. -/
theorem tensorUnit_obj :
    (𝟙_ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory).obj = U :=
  rfl

/-- The tensor product of the component is the tensor product of `C`, in the same order. -/
theorem tensorObj_obj (X Y : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) :
    (X ⊗ Y).obj = X.obj ⊗ Y.obj :=
  rfl

/-- The tensor product of morphisms of the component is that of `C`. -/
theorem tensorHom_hom {X₁ Y₁ X₂ Y₂ : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : (f ⊗ₘ g).hom = f.hom ⊗ₘ g.hom :=
  rfl

/-- The associativity constraint of the component is that of `C`. -/
theorem associator_hom_hom
    (X Y Z : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) :
    (α_ X Y Z).hom.hom = (α_ X.obj Y.obj Z.obj).hom :=
  rfl

/-- The left unit constraint `U ⊗ X ≅ X` of the component is the left unit constraint of `C`
restricted along the inclusion of `U` into the unit object. -/
theorem leftUnitor_hom_hom (X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) :
    (λ_ X).hom.hom = R.i ▷ X.obj ≫ (λ_ X.obj).hom :=
  rfl

/-- The right unit constraint `X ⊗ U ≅ X` of the component is the right unit constraint of
`C` restricted along the inclusion of `U` into the unit object. -/
theorem rightUnitor_hom_hom (X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) :
    (ρ_ X).hom.hom = X.obj ◁ R.i ≫ (ρ_ X.obj).hom :=
  rfl

/-- The inverse of the left unit constraint of the component, followed by the inclusion of
`U` into the unit object, is the inverse of the left unit constraint of `C`. -/
theorem leftUnitor_inv_hom_comp
    (X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) :
    (λ_ X).inv.hom ≫ R.i ▷ X.obj = (λ_ X.obj).inv := by
  change ((λ_ X.obj).inv ≫ R.r ▷ X.obj) ≫ R.i ▷ X.obj = (λ_ X.obj).inv
  rw [Category.assoc, ← comp_whiskerRight, X.property.1, Category.comp_id]

/-- The inverse of the right unit constraint of the component, followed by the inclusion of
`U` into the unit object, is the inverse of the right unit constraint of `C`. -/
theorem rightUnitor_inv_hom_comp
    (X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) :
    (ρ_ X).inv.hom ≫ X.obj ◁ R.i = (ρ_ X.obj).inv := by
  change ((ρ_ X.obj).inv ≫ X.obj ◁ R.r) ≫ X.obj ◁ R.i = (ρ_ X.obj).inv
  rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, X.property.2, Category.comp_id]

/-- The unit object of the component is isomorphic to the unit object of `C` only when the
idempotent of `U` is the identity, that is, when `U` is the whole unit object. -/
theorem tensorUnit_obj_iso_iff :
    Nonempty ((𝟙_ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory).obj ≅ 𝟙_ C) ↔
      R.r ≫ R.i = 𝟙 (𝟙_ C) := by
  constructor
  · rintro ⟨e'⟩
    have e : U ≅ 𝟙_ C := e'
    have hU : componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) U := componentSubcategory_retract R
    have h₁ : (R.r ≫ R.i) ▷ 𝟙_ C = 𝟙 _ := by
      calc (R.r ≫ R.i) ▷ 𝟙_ C = (R.r ≫ R.i) ▷ 𝟙_ C ≫ 𝟙_ C ◁ e.inv ≫ 𝟙_ C ◁ e.hom := by
            rw [← MonoidalCategory.whiskerLeft_comp]; simp
        _ = 𝟙 _ := by
            rw [← whisker_exchange_assoc, hU.1, Category.id_comp,
              ← MonoidalCategory.whiskerLeft_comp]; simp
    rw [whiskerRight_id] at h₁
    have := congrArg (fun f => (ρ_ (𝟙_ C)).inv ≫ f ≫ (ρ_ (𝟙_ C)).hom) h₁
    simpa using this
  · intro h
    exact ⟨⟨R.i, R.r, R.retract, h⟩⟩

end Structure

section Duals

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {U : C} (R : Retract U (𝟙_ C))

/-- Duals in `C` are duals in the component: if `(X, Y)` is an exact pairing in `C` of two
objects of the component, then it is an exact pairing in the component, with coevaluation
`U ⟶ 𝟙_ C ⟶ X ⊗ Y` and evaluation `Y ⊗ X ⟶ 𝟙_ C ⟶ U`. -/
theorem nonempty_exactPairing
    (X Y : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)
    [ExactPairing X.obj Y.obj] : Nonempty (ExactPairing X Y) := by
  refine ⟨{ coevaluation' := ObjectProperty.homMk (R.i ≫ η_ X.obj Y.obj)
            evaluation' := ObjectProperty.homMk (ε_ X.obj Y.obj ≫ R.r)
            coevaluation_evaluation' := ?_
            evaluation_coevaluation' := ?_ }⟩
  · apply ObjectProperty.hom_ext
    change Y.obj ◁ (R.i ≫ η_ X.obj Y.obj) ≫ (α_ Y.obj X.obj Y.obj).inv ≫
        (ε_ X.obj Y.obj ≫ R.r) ▷ Y.obj =
      (Y.obj ◁ R.i ≫ (ρ_ Y.obj).hom) ≫ (λ_ Y.obj).inv ≫ R.r ▷ Y.obj
    rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.assoc,
      ExactPairing.coevaluation_evaluation_assoc]
  · apply ObjectProperty.hom_ext
    change (R.i ≫ η_ X.obj Y.obj) ▷ X.obj ≫ (α_ X.obj Y.obj X.obj).hom ≫
        X.obj ◁ (ε_ X.obj Y.obj ≫ R.r) =
      (R.i ▷ X.obj ≫ (λ_ X.obj).hom) ≫ (ρ_ X.obj).inv ≫ X.obj ◁ R.r
    rw [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
      ExactPairing.evaluation_coevaluation_assoc]

/-- If `C` is rigid, so is the component: the duals of an object of the component, taken in
`C`, lie in the component and are its duals there. -/
theorem nonempty_rigidCategory [RigidCategory C] :
    Nonempty (RigidCategory (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) := by
  refine ⟨{ rightDual := fun X => ?_, leftDual := fun X => ?_ }⟩
  · exact
      { rightDual := ⟨X.objᘁ, ComponentSanity.rightDual_mem X.obj X.property⟩
        exact := (nonempty_exactPairing R X
          ⟨X.objᘁ, ComponentSanity.rightDual_mem X.obj X.property⟩).some }
  · exact
      { leftDual := ⟨ᘁX.obj, ComponentSanity.leftDual_mem X.obj X.property⟩
        exact := (nonempty_exactPairing R
          ⟨ᘁX.obj, ComponentSanity.leftDual_mem X.obj X.property⟩ X).some }

/-- Conversely, duals in the component are duals in `C`: an exact pairing in the component is
an exact pairing in `C` of the underlying objects. -/
theorem nonempty_exactPairing_obj
    (X Y : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)
    [ExactPairing X Y] : Nonempty (ExactPairing X.obj Y.obj) :=
  ⟨exactPairingOfComponent R X Y⟩

/-- The unit object of the component, that is the summand `U` of the unit object of `C`, is
its own left and right dual in `C` (Exercise 4.3.3). -/
theorem nonempty_exactPairing_tensorUnit :
    Nonempty (ExactPairing
      (𝟙_ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory).obj
      (𝟙_ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory).obj) :=
  ⟨retractExactPairing R⟩

end Duals

section Identity

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- For the identity retract of the unit object every object of `C` lies in the component. -/
theorem refl_mem (X : C) :
    componentSubcategory ((Retract.refl (𝟙_ C)).r ≫ (Retract.refl (𝟙_ C)).i)
      ((Retract.refl (𝟙_ C)).r ≫ (Retract.refl (𝟙_ C)).i) X := by
  constructor <;> simp [Retract.refl]

/-- For the identity retract of the unit object the inclusion of the component into `C` is
an equivalence. -/
theorem refl_ι_isEquivalence :
    (ObjectProperty.ι (componentSubcategory ((Retract.refl (𝟙_ C)).r ≫ (Retract.refl (𝟙_ C)).i)
      ((Retract.refl (𝟙_ C)).r ≫ (Retract.refl (𝟙_ C)).i))).IsEquivalence :=
  { essSurj := ⟨fun X => ⟨⟨X, refl_mem C X⟩, ⟨Iso.refl _⟩⟩⟩ }

variable {C}

/-- For the identity retract of the unit object the left unit constraint of the component is
that of `C`. -/
theorem refl_leftUnitor_hom_hom
    (X : (componentSubcategory ((Retract.refl (𝟙_ C)).r ≫ (Retract.refl (𝟙_ C)).i)
      ((Retract.refl (𝟙_ C)).r ≫ (Retract.refl (𝟙_ C)).i)).FullSubcategory) :
    (λ_ X).hom.hom = (λ_ X.obj).hom := by
  change (Retract.refl (𝟙_ C)).i ▷ X.obj ≫ (λ_ X.obj).hom = (λ_ X.obj).hom
  simp [Retract.refl]

/-- For the identity retract of the unit object the right unit constraint of the component
is that of `C`. -/
theorem refl_rightUnitor_hom_hom
    (X : (componentSubcategory ((Retract.refl (𝟙_ C)).r ≫ (Retract.refl (𝟙_ C)).i)
      ((Retract.refl (𝟙_ C)).r ≫ (Retract.refl (𝟙_ C)).i)).FullSubcategory) :
    (ρ_ X).hom.hom = (ρ_ X.obj).hom := by
  change X.obj ◁ (Retract.refl (𝟙_ C)).i ≫ (ρ_ X.obj).hom = (ρ_ X.obj).hom
  simp [Retract.refl]

variable (C) in
/-- For the identity retract of the unit object the component is `C` as a monoidal category:
the inclusion is a monoidal functor, with identity structure maps, and an equivalence. -/
theorem exists_refl_ι_monoidal_isEquivalence :
    ∃ _ : (ObjectProperty.ι (componentSubcategory
        ((Retract.refl (𝟙_ C)).r ≫ (Retract.refl (𝟙_ C)).i)
        ((Retract.refl (𝟙_ C)).r ≫ (Retract.refl (𝟙_ C)).i))).Monoidal,
      (ObjectProperty.ι (componentSubcategory
        ((Retract.refl (𝟙_ C)).r ≫ (Retract.refl (𝟙_ C)).i)
        ((Retract.refl (𝟙_ C)).r ≫ (Retract.refl (𝟙_ C)).i))).IsEquivalence :=
  ⟨Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun X Y => Iso.refl _
      μIso_hom_natural_left := fun {X Y} f X' => by
        change f.hom ▷ X'.obj ≫ 𝟙 _ = 𝟙 _ ≫ f.hom ▷ X'.obj
        simp
      μIso_hom_natural_right := fun {X Y} X' f => by
        change X'.obj ◁ f.hom ≫ 𝟙 _ = 𝟙 _ ≫ X'.obj ◁ f.hom
        simp
      associativity := fun X Y Z => by
        change 𝟙 (X.obj ⊗ Y.obj) ▷ Z.obj ≫ 𝟙 _ ≫ (α_ X.obj Y.obj Z.obj).hom =
          (α_ X.obj Y.obj Z.obj).hom ≫ X.obj ◁ 𝟙 (Y.obj ⊗ Z.obj) ≫ 𝟙 _
        simp
      left_unitality := fun X => by
        change (λ_ X.obj).hom =
          𝟙 (𝟙_ C) ▷ X.obj ≫ 𝟙 _ ≫ (Retract.refl (𝟙_ C)).i ▷ X.obj ≫ (λ_ X.obj).hom
        simp [Retract.refl]
      right_unitality := fun X => by
        change (ρ_ X.obj).hom =
          X.obj ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ X.obj ◁ (Retract.refl (𝟙_ C)).i ≫ (ρ_ X.obj).hom
        simp [Retract.refl] },
    refl_ι_isEquivalence C⟩

end Identity

section SourceForm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {U : C} (R : Retract U (𝟙_ C))

/-- The objects of the component are, up to isomorphism, those of the source's
`𝟙ᵢ ⊗ C ⊗ 𝟙ᵢ`: an object `Z` of `C` is isomorphic to an object of the component exactly when
it is isomorphic to `(E ⊗ Y) ⊗ E` for some object `Y` of `C`, where `E` is the unit object
of the component. -/
theorem exists_iso_obj_iff (Z : C) :
    (∃ X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory,
        Nonempty (X.obj ≅ Z)) ↔
      ∃ Y : C, Nonempty (Z ≅
        ((𝟙_ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory).obj ⊗ Y) ⊗
          (𝟙_ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory).obj) := by
  constructor
  · rintro ⟨X, ⟨e⟩⟩
    obtain ⟨Y, ⟨e'⟩⟩ := (ComponentSanity.mem_iff_exists_iso R R X.obj).1 X.property
    exact ⟨Y, ⟨e.symm ≪≫ e'⟩⟩
  · rintro ⟨Y, ⟨e⟩⟩
    exact ⟨⟨Z, (ComponentSanity.mem_iff_exists_iso R R Z).2 ⟨Y, ⟨e⟩⟩⟩, ⟨Iso.refl _⟩⟩

/-- The component consists of the objects of `C` on which its unit object `E` acts as a unit
from both sides: `X` lies in the component exactly when `E ⊗ X ≅ X` and `X ⊗ E ≅ X`. -/
theorem mem_iff_tensorUnit_iso (X : C) :
    componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) X ↔
      Nonempty
          ((𝟙_ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory).obj ⊗ X ≅ X) ∧
        Nonempty
          (X ⊗ (𝟙_ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory).obj ≅ X) := by
  constructor
  · intro h
    let X' : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory := ⟨X, h⟩
    exact ⟨⟨(ObjectProperty.ι _).mapIso (λ_ X')⟩, ⟨(ObjectProperty.ι _).mapIso (ρ_ X')⟩⟩
  · rintro ⟨⟨e₁⟩, ⟨e₂⟩⟩
    have hU : componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) U := componentSubcategory_retract R
    have h₁ := ComponentSanity.mem_of_iso e₁
      (ComponentSanity.tensor_mem hU (ComponentSanity.mem_id_id X))
    have h₂ := ComponentSanity.mem_of_iso e₂
      (ComponentSanity.tensor_mem (ComponentSanity.mem_id_id X) hU)
    exact ⟨h₁.1, h₂.2⟩

/-- The canonical isomorphism `E ⊗ E ≅ E` of the unit object `E = U` of the component
(Exercise 4.3.3) is induced by the inclusion of either factor into the unit object of `C`. -/
theorem leftUnitor_tensorUnit_hom_hom :
    (λ_ (𝟙_ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)).hom.hom =
      U ◁ R.i ≫ (ρ_ U).hom :=
  congrArg InducedCategory.Hom.hom
    (unitors_equal (C := (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory))

/-- The inclusion of the component into `C` is a monoidal functor only when the idempotent of
`U` is the identity, that is, only when the component is all of `C`: otherwise it does not
preserve the unit object. -/
theorem nonempty_ι_monoidal_iff :
    Nonempty (ObjectProperty.ι (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i))).Monoidal ↔
      R.r ≫ R.i = 𝟙 (𝟙_ C) := by
  constructor
  · rintro ⟨_⟩
    exact (tensorUnit_obj_iso_iff R).1
      ⟨(Functor.Monoidal.εIso (ObjectProperty.ι
        (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)))).symm⟩
  · intro h
    exact ⟨Functor.CoreMonoidal.toMonoidal
      { εIso := ⟨R.r, R.i, h, R.retract⟩
        μIso := fun X Y => Iso.refl _
        μIso_hom_natural_left := fun {X Y} f X' => by
          change f.hom ▷ X'.obj ≫ 𝟙 _ = 𝟙 _ ≫ f.hom ▷ X'.obj
          simp
        μIso_hom_natural_right := fun {X Y} X' f => by
          change X'.obj ◁ f.hom ≫ 𝟙 _ = 𝟙 _ ≫ X'.obj ◁ f.hom
          simp
        associativity := fun X Y Z => by
          change 𝟙 (X.obj ⊗ Y.obj) ▷ Z.obj ≫ 𝟙 _ ≫ (α_ X.obj Y.obj Z.obj).hom =
            (α_ X.obj Y.obj Z.obj).hom ≫ X.obj ◁ 𝟙 (Y.obj ⊗ Z.obj) ≫ 𝟙 _
          simp
        left_unitality := fun X => by
          change (λ_ X.obj).hom = R.r ▷ X.obj ≫ 𝟙 _ ≫ R.i ▷ X.obj ≫ (λ_ X.obj).hom
          rw [Category.id_comp, ← comp_whiskerRight_assoc, X.property.1, Category.id_comp]
        right_unitality := fun X => by
          change (ρ_ X.obj).hom = X.obj ◁ R.r ≫ 𝟙 _ ≫ X.obj ◁ R.i ≫ (ρ_ X.obj).hom
          rw [Category.id_comp, ← MonoidalCategory.whiskerLeft_comp_assoc, X.property.2,
            Category.id_comp] }⟩

end SourceForm

section Orthogonal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] {U V : C}

/-- Remark 4.3.4 (2) and Exercise 4.3.3: for two direct summands of the unit object with
orthogonal idempotents, the tensor product in `C` of an object of the component of the first
and an object of the component of the second is zero. -/
theorem tensor_obj_isZero_of_orthogonal (R : Retract U (𝟙_ C)) (S : Retract V (𝟙_ C))
    (h : (R.r ≫ R.i) ≫ (S.r ≫ S.i) = 0)
    (X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)
    (Y : (componentSubcategory (S.r ≫ S.i) (S.r ≫ S.i)).FullSubcategory) :
    IsZero (X.obj ⊗ Y.obj) :=
  ComponentSanity.tensor_isZero X.property Y.property h

/-- Exercise 4.3.3: for two direct summands of the unit object with orthogonal idempotents, the
tensor product in `C` of the unit objects of the two components is zero. -/
theorem tensorUnit_tensor_isZero_of_orthogonal (R : Retract U (𝟙_ C)) (S : Retract V (𝟙_ C))
    (h : (R.r ≫ R.i) ≫ (S.r ≫ S.i) = 0) :
    IsZero ((𝟙_ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory).obj ⊗
      (𝟙_ (componentSubcategory (S.r ≫ S.i) (S.r ≫ S.i)).FullSubcategory).obj) :=
  ComponentSanity.retract_tensor_isZero R S h

/-- Exercise 4.3.11 (1): when the summand `U` of the unit object is simple, the tensor
product of two non-zero objects of its component that have left duals in `C` is not zero. -/
theorem tensor_obj_not_isZero [HasKernels C] (R : Retract U (𝟙_ C)) [Simple U]
    (X Y : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)
    [HasLeftDual X.obj] [HasLeftDual Y.obj] (hX : ¬ IsZero X.obj) (hY : ¬ IsZero Y.obj) :
    ¬ IsZero (X ⊗ Y).obj :=
  componentSubcategory_tensor_not_isZero R X.property Y.property hX hY

end Orthogonal

section Independence

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {U U' : C}

/-- The monoidal category of a component depends on the retract only through its idempotent:
for two summands `U`, `U'` of the unit object with the same idempotent, the identity on
objects and morphisms is a monoidal equivalence between the two components, whose unit
constraint is the isomorphism `U' ⟶ 𝟙_ C ⟶ U`. -/
theorem exists_monoidal_isEquivalence_of_idem_eq (R : Retract U (𝟙_ C)) (R' : Retract U' (𝟙_ C))
    (h : R.r ≫ R.i = R'.r ≫ R'.i) :
    ∃ (F : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory ⥤
        (componentSubcategory (R'.r ≫ R'.i) (R'.r ≫ R'.i)).FullSubcategory) (_ : F.Monoidal),
      F.IsEquivalence ∧ F ⋙ ObjectProperty.ι _ = ObjectProperty.ι _ := by
  have hle : componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) ≤
      componentSubcategory (R'.r ≫ R'.i) (R'.r ≫ R'.i) := by rw [h]
  have hge : componentSubcategory (R'.r ≫ R'.i) (R'.r ≫ R'.i) ≤
      componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) := by rw [h]
  have h₁ : (R'.i ≫ R.r) ≫ R.i ≫ R'.r = 𝟙 U' := by
    rw [Category.assoc, reassoc_of% h, R'.retract, Category.comp_id, R'.retract]
  have h₂ : (R.i ≫ R'.r) ≫ R'.i ≫ R.r = 𝟙 U := by
    rw [Category.assoc, ← reassoc_of% h, R.retract, Category.comp_id, R.retract]
  refine ⟨ObjectProperty.ιOfLE hle, Functor.CoreMonoidal.toMonoidal
    { εIso := ObjectProperty.isoMk _ ⟨R'.i ≫ R.r, R.i ≫ R'.r, h₁, h₂⟩
      μIso := fun X Y => Iso.refl _
      μIso_hom_natural_left := fun {X Y} f X' => ObjectProperty.hom_ext _ (by
        change f.hom ▷ X'.obj ≫ 𝟙 _ = 𝟙 _ ≫ f.hom ▷ X'.obj
        simp)
      μIso_hom_natural_right := fun {X Y} X' f => ObjectProperty.hom_ext _ (by
        change X'.obj ◁ f.hom ≫ 𝟙 _ = 𝟙 _ ≫ X'.obj ◁ f.hom
        simp)
      associativity := fun X Y Z => ObjectProperty.hom_ext _ (by
        change 𝟙 (X.obj ⊗ Y.obj) ▷ Z.obj ≫ 𝟙 _ ≫ (α_ X.obj Y.obj Z.obj).hom =
          (α_ X.obj Y.obj Z.obj).hom ≫ X.obj ◁ 𝟙 (Y.obj ⊗ Z.obj) ≫ 𝟙 _
        simp)
      left_unitality := fun X => ObjectProperty.hom_ext _ (by
        change R'.i ▷ X.obj ≫ (λ_ X.obj).hom =
          (R'.i ≫ R.r) ▷ X.obj ≫ 𝟙 _ ≫ R.i ▷ X.obj ≫ (λ_ X.obj).hom
        have := X.property.1
        rw [comp_whiskerRight] at this
        rw [comp_whiskerRight, Category.id_comp, Category.assoc, reassoc_of% this])
      right_unitality := fun X => ObjectProperty.hom_ext _ (by
        change X.obj ◁ R'.i ≫ (ρ_ X.obj).hom =
          X.obj ◁ (R'.i ≫ R.r) ≫ 𝟙 _ ≫ X.obj ◁ R.i ≫ (ρ_ X.obj).hom
        have := X.property.2
        rw [MonoidalCategory.whiskerLeft_comp] at this
        rw [MonoidalCategory.whiskerLeft_comp, Category.id_comp, Category.assoc,
          reassoc_of% this]) }, ?_, rfl⟩
  exact { essSurj := ⟨fun X => ⟨⟨X.obj, hge _ X.property⟩, ⟨Iso.refl _⟩⟩⟩ }

end Independence

section Product

variable (C₁ : Type u) [Category.{v} C₁] [MonoidalCategory C₁]
variable (C₂ : Type u) [Category.{v} C₂] [MonoidalCategory C₂] [Preadditive C₂]
  [HasZeroObject C₂]

open ZeroObject

/-- The summand `(𝟙_ C₁, 0)` of the unit object `(𝟙_ C₁, 𝟙_ C₂)` of the direct sum `C₁ × C₂` of
two monoidal categories, with inclusion and retraction `(𝟙, 0)`. -/
noncomputable def fstRetract : Retract ((𝟙_ C₁, (0 : C₂)) : C₁ × C₂) (𝟙_ (C₁ × C₂)) where
  i := Prod.mkHom (𝟙 (𝟙_ C₁)) (0 : (0 : C₂) ⟶ 𝟙_ C₂)
  r := Prod.mkHom (𝟙 (𝟙_ C₁)) (0 : 𝟙_ C₂ ⟶ (0 : C₂))
  retract := by
    apply Prod.ext
    · simp
    · exact (isZero_zero C₂).eq_of_src _ _

/-- The idempotent of the summand `(𝟙_ C₁, 0)` is `(𝟙, 0)`. -/
theorem fstRetract_idem :
    (fstRetract C₁ C₂).r ≫ (fstRetract C₁ C₂).i = ComponentSanity.fstIdem C₁ C₂ := by
  apply Prod.ext
  · simp [fstRetract, ComponentSanity.fstIdem]
  · simp [fstRetract, ComponentSanity.fstIdem]

/-- The first projection from the component of the summand `(𝟙_ C₁, 0)` of `C₁ × C₂` to
`C₁`. -/
noncomputable def fstComponent :
    (componentSubcategory ((fstRetract C₁ C₂).r ≫ (fstRetract C₁ C₂).i)
      ((fstRetract C₁ C₂).r ≫ (fstRetract C₁ C₂).i)).FullSubcategory ⥤ C₁ :=
  ObjectProperty.ι _ ⋙ CategoryTheory.Prod.fst C₁ C₂

/-- The first projection carries the unit object of the component to the unit object of
`C₁`. -/
theorem fstComponent_unit : (fstComponent C₁ C₂).obj (𝟙_ _) = 𝟙_ C₁ := rfl

/-- The first projection carries the tensor product of the component to that of `C₁`. -/
theorem fstComponent_tensor (X Y) :
    (fstComponent C₁ C₂).obj (X ⊗ Y) = (fstComponent C₁ C₂).obj X ⊗ (fstComponent C₁ C₂).obj Y :=
  rfl

/-- The first projection is a strict monoidal functor from the component to `C₁`: it carries
the unit constraints of the component, built from those of `C₁ × C₂` and the inclusion
`(𝟙, 0)`, to the unit constraints of `C₁`. -/
theorem nonempty_fstComponent_monoidal : Nonempty (fstComponent C₁ C₂).Monoidal :=
  ⟨Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun X Y => Iso.refl _
      μIso_hom_natural_left := fun {X Y} f X' => by
        change f.hom.1 ▷ X'.obj.1 ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.1 ▷ X'.obj.1
        simp
      μIso_hom_natural_right := fun {X Y} X' f => by
        change X'.obj.1 ◁ f.hom.1 ≫ 𝟙 _ = 𝟙 _ ≫ X'.obj.1 ◁ f.hom.1
        simp
      associativity := fun X Y Z => by
        change 𝟙 (X.obj.1 ⊗ Y.obj.1) ▷ Z.obj.1 ≫ 𝟙 _ ≫ (α_ X.obj.1 Y.obj.1 Z.obj.1).hom =
          (α_ X.obj.1 Y.obj.1 Z.obj.1).hom ≫ X.obj.1 ◁ 𝟙 (Y.obj.1 ⊗ Z.obj.1) ≫ 𝟙 _
        simp
      left_unitality := fun X => by
        change (λ_ X.obj.1).hom =
          𝟙 (𝟙_ C₁) ▷ X.obj.1 ≫ 𝟙 _ ≫ (𝟙 (𝟙_ C₁)) ▷ X.obj.1 ≫ (λ_ X.obj.1).hom
        simp
      right_unitality := fun X => by
        change (ρ_ X.obj.1).hom =
          X.obj.1 ◁ 𝟙 (𝟙_ C₁) ≫ 𝟙 _ ≫ X.obj.1 ◁ (𝟙 (𝟙_ C₁)) ≫ (ρ_ X.obj.1).hom
        simp }⟩

/-- In the direct sum `C₁ × C₂` with `𝟙_ C₂` non-zero, the unit object of the component of
the summand `(𝟙_ C₁, 0)` is not the unit object of `C₁ × C₂`, and the inclusion of the
component is not a monoidal functor. -/
theorem fstComponent_tensorUnit_not_iso (h : ¬ IsZero (𝟙_ C₂)) :
    IsEmpty ((𝟙_ (componentSubcategory ((fstRetract C₁ C₂).r ≫ (fstRetract C₁ C₂).i)
      ((fstRetract C₁ C₂).r ≫ (fstRetract C₁ C₂).i)).FullSubcategory).obj ≅ 𝟙_ (C₁ × C₂)) ∧
      IsEmpty (ObjectProperty.ι (componentSubcategory
        ((fstRetract C₁ C₂).r ≫ (fstRetract C₁ C₂).i)
        ((fstRetract C₁ C₂).r ≫ (fstRetract C₁ C₂).i))).Monoidal := by
  have key : IsEmpty ((𝟙_ (componentSubcategory ((fstRetract C₁ C₂).r ≫ (fstRetract C₁ C₂).i)
      ((fstRetract C₁ C₂).r ≫ (fstRetract C₁ C₂).i)).FullSubcategory).obj ≅ 𝟙_ (C₁ × C₂)) :=
    ⟨fun e => h (IsZero.of_iso (isZero_zero C₂) ((CategoryTheory.Prod.snd C₁ C₂).mapIso e).symm)⟩
  refine ⟨key, ⟨fun _ => key.false ?_⟩⟩
  exact (Functor.Monoidal.εIso (ObjectProperty.ι (componentSubcategory
    ((fstRetract C₁ C₂).r ≫ (fstRetract C₁ C₂).i)
    ((fstRetract C₁ C₂).r ≫ (fstRetract C₁ C₂).i)))).symm

variable [MonoidalPreadditive C₂]

/-- An object `(X, Y)` of `C₁ × C₂` lies in the component of the summand `(𝟙_ C₁, 0)` exactly
when `Y` is a zero object. -/
theorem fstRetract_mem_iff (X : C₁) (Y : C₂) :
    componentSubcategory ((fstRetract C₁ C₂).r ≫ (fstRetract C₁ C₂).i)
      ((fstRetract C₁ C₂).r ≫ (fstRetract C₁ C₂).i) (X, Y) ↔ IsZero Y := by
  rw [fstRetract_idem]
  exact ComponentSanity.prod_mem_fst_fst_iff X Y

/-- The first projection is an equivalence from the component of the summand `(𝟙_ C₁, 0)` of
`C₁ × C₂` to `C₁`: the component category of the first summand of a direct sum is the first
summand. -/
theorem fstComponent_isEquivalence : (fstComponent C₁ C₂).IsEquivalence where
  faithful := ⟨fun {X Y} f g h => by
    apply ObjectProperty.hom_ext
    apply Prod.ext
    · exact h
    · exact ((fstRetract_mem_iff C₁ C₂ X.obj.1 X.obj.2).1 X.property).eq_of_src _ _⟩
  full := ⟨fun {X Y} h => ⟨ObjectProperty.homMk (Prod.mkHom h 0), rfl⟩⟩
  essSurj := ⟨fun X =>
    ⟨⟨(X, 0), (fstRetract_mem_iff C₁ C₂ X 0).2 (isZero_zero C₂)⟩, ⟨Iso.refl _⟩⟩⟩

/-- The component category of the first summand of a direct sum `C₁ × C₂` is `C₁` as a
monoidal category: the first projection is a monoidal functor and an equivalence. -/
theorem exists_fstComponent_monoidal_isEquivalence :
    ∃ _ : (fstComponent C₁ C₂).Monoidal, (fstComponent C₁ C₂).IsEquivalence :=
  ⟨(nonempty_fstComponent_monoidal C₁ C₂).some, fstComponent_isEquivalence C₁ C₂⟩

/-- In the direct sum `C₁ × C₂`, an object `(X, Y)` with `Y` non-zero does not belong to the
component of the summand `(𝟙_ C₁, 0)` of the unit object: the unit object of the component
does not act on it as a unit. -/
theorem fstComponent_tensorUnit_tensor_not_iso (X : C₁) (Y : C₂) (hY : ¬ IsZero Y) :
    IsEmpty ((𝟙_ (componentSubcategory ((fstRetract C₁ C₂).r ≫ (fstRetract C₁ C₂).i)
      ((fstRetract C₁ C₂).r ≫ (fstRetract C₁ C₂).i)).FullSubcategory).obj ⊗
        ((X, Y) : C₁ × C₂) ≅ (X, Y)) := by
  refine ⟨fun e => hY ?_⟩
  have hz : IsZero ((0 : C₂) ⊗ Y) := by
    rw [IsZero.iff_id_eq_zero, ← id_whiskerRight, (isZero_zero C₂).eq_of_src (𝟙 0) 0,
      MonoidalPreadditive.zero_whiskerRight]
  exact IsZero.of_iso hz ((CategoryTheory.Prod.snd C₁ C₂).mapIso e).symm

end Product

section Decomposition

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]

/-- Decomposition (4.1): for summands `U i` of the unit object whose idempotents are orthogonal
and of sum the identity, every object is the direct sum of objects of the components `C_ij`,
and the `(i, i)` summand is an object of the component category of `U i`, on which the unit
object of that category acts as a unit. -/
theorem exists_decomposition [IsIdempotentComplete C] {ι : Type*} [Fintype ι] (U : ι → C)
    (R : ∀ i, Retract (U i) (𝟙_ C))
    (hR : CompleteOrthogonalIdempotents fun i => End.of ((R i).r ≫ (R i).i)) (X : C) :
    ∃ (Z : ι × ι → C) (b : Bicone Z), Nonempty (b.pt ≅ X) ∧ Nonempty b.IsBilimit ∧
      (∀ ij, componentSubcategory ((R ij.1).r ≫ (R ij.1).i) ((R ij.2).r ≫ (R ij.2).i) (Z ij)) ∧
      ∀ i, ∃ W : (componentSubcategory ((R i).r ≫ (R i).i) ((R i).r ≫ (R i).i)).FullSubcategory,
        Nonempty (W.obj ≅ Z (i, i)) ∧
          Nonempty ((𝟙_ (componentSubcategory ((R i).r ≫ (R i).i)
            ((R i).r ≫ (R i).i)).FullSubcategory).obj ⊗ Z (i, i) ≅ Z (i, i)) := by
  obtain ⟨Z, b, e, hb, hZ⟩ := ComponentSanity.exists_biproduct_decomposition
    (fun i => End.of ((R i).r ≫ (R i).i)) hR X
  exact ⟨Z, b, e, hb, hZ, fun i =>
    ⟨⟨Z (i, i), hZ (i, i)⟩, ⟨Iso.refl _⟩, ((mem_iff_tensorUnit_iso (R i) _).1 (hZ (i, i))).1⟩⟩

/-- The sum (4.1) is direct on morphisms: a morphism between objects of two components vanishes
when the left idempotents or the right idempotents are orthogonal. -/
theorem hom_eq_zero_of_orthogonal {p q p' q' : 𝟙_ C ⟶ 𝟙_ C} {X Y : C}
    (hX : componentSubcategory p q X) (hY : componentSubcategory p' q' Y)
    (h : p ≫ p' = 0 ∨ q ≫ q' = 0) (f : X ⟶ Y) : f = 0 := by
  rw [ComponentSanity.mem_iff_act] at hX hY
  rcases h with h | h
  · calc f = (ComponentSanity.lact p X ≫ f) ≫ ComponentSanity.lact p' Y := by
          rw [hX.1, hY.1, Category.id_comp, Category.comp_id]
      _ = f ≫ ComponentSanity.lact (p ≫ p') Y := by
          rw [ComponentSanity.lact_naturality, Category.assoc, ComponentSanity.lact_comp]
      _ = 0 := by rw [h, ComponentSanity.lact_zero, comp_zero]
  · calc f = (ComponentSanity.ract q X ≫ f) ≫ ComponentSanity.ract q' Y := by
          rw [hX.2, hY.2, Category.id_comp, Category.comp_id]
      _ = f ≫ ComponentSanity.ract (q ≫ q') Y := by
          rw [ComponentSanity.ract_naturality, Category.assoc, ComponentSanity.ract_comp]
      _ = 0 := by rw [h, ComponentSanity.ract_zero, comp_zero]

/-- The sum (4.1) is direct: between objects of the component categories of two orthogonal
summands there are only zero morphisms of `C`, so the two unit objects are not isomorphic
unless they are zero. -/
theorem hom_component_eq_zero {U V : C} (R : Retract U (𝟙_ C)) (S : Retract V (𝟙_ C))
    (h : (R.r ≫ R.i) ≫ (S.r ≫ S.i) = 0) :
    (∀ (X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)
      (Y : (componentSubcategory (S.r ≫ S.i) (S.r ≫ S.i)).FullSubcategory)
      (f : X.obj ⟶ Y.obj), f = 0) ∧
    (Nonempty ((𝟙_ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory).obj ≅
      (𝟙_ (componentSubcategory (S.r ≫ S.i) (S.r ≫ S.i)).FullSubcategory).obj) → IsZero U) :=
  ⟨fun X Y f => hom_eq_zero_of_orthogonal X.property Y.property (Or.inl h) f,
    fun ⟨e⟩ => (IsZero.iff_id_eq_zero U).2 (e.hom_inv_id.symm.trans (by
      rw [hom_eq_zero_of_orthogonal (componentSubcategory_retract R)
        (componentSubcategory_retract S) (Or.inl h) e.hom, zero_comp]))⟩

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Remark 4.3.4 (4): if `X` lies in `C_ij` and `(X, Y)` is an exact pairing, then `Y` lies in
`C_ji`; both products are objects of diagonal components, the coevaluation factors through the
unit object of the component containing `X ⊗ Y`, and the evaluation through the unit object of
the one containing `Y ⊗ X`. -/
theorem dual_mem_component {U V : C} (R : Retract U (𝟙_ C)) (S : Retract V (𝟙_ C)) {X Y : C}
    [ExactPairing X Y] (h : componentSubcategory (R.r ≫ R.i) (S.r ≫ S.i) X) :
    componentSubcategory (S.r ≫ S.i) (R.r ≫ R.i) Y ∧
      componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) (X ⊗ Y) ∧
      componentSubcategory (S.r ≫ S.i) (S.r ≫ S.i) (Y ⊗ X) ∧
      (∃ c : (𝟙_ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory).obj ⟶ X ⊗ Y,
        η_ X Y = R.r ≫ c) ∧
      ∃ e : Y ⊗ X ⟶ (𝟙_ (componentSubcategory (S.r ≫ S.i) (S.r ≫ S.i)).FullSubcategory).obj,
        ε_ X Y = e ≫ S.i := by
  have hY := componentSubcategory_of_exactPairing_left X Y h
  have hXY := componentSubcategory_tensor h hY
  have hYX := componentSubcategory_tensor hY h
  refine ⟨hY, hXY, hYX, ⟨R.i ≫ η_ X Y, ?_⟩, ⟨ε_ X Y ≫ S.r, ?_⟩⟩
  · have h1 := ComponentSanity.lact_naturality (R.r ≫ R.i) (η_ X Y)
    rw [((ComponentSanity.mem_iff_act _ _ _).1 hXY).1, ComponentSanity.lact_unit,
      Category.comp_id, Category.assoc] at h1
    exact h1.symm
  · have h1 := ComponentSanity.lact_naturality (S.r ≫ S.i) (ε_ X Y)
    rw [((ComponentSanity.mem_iff_act _ _ _).1 hYX).1, ComponentSanity.lact_unit,
      Category.id_comp] at h1
    rw [Category.assoc]
    exact h1

end Decomposition

section Multiring

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [IsLocallyFinite k C]
  [∀ X : C, PreservesFiniteLimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteLimits (tensorRight X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]

include k in
/-- Theorem 4.3.1: in a multiring category the endomorphisms of the unit object of every
diagonal component form a semisimple algebra; for the identity retract this is the algebra
`End (𝟙_ C)`. -/
theorem isSemisimpleRing_end_componentUnit {U : C} (R : Retract U (𝟙_ C)) :
    IsSemisimpleRing
      (End (𝟙_ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)) := by
  have := isLocallyFinite_component k (R.r ≫ R.i) (R.r ≫ R.i)
  have := component_tensorLeft_preservesFiniteLimits R
  have := component_tensorLeft_preservesFiniteColimits R
  have := component_tensorRight_preservesFiniteLimits R
  have := component_tensorRight_preservesFiniteColimits R
  exact isSemisimpleRing_unitEnd k _

/-- Remark 4.3.4 (3): over an algebraically closed field the diagonal component of an
indecomposable summand of the unit object of a multiring category is a ring category. It is
locally finite, its tensor product is bilinear and exact in each variable, and the
endomorphisms of its unit object are the scalars. -/
theorem component_isRingCategory [MonoidalLinear k C] [IsAlgClosed k] {U : C}
    (R : Retract U (𝟙_ C)) (hU : ¬ IsZero U)
    (he : ∀ e : U ⟶ U, e ≫ e = e → e = 0 ∨ e = 𝟙 U) :
    IsLocallyFinite k (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory ∧
      MonoidalPreadditive (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory ∧
      MonoidalLinear k (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory ∧
      (∀ X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory,
        PreservesFiniteLimits (tensorLeft X) ∧ PreservesFiniteColimits (tensorLeft X) ∧
          PreservesFiniteLimits (tensorRight X) ∧ PreservesFiniteColimits (tensorRight X)) ∧
      Function.Bijective (algebraMap k
        (End (𝟙_ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory))) :=
  ⟨isLocallyFinite_component k _ _, inferInstance, inferInstance,
    fun X => ⟨component_tensorLeft_preservesFiniteLimits R X,
      component_tensorLeft_preservesFiniteColimits R X,
      component_tensorRight_preservesFiniteLimits R X,
      component_tensorRight_preservesFiniteColimits R X⟩,
    bijective_algebraMap_component_unitEnd R k hU he⟩

/-- The source's setting: for a primitive idempotent `p_i` with image `𝟙_i` the component
category `C_ii` is a ring category, its unit object is `𝟙_i`, and its objects are, up to
isomorphism, the objects `𝟙_i ⊗ X ⊗ 𝟙_i`. -/
theorem component_isRingCategory_of_unitComponent [MonoidalLinear k C] [IsAlgClosed k]
    (c : UnitComponent C) :
    IsLocallyFinite k (componentSubcategory (c.retract.r ≫ c.retract.i)
        (c.retract.r ≫ c.retract.i)).FullSubcategory ∧
      Function.Bijective (algebraMap k (End (𝟙_ (componentSubcategory
        (c.retract.r ≫ c.retract.i) (c.retract.r ≫ c.retract.i)).FullSubcategory))) ∧
      (𝟙_ (componentSubcategory (c.retract.r ≫ c.retract.i)
        (c.retract.r ≫ c.retract.i)).FullSubcategory).obj = c.obj ∧
      ∀ Z : C, (∃ X : (componentSubcategory (c.retract.r ≫ c.retract.i)
          (c.retract.r ≫ c.retract.i)).FullSubcategory, Nonempty (X.obj ≅ Z)) ↔
        ∃ Y : C, Nonempty (Z ≅ (c.obj ⊗ Y) ⊗ c.obj) := by
  have he : ∀ e : c.obj ⟶ c.obj, e ≫ e = e → e = 0 ∨ e = 𝟙 c.obj := fun e hee => by
    have hg : (c.π ≫ e ≫ c.ι) ≫ (c.π ≫ e ≫ c.ι) = c.π ≫ e ≫ c.ι := by
      simp only [Category.assoc]
      rw [reassoc_of% c.ι_comp_π, reassoc_of% hee]
    have hp : c.idem ≫ (c.π ≫ e ≫ c.ι) = c.π ≫ e ≫ c.ι := by
      rw [← c.π_comp_ι, Category.assoc, reassoc_of% c.ι_comp_π]
    have hback : e = c.ι ≫ (c.π ≫ e ≫ c.ι) ≫ c.π := by
      simp only [Category.assoc]
      rw [reassoc_of% c.ι_comp_π, c.ι_comp_π, Category.comp_id]
    rcases c.idem_comp_eq_zero_or_eq _ hg with h | h
    · left; rw [hback, ← hp, h, zero_comp, comp_zero]
    · right
      rw [hback, ← hp, h, ← c.π_comp_ι]
      simp only [Category.assoc]
      rw [reassoc_of% c.ι_comp_π, c.ι_comp_π]
  exact ⟨isLocallyFinite_component k _ _,
    bijective_algebraMap_component_unitEnd c.retract k c.not_isZero_obj he, rfl,
    fun Z => exists_iso_obj_iff c.retract Z⟩

variable [∀ X : C, HasRightDual X]

include k in
/-- Theorem 4.3.8 (i) for the component: when every object has a dual `X*` with evaluation
`X* ⊗ X ⟶ 𝟙`, the unit object of the component of an indecomposable summand `U` is simple,
already as an object of `C`. -/
theorem simple_componentUnit {U : C} (R : Retract U (𝟙_ C)) (hU : ¬ IsZero U)
    (he : ∀ e : U ⟶ U, e ≫ e = e → e = 0 ∨ e = 𝟙 U) :
    Simple (𝟙_ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory).obj :=
  simple_summand_of_rightDuals R k hU he

include k in
/-- Theorem 4.3.8 (ii): in a multiring category with these duals, a decomposition of the unit
object into indecomposable summands consists of pairwise non-isomorphic simple objects, and the
unit object is semisimple. -/
theorem unit_isSemisimpleObject {ι : Type v} [Fintype ι] (U : ι → C)
    (R : ∀ i, Retract (U i) (𝟙_ C))
    (hR : CompleteOrthogonalIdempotents fun i => End.of ((R i).r ≫ (R i).i))
    (hU : ∀ i, ¬ IsZero (U i))
    (he : ∀ i, ∀ e : U i ⟶ U i, e ≫ e = e → e = 0 ∨ e = 𝟙 (U i)) :
    (∀ i, Simple (𝟙_ (componentSubcategory ((R i).r ≫ (R i).i)
        ((R i).r ≫ (R i).i)).FullSubcategory).obj) ∧
      (∀ i j, Nonempty (U i ≅ U j) → i = j) ∧ IsSemisimpleObject (𝟙_ C) := by
  classical
  have hs := fun i => simple_summand_of_rightDuals (R i) k (hU i) (he i)
  refine ⟨hs, fun i j ⟨e⟩ => ?_, ?_⟩
  · by_contra hij
    refine hU i (((ComponentSanity.retract_tensor_isZero (R i) (R j)
      (hR.ortho (Ne.symm hij))).of_iso (whiskerLeftIso (U i) e)).of_iso ?_)
    exact ((ObjectProperty.ι _).mapIso (λ_ (𝟙_ (componentSubcategory ((R i).r ≫ (R i).i)
      ((R i).r ≫ (R i).i)).FullSubcategory))).symm
  · let b : Bicone U :=
      { pt := 𝟙_ C
        π := fun i => (R i).r
        ι := fun i => (R i).i
        ι_π := fun i j => by
          by_cases h : i = j
          · subst h; simp
          · rw [dif_neg h]
            have h1 : ((R i).r ≫ (R i).i) ≫ (R j).r ≫ (R j).i = 0 := hR.ortho (Ne.symm h)
            have h2 := congrArg (fun f => (R i).i ≫ f ≫ (R j).r) h1
            simpa [Category.assoc] using h2 }
    have hb : b.IsBilimit := isBilimitOfTotal b hR.complete
    let f : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    exact ⟨_, U ∘ f, b.whisker f, fun i => hs (f i), ⟨(b.whiskerIsBilimitIff f).symm hb⟩,
      ⟨Iso.refl _⟩⟩

end Multiring

section Fusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {U : C} (R : Retract U (𝟙_ C))

/-- A diagonal component of a multifusion category is a multifusion category
(Remark 4.3.4 (3)). -/
theorem isMultifusion [IsMultifusion k C] :
    IsMultifusion k (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory :=
  isMultifusion_component k R

/-- Over an algebraically closed field, a diagonal component of a multifusion category is a
fusion category exactly when the summand `U` of the unit object is simple (compare
Theorem 4.3.8: the unit objects `𝟙ᵢ` of the tensor categories `Cᵢᵢ` are simple). -/
theorem isFusion_iff_simple [IsAlgClosed k] [IsMultifusion k C] :
    IsFusion k (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory ↔ Simple U := by
  constructor
  · intro h
    refine simple_of_finrank_end_eq_one k U ?_
    have h1 := IsFusion.unit_end (k := k)
      (C := (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)
    have e1 := (LinearEquiv.ofBijective (Algebra.linearMap k
      (End (𝟙_ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory))) h1).finrank_eq
    have e2 : Module.finrank k
        (𝟙_ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory ⟶
          𝟙_ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) =
        Module.finrank k (U ⟶ U) :=
      (InducedCategory.homLinearEquiv (R := k)).finrank_eq
    rw [Module.finrank_self] at e1
    exact e2.symm.trans e1.symm
  · exact isFusion_component k R

/-- The component of an indecomposable summand of the unit object of a multifusion category
over an algebraically closed field is a fusion category: the summand is simple by
Theorem 4.3.8. -/
theorem isFusion_of_indecomposable [IsAlgClosed k] [h : IsMultifusion k C] (hU : ¬ IsZero U)
    (he : ∀ e : U ⟶ U, e ≫ e = e → e = 0 ∨ e = 𝟙 U) :
    IsFusion k (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory := by
  obtain ⟨a, rfl⟩ := h.abelian
  obtain ⟨_⟩ := h.rigid
  have : MonoidalPreadditive C := h.monoidalPreadditiveB
  have := fun X : C => tensorLeft_preservesFiniteLimits_of_rigid X
  have := fun X : C => tensorLeft_preservesFiniteColimits_of_rigid X
  have := fun X : C => tensorRight_preservesFiniteLimits_of_rigid X
  have := fun X : C => tensorRight_preservesFiniteColimits_of_rigid X
  exact isFusion_component k R (simple_summand_of_rightDuals R k hU he)

end Fusion

section Pairs

open ZeroObject

variable (k : Type) [Field k]

/-- An example of the source's kind: in the multifusion category `Vec ⊕ Vec` of pairs of finite
dimensional vector spaces the component of the summand `(k, 0)` or `(0, k)` of the unit pair
`(k, k)` is a multifusion category with that summand as unit object; its objects are the pairs
that are zero at the other index, so the unit pair is not one of them. -/
theorem pair_component (j : WalkingPair) :
    IsMultifusion k (componentSubcategory
        ((pairUnitComponent k j).retract.r ≫ (pairUnitComponent k j).retract.i)
        ((pairUnitComponent k j).retract.r ≫ (pairUnitComponent k j).retract.i)).FullSubcategory ∧
      (𝟙_ (componentSubcategory
        ((pairUnitComponent k j).retract.r ≫ (pairUnitComponent k j).retract.i)
        ((pairUnitComponent k j).retract.r ≫
          (pairUnitComponent k j).retract.i)).FullSubcategory).obj = pairUnitSummand k j ∧
      (∀ X : Discrete WalkingPair ⥤ FGModuleCat.{0} k,
        (∃ Y : (componentSubcategory
          ((pairUnitComponent k j).retract.r ≫ (pairUnitComponent k j).retract.i)
          ((pairUnitComponent k j).retract.r ≫
            (pairUnitComponent k j).retract.i)).FullSubcategory, Y.obj = X) ↔
        IsZero (X.obj ⟨WalkingPair.swap j⟩)) ∧
      ¬ ∃ Y : (componentSubcategory
          ((pairUnitComponent k j).retract.r ≫ (pairUnitComponent k j).retract.i)
          ((pairUnitComponent k j).retract.r ≫
            (pairUnitComponent k j).retract.i)).FullSubcategory,
        Y.obj = 𝟙_ (Discrete WalkingPair ⥤ FGModuleCat.{0} k) := by
  have := pairFGModuleCat_isMultifusion k
  have hidem : (pairUnitComponent k j).retract.r ≫ (pairUnitComponent k j).retract.i =
      pairUnitIdempotent j := (pairUnitComponent k j).π_comp_ι
  have hmem : ∀ X : Discrete WalkingPair ⥤ FGModuleCat.{0} k,
      componentSubcategory
        ((pairUnitComponent k j).retract.r ≫ (pairUnitComponent k j).retract.i)
        ((pairUnitComponent k j).retract.r ≫ (pairUnitComponent k j).retract.i) X ↔
      IsZero (X.obj ⟨WalkingPair.swap j⟩) := fun X => by
    rw [hidem]
    exact (componentSubcategory_pairUnitIdempotent_iff j j X).trans and_self_iff
  refine ⟨isMultifusion_component k _, rfl, fun X => ⟨?_, fun h => ⟨⟨X, (hmem X).2 h⟩, rfl⟩⟩, ?_⟩
  · rintro ⟨Y, rfl⟩
    exact (hmem _).1 Y.property
  · rintro ⟨Y, hY⟩
    have h := (hmem _).1 Y.property
    rw [hY] at h
    exact fgModuleCat_id_unit_ne_zero k ((IsZero.iff_id_eq_zero _).1 h)

/-- Over an algebraically closed field the two diagonal components of `Vec ⊕ Vec` are fusion
categories, whereas `Vec ⊕ Vec` is not one. -/
theorem pair_component_isFusion [IsAlgClosed k] (j : WalkingPair) :
    IsFusion k (componentSubcategory
        ((pairUnitComponent k j).retract.r ≫ (pairUnitComponent k j).retract.i)
        ((pairUnitComponent k j).retract.r ≫ (pairUnitComponent k j).retract.i)).FullSubcategory ∧
      ¬ IsFusion k (Discrete WalkingPair ⥤ FGModuleCat.{0} k) := by
  have := pairFGModuleCat_isMultifusion k
  exact ⟨isFusion_component k _ (UnitComponent.simple_obj k (pairUnitComponent k j)),
    pairFGModuleCat_not_isFusion k⟩

end Pairs

end ComponentCategorySanity

end TensorCat

/-
The double and quadruple duals of a rigid monoidal category and conjugation by an object, as
monoidal functors.
-/
import Canon.TensorCat.PivotalStructure
import Canon.Lemmas.TensorCat.DoubleDualUnit
import Canon.Lemmas.CategoryTheory.LeftDualMonoidal
import Canon.CategoryTheory.Monoidal.DavydovYetter
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Double duals, quadruple dual and conjugation as monoidal functors

In a monoidal category with duals the double dual functors are monoidal, through the comparisons
of the dual of a tensor product with the tensor product of the duals in the opposite order, and
so is the quadruple dual. Conjugation `X ↦ (D ⊗ X) ⊗ E` is lax monoidal for every exact pairing
of `D` with `E`, and monoidal when that pairing exhibits `D` as invertible. The functors are
bundled as `CategoryTheory.LaxMonoidalFunctor`, so that an isomorphism between two of them is a
monoidal natural isomorphism.

## Main definitions

* `TensorCat.doubleRightDual C`: `X ↦ Xᘁᘁ`, the source's `X**`.
* `TensorCat.doubleLeftDual C`: `X ↦ ᘁᘁX`, the source's `**X`.
* `TensorCat.quadrupleDual C`: `X ↦ Xᘁᘁᘁᘁ`.
* `TensorCat.conjugationFunctor D E`: `X ↦ (D ⊗ X) ⊗ E`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory ExactPairing

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

noncomputable section

section Right

variable [RightRigidCategory C]

attribute [local instance 2000] RightRigidCategory.rightDual

/-- The comparisons that make `X ↦ Xᘁᘁ` a monoidal functor. -/
def doubleRightDualCore : (doubleDualFunctor C).CoreMonoidal where
  εIso := (doubleDualUnitIso C).symm
  μIso X Y := (asIso (doubleDualTensorHom X Y)).symm
  μIso_hom_natural_left {X Y} f Z := by
    have h := doubleDualTensorHom_natural f (𝟙 Z)
    rw [tensorHom_id, doubleDual_id, tensorHom_id] at h
    simpa [doubleDualFunctor, IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq] using h.symm
  μIso_hom_natural_right {X Y} Z f := by
    have h := doubleDualTensorHom_natural (𝟙 Z) f
    rw [id_tensorHom, doubleDual_id, id_tensorHom] at h
    simpa [doubleDualFunctor, IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq] using h.symm
  associativity X Y Z := by
    have h := doubleDualTensorHom_associativity X Y Z
    dsimp [doubleDualFunctor]
    rw [← cancel_epi (doubleDualTensorHom (X ⊗ Y) Z ≫ doubleDualTensorHom X Y ▷ _)]
    simp [← reassoc_of% h]
  left_unitality X := by
    have h : ((λ_ X).homᘁ)ᘁ = doubleDualTensorHom (𝟙_ C) X ≫
        (doubleDualUnitIso C).hom ▷ ((Xᘁ : C)ᘁ : C) ≫ (λ_ ((Xᘁ : C)ᘁ : C)).hom :=
      doubleDualTensorHom_left_unitality rfl X
    dsimp [doubleDualFunctor]
    simp [h]
  right_unitality X := by
    have h : ((ρ_ X).homᘁ)ᘁ = doubleDualTensorHom X (𝟙_ C) ≫
        ((Xᘁ : C)ᘁ : C) ◁ (doubleDualUnitIso C).hom ≫ (ρ_ ((Xᘁ : C)ᘁ : C)).hom :=
      doubleDualTensorHom_right_unitality rfl X
    dsimp [doubleDualFunctor]
    simp [h]

variable {C} in
/-- The double dual `X ↦ Xᘁᘁ` is lax monoidal. -/
def doubleRightDualLaxMonoidal : (doubleDualFunctor C).LaxMonoidal :=
  (doubleRightDualCore C).toLaxMonoidal

/-- The *double dual* `X ↦ X**` of a right rigid monoidal category as a monoidal functor: on
morphisms the mate of the mate, with `X** ⊗ Y** ≅ (X ⊗ Y)**` and `𝟙 ≅ 𝟙**` the comparisons made
from `(X ⊗ Y)* ≅ Y* ⊗ X*` and `𝟙* ≅ 𝟙`.

See more: egno-tensor-categories p.91
Convention: `X*` has evaluation on `X* ⊗ X`; EGNO call it the left dual, DSPS and Mathlib the right dual `Xᘁ`. The functor is bundled with its lax structure, whose comparisons are isomorphisms. -/
def doubleRightDual : LaxMonoidalFunctor C C where
  toFunctor := doubleDualFunctor C
  laxMonoidal := doubleRightDualLaxMonoidal

/-- The *quadruple dual* `X ↦ X****` as a monoidal functor: the double dual composed with itself.

See more: dsps-dualizable-tensor-categories p.77
Convention: `X*` has evaluation on `X* ⊗ X`; EGNO call it the left dual, DSPS and Mathlib the right dual `Xᘁ`. -/
def quadrupleDual : LaxMonoidalFunctor C C :=
  .of ((doubleRightDual C).toFunctor ⋙ (doubleRightDual C).toFunctor)

end Right

section Left

variable [LeftRigidCategory C]

attribute [local instance 2000] LeftRigidCategory.leftDual

/-- The functor `X ↦ ᘁ(ᘁX)`, `f ↦ ᘁ(ᘁf)`. -/
def doubleLeftDualFunctor : C ⥤ C where
  obj X := (ᘁ(ᘁX : C) : C)
  map f := (ᘁ(ᘁf))
  map_id X := by rw [leftAdjointMate_id, leftAdjointMate_id]
  map_comp f g := by rw [comp_leftAdjointMate, comp_leftAdjointMate]

variable {C}

/-- The comparison `ᘁᘁX ⊗ ᘁᘁY ≅ ᘁᘁ(X ⊗ Y)`. -/
def doubleLeftDualTensorIso (X Y : C) :
    (ᘁ(ᘁX : C) : C) ⊗ (ᘁ(ᘁY : C) : C) ≅ (ᘁ(ᘁ(X ⊗ Y) : C) : C) :=
  (leftDualTensorIso (ᘁY : C) (ᘁX : C)).symm ≪≫
    { hom := ᘁ((leftDualTensorIso X Y).hom)
      inv := ᘁ((leftDualTensorIso X Y).inv)
      hom_inv_id := by rw [← comp_leftAdjointMate, Iso.inv_hom_id, leftAdjointMate_id]
      inv_hom_id := by rw [← comp_leftAdjointMate, Iso.hom_inv_id, leftAdjointMate_id] }

/-- The comparison `ᘁᘁX ⊗ ᘁᘁY ≅ ᘁᘁ(X ⊗ Y)` is the mate of `ᘁ(X ⊗ Y) ≅ ᘁY ⊗ ᘁX`. -/
theorem areMates_doubleLeftDualTensorIso_hom (X Y : C) :
    AreMates (doubleLeftDualTensorIso X Y).hom (leftDualTensorIso X Y).hom := by
  simpa [doubleLeftDualTensorIso] using
    (areMates_leftDualTensorIso_inv (ᘁY : C) (ᘁX : C)).comp
      (areMates_leftAdjointMate (leftDualTensorIso X Y).hom)

/-- The comparison `𝟙 ≅ ᘁᘁ𝟙`. -/
def doubleLeftDualUnitIso : 𝟙_ C ≅ (ᘁ(ᘁ(𝟙_ C) : C) : C) :=
  (leftDualUnitIso C).symm ≪≫
    { hom := ᘁ((leftDualUnitIso C).hom)
      inv := ᘁ((leftDualUnitIso C).inv)
      hom_inv_id := by rw [← comp_leftAdjointMate, Iso.inv_hom_id, leftAdjointMate_id]
      inv_hom_id := by rw [← comp_leftAdjointMate, Iso.hom_inv_id, leftAdjointMate_id] }

/-- The comparison `𝟙 ≅ ᘁᘁ𝟙` is the mate of `ᘁ𝟙 ≅ 𝟙`. -/
theorem areMates_doubleLeftDualUnitIso_hom :
    @AreMates C _ _ _ _ _ _ exactPairingUnit
      (@HasLeftDual.exact C _ _ (ᘁ(𝟙_ C) : C) (LeftRigidCategory.leftDual _))
      (doubleLeftDualUnitIso (C := C)).hom (leftDualUnitIso C).hom := by
  simpa [doubleLeftDualUnitIso] using
    areMates_leftDualUnitIso_inv.comp (areMates_leftAdjointMate (leftDualUnitIso C).hom)

variable (C)

/-- The comparisons that make `X ↦ ᘁᘁX` a monoidal functor. -/
def doubleLeftDualCore : (doubleLeftDualFunctor C).CoreMonoidal where
  εIso := doubleLeftDualUnitIso
  μIso := doubleLeftDualTensorIso
  μIso_hom_natural_left {X Y} f Z := by
    dsimp only [doubleLeftDualFunctor]
    exact
      ((areMates_leftAdjointMate (ᘁf)).whiskerRight.comp
      (areMates_doubleLeftDualTensorIso_hom Y Z)).ext
      ((areMates_doubleLeftDualTensorIso_hom X Z).comp
      (areMates_leftAdjointMate (ᘁ(f ▷ Z))))
      (leftDualTensorIso_hom_natural_left f Z)
  μIso_hom_natural_right {X Y} Z f := by
    dsimp only [doubleLeftDualFunctor]
    exact
      ((areMates_leftAdjointMate (ᘁf)).whiskerLeft.comp
      (areMates_doubleLeftDualTensorIso_hom Z Y)).ext
      ((areMates_doubleLeftDualTensorIso_hom Z X).comp
      (areMates_leftAdjointMate (ᘁ(Z ◁ f))))
      (leftDualTensorIso_hom_natural_right Z f)
  associativity X Y Z := by
    dsimp only [doubleLeftDualFunctor]
    exact
      ((areMates_doubleLeftDualTensorIso_hom X Y).whiskerRight.comp
      ((areMates_doubleLeftDualTensorIso_hom (X ⊗ Y) Z).comp
        (areMates_leftAdjointMate (ᘁ(α_ X Y Z).hom)))).ext
      (areMates_associator.comp ((areMates_doubleLeftDualTensorIso_hom Y Z).whiskerLeft.comp
      (areMates_doubleLeftDualTensorIso_hom X (Y ⊗ Z))))
      (by simp only [Category.assoc]; exact leftDualTensorIso_hom_associativity X Y Z)
  left_unitality X := by
    dsimp only [doubleLeftDualFunctor]
    exact
      ExactPairing.AreMates.ext areMates_leftUnitor
      (areMates_doubleLeftDualUnitIso_hom.whiskerRight.comp
      ((areMates_doubleLeftDualTensorIso_hom (𝟙_ C) X).comp
        (areMates_leftAdjointMate (ᘁ(λ_ X).hom))))
      (by simp only [Category.assoc]; exact leftDualTensorIso_hom_left_unitality X)
  right_unitality X := by
    dsimp only [doubleLeftDualFunctor]
    exact
      ExactPairing.AreMates.ext areMates_rightUnitor
      (areMates_doubleLeftDualUnitIso_hom.whiskerLeft.comp
      ((areMates_doubleLeftDualTensorIso_hom X (𝟙_ C)).comp
        (areMates_leftAdjointMate (ᘁ(ρ_ X).hom))))
      (by simp only [Category.assoc]; exact leftDualTensorIso_hom_right_unitality X)

/-- The *double left dual* `X ↦ **X` of a left rigid monoidal category as a monoidal functor:
on morphisms the mate of the mate, with the comparisons made from `*(X ⊗ Y) ≅ *Y ⊗ *X` and
`*𝟙 ≅ 𝟙`.

See more: dsps-dualizable-tensor-categories p.77
Convention: `*X` has evaluation on `X ⊗ *X`; EGNO call it the right dual, DSPS and Mathlib the left dual `ᘁX`. -/
def doubleLeftDual : LaxMonoidalFunctor C C where
  toFunctor := doubleLeftDualFunctor C
  laxMonoidal := (doubleLeftDualCore C).toLaxMonoidal

end Left

variable {C}

/-- *Conjugation* by an object `D` with a dual `E`: the functor `X ↦ (D ⊗ X) ⊗ E`, made lax
monoidal by the evaluation `E ⊗ D ⟶ 𝟙` in the middle and the coevaluation `𝟙 ⟶ D ⊗ E`. For an
invertible `D` with inverse `E` it is the monoidal functor `X ↦ D ⊗ X ⊗ D⁻¹`.

See more: dsps-dualizable-tensor-categories p.77
Convention: defined for every exact pairing of `D` with `E`, when it is in general only lax monoidal; the source's case is that of an invertible `D`, when the comparisons are isomorphisms. -/
def conjugationFunctor (D E : C) [ExactPairing D E] : LaxMonoidalFunctor C C :=
  .of (conjugation D E)

end

end TensorCat

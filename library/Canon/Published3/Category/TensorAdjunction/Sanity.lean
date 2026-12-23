/-
Tests for the tensor product of two adjunctions.
-/
import Canon.Lemmas.Bicategory.CatMonoidal
import Canon.Published3.Category.TensorAdjunction
import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat

/-!
# Tests for the tensor product of two adjunctions

* In the cartesian monoidal bicategory of categories it is the product of the two adjunctions of
  functors.
* The tensor product of two adjoint equivalences is an adjoint equivalence.
-/

namespace Published3.TensorAdjunctionSanity

open CategoryTheory Bicategory

universe w v u

section

variable {C C' D D' : Cat.{v, u}} {f : C ⟶ C'} {g : C' ⟶ C} {f' : D ⟶ D'} {g' : D' ⟶ D}

/-- Value. For functors, the unit is the pair of the two units. -/
theorem unit_app (h : f ⊣ g) (h' : f' ⊣ g') (x : C) (y : D) :
    (tensorAdjunction CatCartesian.monoidalBicategory h h').unit.toNatTrans.app (x, y) =
      (h.unit.toNatTrans.app x, h'.unit.toNatTrans.app y) :=
  (Category.id_comp _).trans (Category.comp_id _)

/-- Value. For functors, the counit is the pair of the two counits. -/
theorem counit_app (h : f ⊣ g) (h' : f' ⊣ g') (x : C') (y : D') :
    (tensorAdjunction CatCartesian.monoidalBicategory h h').counit.toNatTrans.app (x, y) =
      (h.counit.toNatTrans.app x, h'.counit.toNatTrans.app y) :=
  (Category.id_comp _).trans (Category.comp_id _)

end

/-- Value. The first adjunction acts on the first factor, also when both have the same functors. -/
theorem unit_app_of_same {C C' : Cat.{0, 0}} {f : C ⟶ C'} {g : C' ⟶ C} (h h' : f ⊣ g) (x y : C) :
    (tensorAdjunction CatCartesian.monoidalBicategory h h').unit.toNatTrans.app (x, y) =
      (h.unit.toNatTrans.app x, h'.unit.toNatTrans.app y) :=
  unit_app h h' x y

/-- Property. The tensor product of two adjoint equivalences is an adjoint equivalence. -/
theorem isIso_unit {B : Type u} [Bicategory.{w, v} B] (M : MonoidalBicategory B) {X X' Y Y' : B}
    {f : X ⟶ X'} {g : X' ⟶ X} {f' : Y ⟶ Y'} {g' : Y' ⟶ Y} (h : f ⊣ g) (h' : f' ⊣ g')
    [IsIso h.unit] [IsIso h'.unit] [IsIso h.counit] [IsIso h'.counit] :
    IsIso (tensorAdjunction M h h').unit ∧ IsIso (tensorAdjunction M h h').counit := by
  have h1 : IsIso (h.prod h').unit := (isIso_prod_iff _ _).2 ⟨‹_›, ‹_›⟩
  have h2 : IsIso (h.prod h').counit := (isIso_prod_iff _ _).2 ⟨‹_›, ‹_›⟩
  dsimp only [tensorAdjunction, TensorAssociator.tensorAdjunction, Pseudofunctor.mapAdjunction]
  exact ⟨inferInstance, inferInstance⟩

end Published3.TensorAdjunctionSanity

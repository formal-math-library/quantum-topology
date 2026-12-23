/-
Structures of a central functor on a monoidal functor.
-/
import Canon.CategoryTheory.Monoidal.CentralFunctor

/-!
# Central structures

A central functor from a braided category `B` to a monoidal category `C` has an underlying monoidal
functor from `B` to `C`. A central structure on a given monoidal functor `F` is a central functor
with underlying functor `F`. It gives isomorphisms `F X ⊗ Y ≅ Y ⊗ F X`.

## Main definitions

* `Published5.CentralStructure F`: the structures of a central functor on `F`.
* `Published5.CentralStructure.halfBraiding`: the isomorphisms `F X ⊗ Y ≅ Y ⊗ F X`.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory

universe v₁ v₂ u₁ u₂

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]

attribute [local instance] BraidedCategory.CentralFunctor.braided

/-- A structure of a central functor on a monoidal functor `F` from a braided category `B` to `C`: a
braided functor from `B` to the Drinfeld centre of `C`, with an isomorphism of monoidal functors
between `F` and its composition with the functor that forgets the half-braidings.

See more: egno-tensor-categories p.229 -/
structure CentralStructure (F : B ⥤ C) [F.Monoidal] where
  /-- The functor to the Drinfeld centre. -/
  centralFunctor : BraidedCategory.CentralFunctor B C
  /-- The isomorphism of its underlying functor with `F`. -/
  iso : centralFunctor.toCenter ⋙ Center.forget C ≅ F
  /-- It is an isomorphism of monoidal functors. -/
  isMonoidal_iso : NatTrans.IsMonoidal iso.hom

namespace CentralStructure

variable {F : B ⥤ C} [F.Monoidal] (s : CentralStructure F)

/-- The isomorphism of the object underlying a central object with the value of `F`. -/
def objIso (X : B) : (s.centralFunctor.toCenter.obj X).1 ≅ F.obj X :=
  s.iso.app X

/-- The half-braiding of a central structure. -/
def halfBraiding (X : B) (Y : C) : F.obj X ⊗ Y ≅ Y ⊗ F.obj X :=
  whiskerRightIso (s.objIso X).symm Y ≪≫ (s.centralFunctor.toCenter.obj X).2.β Y ≪≫
    whiskerLeftIso Y (s.objIso X)

end CentralStructure

end Published5

end

import Canon.TensorCat.Pivotal
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Pivotal functors

* `TensorCat.IsPivotalFunctor F`: the monoidal functor `F` between pivotal categories respects
  their pivotal structures.
-/

universe v₂ u₂ v u

namespace TensorCat

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal

/-- A monoidal functor `F` between pivotal categories is pivotal when for every object `X` some
`φ : F(Xᘁ) ⟶ (F X)ᘁ` carries both evaluations of the dual to those of `(F X)ᘁ`: the evaluation
`Xᘁ ⊗ X ⟶ 𝟙` and the one on the other side, `X ⊗ Xᘁ ⟶ 𝟙`, given by the pivotal isomorphism.

See more: turaev-virelizier-3-dimensional-homotopy p.5
See more: barenz-barrett-dichromatic-state-sum p.10
Convention: the isomorphisms `F(Xᘁ) ≅ (F X)ᘁ` that are part of a pivotal functor are not data: the first equation determines them and the second is the compatibility with the pivotal structures. -/
def IsPivotalFunctor {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    [PivotalCategoryB C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    [RightRigidCategory D] [PivotalCategoryB D] (F : C ⥤ D) [F.Monoidal] : Prop :=
  ∀ X : C, ∃ φ : F.obj (Xᘁ : C) ⟶ ((F.obj X)ᘁ : D),
    φ ▷ F.obj X ≫ ε_ (F.obj X) ((F.obj X)ᘁ : D) =
        μ F (Xᘁ : C) X ≫ F.map (ε_ X (Xᘁ : C)) ≫ Functor.OplaxMonoidal.η F ∧
      F.obj X ◁ φ ≫ (PivotalCategoryB.pivotalIso (F.obj X)).hom ▷ ((F.obj X)ᘁ : D) ≫
          ε_ ((F.obj X)ᘁ : D) (((F.obj X)ᘁ : D)ᘁ : D) =
        μ F X (Xᘁ : C) ≫
          F.map ((PivotalCategoryB.pivotalIso X).hom ▷ (Xᘁ : C) ≫
            ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) ≫ Functor.OplaxMonoidal.η F

end TensorCat

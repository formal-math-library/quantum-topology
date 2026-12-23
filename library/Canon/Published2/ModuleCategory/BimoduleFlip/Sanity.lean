/-
Tests for flips of functors of bimodule categories.
-/
import Canon.Published2.ModuleCategory.BimoduleFlip
import Canon.TensorCat.BimoduleFunctorCategory

/-!
# Tests for flips of functors of bimodule categories

The flip of a functor has the same underlying functor, and its structure maps are the old ones with
the two sides exchanged. Identities and composites are preserved.
-/

namespace Published2.BimoduleFlip.Sanity

open CategoryTheory MonoidalCategory TensorCat MonoidalOpposite

universe w v u

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  MonoidalRightAction.monoidalOppositeRightAction Published3.flipBoth

variable {k : Type w} [Field k] {C D M N : Type u} [Category.{v} C] [MonoidalCategory C]
  [Category.{v} D] [MonoidalCategory D] [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M] [Category.{v} N]
  [Preadditive N] [Linear k N] [MonoidalLeftAction C N] [MonoidalRightAction D N]
  [BimoduleCategory C D N]

/-- The flip of a functor has the same underlying functor, and its structure maps are those of the
functor with the two sides exchanged. -/
theorem bimoduleFunctor_formulas (F : BimoduleFunctor k C D M N) (c : C) (m : M) (d : D) :
    (bimoduleFunctor F).toFunctor = F.toFunctor ∧
      Functor.OplaxLeftLinear.δₗ (bimoduleFunctor F).toFunctor (mop d) m =
        Functor.OplaxRightLinear.δᵣ F.toFunctor m d ∧
      Functor.OplaxRightLinear.δᵣ (bimoduleFunctor F).toFunctor m (mop c) =
        Functor.OplaxLeftLinear.δₗ F.toFunctor c m :=
  ⟨rfl, rfl, rfl⟩

variable (k C D M) in
/-- The flip of the identity functor is the identity functor. -/
theorem bimoduleFunctor_id :
    bimoduleFunctor (BimoduleFunctor.id k C D M) = BimoduleFunctor.id k Dᴹᵒᵖ Cᴹᵒᵖ M :=
  rfl

/-- The flip of a composite functor is the composite of the flips. -/
theorem bimoduleFunctor_comp {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
    [MonoidalLeftAction C P] [MonoidalRightAction D P] [BimoduleCategory C D P]
    (F : BimoduleFunctor k C D M N) (G : BimoduleFunctor k C D N P) :
    bimoduleFunctor (F.comp G) = (bimoduleFunctor F).comp (bimoduleFunctor G) :=
  rfl

end Published2.BimoduleFlip.Sanity

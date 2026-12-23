/-
Functors of bimodule categories with both actions moved to the other side.
-/
import Canon.Published3.ModuleCategory.Flip
import Canon.TensorCat.BimoduleFunctor

/-!
# Flips of functors of bimodule categories

A `(C, D)`-bimodule category is a `(Dᴹᵒᵖ, Cᴹᵒᵖ)`-bimodule category when both actions are moved to
the other side (`Published3.flipBoth`). The same holds for functors of bimodule categories.

* `Published2.BimoduleFlip.bimoduleFunctor F`: the flipped bimodule functor.
-/

namespace Published2.BimoduleFlip

open CategoryTheory MonoidalCategory TensorCat MonoidalOpposite

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u} [Category.{v} D]
  [MonoidalCategory D]

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  MonoidalRightAction.monoidalOppositeRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

attribute [local instance] Published3.flipBoth in
/-- The flip of a functor `F` of `(C, D)`-bimodule categories: the same functor as a functor of the
flipped bimodule categories. Its structure isomorphism for the left action of `mop d` is the one of
`F` for the right action of `d`, and the other way round.

See more: dsps-dualizable-tensor-categories p.47
See more: standard textbooks -/
def bimoduleFunctor {k : Type w} [Field k] {M N : Type u} [Category.{v} M] [Preadditive M]
    [Linear k M] [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M]
    [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
    [MonoidalRightAction D N] [BimoduleCategory C D N] (F : BimoduleFunctor k C D M N) :
    BimoduleFunctor k Dᴹᵒᵖ Cᴹᵒᵖ M N where
  toFunctor := F.toFunctor
  leftLinear :=
    { μₗ := fun d m => μᵣ F.toFunctor m (unmop d)
      δₗ := fun d m => δᵣ F.toFunctor m (unmop d)
      μₗ_naturality_left := fun f m => μᵣ_naturality_right F.toFunctor m f.unmop
      μₗ_naturality_right := fun d _ _ f => μᵣ_naturality_left F.toFunctor f (unmop d)
      μₗ_associativity := fun d d' m => μᵣ_associativity F.toFunctor m (unmop d') (unmop d)
      μₗ_unitality := fun m => μᵣ_unitality F.toFunctor (C := D) m
      δₗ_naturality_left := fun f m => δᵣ_naturality_right F.toFunctor m f.unmop
      δₗ_naturality_right := fun d _ _ f => δᵣ_naturality_left F.toFunctor f (unmop d)
      δₗ_associativity := fun d d' m => δᵣ_associativity F.toFunctor m (unmop d') (unmop d)
      δₗ_unitality_inv := fun m => δᵣ_unitality_inv F.toFunctor (C := D) m
      μₗ_comp_δₗ := fun d m => Functor.RightLinear.μᵣ_comp_δᵣ F.toFunctor m (unmop d)
      δₗ_comp_μₗ := fun d m => Functor.RightLinear.δᵣ_comp_μᵣ F.toFunctor m (unmop d) }
  rightLinear :=
    { μᵣ := fun m c => μₗ F.toFunctor (unmop c) m
      δᵣ := fun m c => δₗ F.toFunctor (unmop c) m
      μᵣ_naturality_right := fun m _ _ f => μₗ_naturality_left F.toFunctor f.unmop m
      μᵣ_naturality_left := fun f c => μₗ_naturality_right F.toFunctor (unmop c) f
      μᵣ_associativity := fun m c c' => μₗ_associativity F.toFunctor (unmop c') (unmop c) m
      μᵣ_unitality := fun m => μₗ_unitality F.toFunctor (C := C) m
      δᵣ_naturality_right := fun m _ _ f => δₗ_naturality_left F.toFunctor f.unmop m
      δᵣ_naturality_left := fun f c => δₗ_naturality_right F.toFunctor (unmop c) f
      δᵣ_associativity := fun m c c' => δₗ_associativity F.toFunctor (unmop c') (unmop c) m
      δᵣ_unitality_inv := fun m => δₗ_unitality_inv F.toFunctor (C := C) m
      μᵣ_comp_δᵣ := fun m c => Functor.LeftLinear.μₗ_comp_δₗ F.toFunctor (unmop c) m
      δᵣ_comp_μᵣ := fun m c => Functor.LeftLinear.δₗ_comp_μₗ F.toFunctor (unmop c) m }
  isRightExactLinear := F.isRightExactLinear
  middle d m c := by
    have h (c : C) (m : M) (d : D) :
        F.toFunctor.map (BimoduleCategory.middleAssocIso c m d).inv ≫ δᵣ F.toFunctor (c ⊙ₗ m) d ≫
            δₗ F.toFunctor c m ⊵ᵣ d =
          δₗ F.toFunctor c (m ⊙ᵣ d) ≫ c ⊴ₗ δᵣ F.toFunctor m d ≫
            (BimoduleCategory.middleAssocIso c (F.toFunctor.obj m) d).inv := by
      rw [← cancel_mono (BimoduleCategory.middleAssocIso c (F.toFunctor.obj m) d).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [← F.middle, ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
        Category.id_comp]
    exact h (unmop c) m (unmop d)

end Published2.BimoduleFlip

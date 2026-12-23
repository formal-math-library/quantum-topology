/-
Equivariantization, as a 2-functor.
-/
import Canon.Published2.EquivariantFunctor.InducedFunctor
import Canon.Published2.EquivariantFunctor.TwoCategory
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Category.Cat

/-!
# The 2-functor of equivariant objects

A `G`-equivariant functor between two categories with actions of a group `G` induces a functor
between their categories of equivariant objects, and a morphism of equivariant functors induces a
natural transformation. The identity functor induces the identity and a composite induces the
composite, up to isomorphisms. So `C ↦ C^G` is a 2-functor on the categories with an action of `G`.

## Main definitions

* `Published2.CategoryWithAction.equivariantization G`: this 2-functor.
-/

namespace Published2.CategoryWithAction

open CategoryTheory TensorCat Bicategory

universe w v u

/-- **Equivariantization**, the 2-functor `C ↦ C^G` from the 2-category of categories with an action
of the group `G` to the 2-category of categories. It sends a category with an action to the category
of its `G`-equivariant objects, a `G`-equivariant functor to the functor that it induces on
equivariant objects, and a morphism of `G`-equivariant functors to the natural transformation that
it induces. The isomorphisms for the identity functors and for the composites are the identities of
the underlying objects.

See more: dgno-braided-fusion-i p.35
See more: dgno-braided-fusion-i p.34
See more: hesse-schweigert-valentino-frobenius-homotopy-fixed-points p.6
Convention: `G` is any group and the categories are any, and `C^G` is a category, as in the last source; for linear categories the first one also records the action of the representations of `G` on it. -/
def equivariantization (G : Type w) [Group G] :
    CategoryWithAction.{w, v, u} G ⥤ᵖ Cat.{v, max w u v} where
  obj X := Cat.of (EquivariantObject X.action)
  map F := (EquivariantFunctor.equivariantization F).toCatHom
  map₂ τ := (EquivariantFunctor.equivariantizationMap τ).toCatHom₂
  mapId X := Cat.Hom.isoMk (F := (EquivariantFunctor.id X.action).equivariantization) (G := 𝟭 _)
    (NatIso.ofComponents (fun Y => EquivariantObject.isoMk (Iso.refl Y.obj) fun g => by
      simp [EquivariantFunctor.equivariantization, EquivariantFunctor.mapObj,
        EquivariantFunctor.id])
      fun f => EquivariantObject.hom_ext
        ((Category.comp_id f.hom).trans (Category.id_comp f.hom).symm))
  mapComp F F' := Cat.Hom.isoMk (F := (EquivariantFunctor.comp F F').equivariantization)
    (G := EquivariantFunctor.equivariantization F ⋙ EquivariantFunctor.equivariantization F')
    (NatIso.ofComponents (fun Y =>
      EquivariantObject.isoMk (Iso.refl (F'.functor.obj (F.functor.obj Y.obj))) fun g => by
        simp [EquivariantFunctor.equivariantization, EquivariantFunctor.mapObj,
          EquivariantFunctor.comp])
      fun f => EquivariantObject.hom_ext
        ((Category.comp_id (F'.functor.map (F.functor.map f.hom))).trans
          (Category.id_comp _).symm))
  map₂_whisker_left _ _ _ _ := Cat.Hom₂.ext (NatTrans.ext (funext fun _ =>
    EquivariantObject.hom_ext
      ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))))
  map₂_whisker_right _ _ := Cat.Hom₂.ext (NatTrans.ext (funext fun _ => EquivariantObject.hom_ext
    ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))))
  map₂_associator _ _ F := Cat.Hom₂.ext (NatTrans.ext (funext fun _ =>
    EquivariantObject.hom_ext (by
      change 𝟙 (F.functor.obj _) = 𝟙 _ ≫ F.functor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
      simp)))
  map₂_left_unitor F := Cat.Hom₂.ext (NatTrans.ext (funext fun _ => EquivariantObject.hom_ext (by
    change 𝟙 (F.functor.obj _) = 𝟙 _ ≫ F.functor.map (𝟙 _) ≫ 𝟙 _
    simp)))
  map₂_right_unitor F := Cat.Hom₂.ext (NatTrans.ext (funext fun _ => EquivariantObject.hom_ext (by
    change 𝟙 (F.functor.obj _) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp)))

end Published2.CategoryWithAction

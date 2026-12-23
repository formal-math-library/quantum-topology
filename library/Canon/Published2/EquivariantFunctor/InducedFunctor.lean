/-
The functor of equivariant objects that an equivariant functor induces.
-/
import Canon.Lemmas.TensorCat.EquivariantObject
import Canon.Published2.EquivariantFunctor.Basic
import Canon.Published2.EquivariantFunctor.ObjectMap

/-!
# The functors of equivariant objects

A `G`-equivariant functor `F` between two categories with actions of a group `G` sends equivariant
objects to equivariant objects, and a morphism of equivariant functors gives a natural
transformation.

## Main definitions

* `Published2.EquivariantFunctor.equivariantization F`: the functor of equivariant objects.
* `Published2.EquivariantFunctor.equivariantizationMap τ`: the natural transformation given by a
  morphism `τ` of equivariant functors.
-/

namespace Published2.EquivariantFunctor

open CategoryTheory TensorCat

universe w v v' u u'

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {T : CategoryGroupAction G C} {T' : CategoryGroupAction G D}

/-- The functor between the categories of equivariant objects that a `G`-equivariant functor `F`
induces: it sends an equivariant object to its image and a morphism `f` to `F f`.

See more: dgno-braided-fusion-i p.34 -/
def equivariantization (F : EquivariantFunctor T T') :
    EquivariantObject T ⥤ EquivariantObject T' where
  obj := F.mapObj
  map {X Y} f := ⟨F.functor.map f.hom, fun g => by
    have h := (F.iso g).inv.naturality f.hom
    simp only [Functor.comp_map] at h
    simp only [mapObj, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom,
      Category.assoc]
    rw [← Functor.map_comp, f.comm g, Functor.map_comp, reassoc_of% h]⟩
  map_id X := EquivariantObject.hom_ext (F.functor.map_id X.obj)
  map_comp f f' := EquivariantObject.hom_ext (F.functor.map_comp f.hom f'.hom)

/-- The natural transformation between the functors of equivariant objects that a morphism `τ` of
`G`-equivariant functors induces: at an equivariant object, it is `τ` at the underlying object.

See more: dgno-braided-fusion-i p.35 -/
def equivariantizationMap {F F' : EquivariantFunctor T T'} (τ : F ⟶ F') :
    F.equivariantization ⟶ F'.equivariantization where
  app X := ⟨τ.natTrans.app X.obj, fun g => by
    have h₁ : τ.natTrans.app ((T.F g).obj X.obj) = (F.iso g).hom.app X.obj ≫
        (T'.F g).map (τ.natTrans.app X.obj) ≫ (F'.iso g).inv.app X.obj := by
      rw [← Category.assoc, τ.comm, Category.assoc, Iso.hom_inv_id_app]
      exact (Category.comp_id _).symm
    have h₂ := τ.natTrans.naturality (X.u g).hom
    simp only [equivariantization, mapObj, Iso.trans_hom, Iso.symm_hom, Iso.app_inv,
      Functor.mapIso_hom, Category.assoc]
    rw [h₂, h₁]
    simp⟩
  naturality X Y f := EquivariantObject.hom_ext (τ.natTrans.naturality f.hom)

end Published2.EquivariantFunctor

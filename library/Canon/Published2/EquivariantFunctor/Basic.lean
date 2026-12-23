/-
Morphisms of equivariant functors.
-/
import Canon.Published2.EquivariantFunctor.Composition
import Canon.Published2.EquivariantFunctor.Inverse

/-!
# Morphisms of equivariant functors

## Main definitions

* `Published2.EquivariantFunctor.Hom F F'`: the morphisms between two equivariant functors.
-/

namespace Published2.EquivariantFunctor

open CategoryTheory TensorCat

universe w v v' u u'

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {T : CategoryGroupAction G C} {T' : CategoryGroupAction G D}

/-- A morphism between two `G`-equivariant functors with the same source and target: a natural
transformation `τ` such that, for every `g` and every object `X`, the isomorphism of the first
functor at `X` followed by `T'_g` applied to `τ` at `X` is `τ` at `T_g X` followed by the
isomorphism of the second functor at `X`.

See more: egno-tensor-categories p.151
Convention: these are the morphisms of module functors for the discrete monoidal category of `G`; `G` is any group, and the categories and the functors need not be linear. -/
@[ext]
structure Hom (F F' : EquivariantFunctor T T') where
  /-- The underlying natural transformation. -/
  natTrans : F.functor ⟶ F'.functor
  /-- The natural transformation commutes with the isomorphisms of the two functors. -/
  comm (g : G) (X : C) :
    (F.iso g).hom.app X ≫ (T'.F g).map (natTrans.app X) =
      natTrans.app ((T.F g).obj X) ≫ (F'.iso g).hom.app X

/-- The category of `G`-equivariant functors between two categories with actions of `G`, with the
identities and the composition of natural transformations. -/
instance category : Category (EquivariantFunctor T T') where
  Hom := Hom
  id F := ⟨𝟙 F.functor, fun g X => by simp⟩
  comp τ τ' := ⟨τ.natTrans ≫ τ'.natTrans, fun g X => by
    rw [NatTrans.comp_app, Functor.map_comp, ← Category.assoc, τ.comm, Category.assoc, τ'.comm,
      NatTrans.comp_app, Category.assoc]⟩

end Published2.EquivariantFunctor

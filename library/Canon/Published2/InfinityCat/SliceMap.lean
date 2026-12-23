import Canon.AlgebraicTopology.Quasicategory.JoinSlice

/-!
# Functoriality of overcategories

A map of simplicial sets `F : C ⟶ D` carries the simplices over an object `y` of `C` to simplices
over the object `F y` of `D`.

## Main definitions

* `Published2.InfinityCat.sliceOverVertexMap F y`: the map `C_{/y} ⟶ D_{/F(y)}`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite
open AugmentedSimplexCategory (equivAugmentedSimplicialObject inr)

namespace Published2.InfinityCat

/-- The map `C_{/y} ⟶ D_{/F(y)}` of overcategories induced by a map `F : C ⟶ D` of simplicial sets:
a simplex of the source, which is a map `Δ[n] ⋆ Δ[0] ⟶ C` that carries the cone point to `y`, is
composed with `F`.

See more: lurie-htt p.61 -/
noncomputable def sliceOverVertexMap {C D : SSet.{u}} (F : C ⟶ D) (y : C _⦋0⦌) :
    SSet.sliceOverVertex y ⟶ SSet.sliceOverVertex (F.app _ y) where
  app n := ↾fun s ↦ ⟨s.1 ≫ Functor.whiskerLeft _ (equivAugmentedSimplicialObject.inverse.map
    ((SimplicialObject.trivAugmentation _).map F)), fun b σ ↦ by
      rw [← SSet.const_comp, Functor.map_comp, Functor.map_comp]
      exact (NatTrans.naturality_apply (equivAugmentedSimplicialObject.inverse.map
        ((SimplicialObject.trivAugmentation _).map F)) (inr _ _).op _).symm.trans
          (congrArg _ (s.2 b σ))⟩
  naturality n m θ := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext (NatTrans.ext (funext fun b ↦
      ConcreteCategory.hom_ext _ _ fun σ ↦ ?_))
    exact NatTrans.naturality_apply (equivAugmentedSimplicialObject.inverse.map
      ((SimplicialObject.trivAugmentation _).map F)) _ _

end Published2.InfinityCat

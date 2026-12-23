import Canon.InfinityFoundations.MappingSpace
import Canon.Published2.InfinityCat.SliceMap

/-!
# Functoriality of right mapping spaces

A map of simplicial sets `F : C ⟶ D` induces maps of mapping spaces, each mapping space being a
fibre of the projection from an overcategory.

## Main definitions

* `Published2.InfinityCat.rightMappingSpaceMap F x y`: the map `Hom^R(x, y) ⟶ Hom^R(F x, F y)`.
-/

universe u

open CategoryTheory MonoidalCategory Limits Simplicial
open AugmentedSimplexCategory (equivAugmentedSimplicialObject inclusion)

namespace Published2.InfinityCat

variable {C D : SSet.{u}}

/-- The maps of overcategories commute with the projections to `C` and `D`. -/
theorem sliceOverVertexMap_forget (F : C ⟶ D) (y : C _⦋0⦌) :
    sliceOverVertexMap F y ≫ Export.sliceOverVertexForget (F.app _ y) =
      Export.sliceOverVertexForget y ≫ F := by
  ext n s
  exact (NatTrans.naturality_apply (equivAugmentedSimplicialObject.inverse.map
    ((SimplicialObject.trivAugmentation _).map F)) (ρ_ (inclusion.obj n.unop)).inv.op _).symm

/-- The map `Hom^R(x, y) ⟶ Hom^R(F x, F y)` of right mapping spaces induced by a map `F : C ⟶ D`
of simplicial sets: the map of overcategories `C_{/y} ⟶ D_{/F(y)}` on the fibres over `x` and
`F x`.

See more: lurie-htt p.45 ; lurie-htt p.61 -/
noncomputable def rightMappingSpaceMap (F : C ⟶ D) (x y : C _⦋0⦌) :
    InfinityFoundations.rightMappingSpace x y ⟶
      InfinityFoundations.rightMappingSpace (F.app _ x) (F.app _ y) :=
  pullback.map _ _ _ _ (sliceOverVertexMap F y) (𝟙 _) F (sliceOverVertexMap_forget F y).symm
    (by rw [SSet.const_comp, Category.id_comp])

end Published2.InfinityCat

import Canon.InfinityCat.FullyFaithful
import Canon.InfinityFoundations.MappingSpace.Sanity
import Canon.Published2.InfinityCat.RightMappingSpaceMap

/-!
# Tests for the functoriality of right mapping spaces
-/

namespace Published2.InfinityCat.RightMappingSpaceMapSanity

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits InfinityFoundations
open InfinityFoundations.MappingSpaceSanity

variable {C D E : SSet.{u}}

/-- The inclusion of `Hom^R(x, y)` in the overcategory of `y`. -/
noncomputable def toSlice (x y : C _⦋0⦌) : rightMappingSpace x y ⟶ SSet.sliceOverVertex y :=
  pullback.fst _ _

/-- On right mapping spaces it is the restriction of the map of overcategories. -/
theorem rightMappingSpaceMap_toSlice (F : C ⟶ D) (x y : C _⦋0⦌) :
    rightMappingSpaceMap F x y ≫ toSlice (F.app _ x) (F.app _ y) =
      toSlice x y ≫ sliceOverVertexMap F y :=
  pullback.lift_fst _ _ _

/-- A simplex of `Hom^R(x, y)`, read as a simplex of `C` of one dimension more, goes to its image
under `F`. -/
theorem rightCone_rightMappingSpaceMap (F : C ⟶ D) (x y : C _⦋0⦌) {n : SimplexCategory}
    (v : (rightMappingSpace x y).obj (op n)) :
    rightCone ((rightMappingSpaceMap F x y).app (op n) v) = F.app _ (rightCone v) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (rightMappingSpaceMap_toSlice F x y) (op n)) v
  exact congrArg coneOver h

/-- The identity induces the identity. -/
theorem rightMappingSpaceMap_id (x y : C _⦋0⦌) : rightMappingSpaceMap (𝟙 C) x y = 𝟙 _ := by
  ext n v
  exact (rightCone_bijOn x y n.unop).1 (rightCone_rightMappingSpaceMap _ x y v)

/-- A composite induces the composite. -/
theorem rightMappingSpaceMap_comp (F : C ⟶ D) (G : D ⟶ E) (x y : C _⦋0⦌) :
    rightMappingSpaceMap (F ≫ G) x y =
      rightMappingSpaceMap F x y ≫ rightMappingSpaceMap G (F.app _ x) (F.app _ y) := by
  ext n v
  refine (rightCone_bijOn _ _ n.unop).1 ((rightCone_rightMappingSpaceMap _ x y v).trans ?_)
  refine Eq.trans ?_ (rightCone_rightMappingSpaceMap G _ _ _).symm
  exact congrArg (G.app _) (rightCone_rightMappingSpaceMap F x y v).symm

/-! ### Comparison with the mapping spaces of arrows -/

/-- The projection of a mapping space to the arrows. -/
noncomputable def arrows (x y : C _⦋0⦌) : SSet.mapSpace C x y ⟶ (ihom Δ[1]).obj C :=
  pullback.fst _ _

/-- Maps to a mapping space are determined by their arrows. -/
theorem arrows_ext {x y : C _⦋0⦌} {Z : SSet.{u}} {f g : Z ⟶ SSet.mapSpace C x y}
    (h : f ≫ arrows x y = g ≫ arrows x y) : f = g :=
  pullback.hom_ext h (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The arrow of a simplex of the right mapping space. -/
theorem rightToMapSpace_arrows (x y : C _⦋0⦌) :
    rightToMapSpace x y ≫ arrows x y =
      toSlice x y ≫ sliceOverToFat y ≫ fatSliceOverArrow (SSet.const y) := by
  have h : fatSliceOverFibreToMapSpace x y ≫ arrows x y = pullback.fst _ _ ≫ fatSliceOverArrow _ :=
    pullback.lift_fst _ _ _
  refine (Category.assoc _ _ _).trans ((congrArg _ h).trans ?_)
  exact (pullback.lift_fst_assoc _ _ _ _).trans (Category.assoc _ _ _)

/-- The arrow of a cone goes to the arrow of its image. -/
theorem sliceOverVertexMap_arrow (F : C ⟶ D) (y : C _⦋0⦌) :
    sliceOverVertexMap F y ≫ sliceOverToFat (F.app _ y) ≫ fatSliceOverArrow (SSet.const _) =
      sliceOverToFat y ≫ fatSliceOverArrow (SSet.const y) ≫ (ihom Δ[1]).map F := by
  ext n s
  change SSet.yonedaEquiv (MonoidalClosed.curry (prismOver n.unop ≫ collapseOver n.unop ≫
    SSet.yonedaEquiv.symm (F.app _ (coneOver s)))) = ((ihom Δ[1]).map F).app n
      (SSet.yonedaEquiv (MonoidalClosed.curry (prismOver n.unop ≫ collapseOver n.unop ≫
        SSet.yonedaEquiv.symm (coneOver s))))
  rw [← SSet.yonedaEquiv_comp, ← MonoidalClosed.curry_natural_right, Category.assoc, Category.assoc]
  congr 4
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Under the comparison with the mapping spaces it is the map in the definition of full
faithfulness. -/
theorem rightMappingSpaceMap_rightToMapSpace (F : C ⟶ D) (x y : C _⦋0⦌) :
    rightMappingSpaceMap F x y ≫ rightToMapSpace (F.app _ x) (F.app _ y) =
      rightToMapSpace x y ≫ _root_.InfinityCat.mapSpaceMap F x y := by
  have h : _root_.InfinityCat.mapSpaceMap F x y ≫ arrows _ _ = arrows x y ≫ (ihom Δ[1]).map F :=
    pullback.lift_fst _ _ _
  apply arrows_ext
  rw [Category.assoc, Category.assoc, h, rightToMapSpace_arrows,
    reassoc_of% rightMappingSpaceMap_toSlice, sliceOverVertexMap_arrow,
    reassoc_of% rightToMapSpace_arrows]

end Published2.InfinityCat.RightMappingSpaceMapSanity

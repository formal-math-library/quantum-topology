import Canon.InfinityFoundations.MappingSpace.Sanity
import Canon.Published2.InfinityCat.SliceMap

/-!
# Tests for the functoriality of overcategories
-/

namespace Published2.InfinityCat.SliceMapSanity

universe u

open CategoryTheory Simplicial Opposite InfinityFoundations
open InfinityFoundations.MappingSpaceSanity

variable {C D E : SSet.{u}}

/-- A simplex over `y`, read as a simplex of one dimension more with last vertex `y`, goes to its
image under `F`. -/
theorem coneOver_sliceOverVertexMap (F : C ⟶ D) (y : C _⦋0⦌) {n : SimplexCategoryᵒᵖ}
    (s : (SSet.sliceOverVertex y).obj n) :
    coneOver ((sliceOverVertexMap F y).app n s) = F.app _ (coneOver s) :=
  rfl

/-- The object `e : x ⟶ y` of the overcategory of `y` goes to `F e : F x ⟶ F y`. -/
theorem sliceOverVertexMap_edge (F : C ⟶ D) {x y : C _⦋0⦌} (e : SSet.Edge x y)
    (s : (SSet.sliceOverVertex y) _⦋0⦌) (hs : (coneOver s : C _⦋1⦌) = e.edge) :
    (coneOver ((sliceOverVertexMap F y).app _ s) : D _⦋1⦌) = (e.map F).edge :=
  congrArg (F.app _) hs

/-- The identity induces the identity. -/
theorem sliceOverVertexMap_id (y : C _⦋0⦌) : sliceOverVertexMap (𝟙 C) y = 𝟙 _ := by
  ext n s
  exact coneOver_injective y n rfl

/-- A composite induces the composite. -/
theorem sliceOverVertexMap_comp (F : C ⟶ D) (G : D ⟶ E) (y : C _⦋0⦌) :
    sliceOverVertexMap (F ≫ G) y = sliceOverVertexMap F y ≫ sliceOverVertexMap G (F.app _ y) := by
  ext n s
  exact coneOver_injective _ n rfl

end Published2.InfinityCat.SliceMapSanity

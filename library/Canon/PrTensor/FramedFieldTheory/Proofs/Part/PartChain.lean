/-
Composites of maps on cells.
-/
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedCells

/-!
# Composites of maps on cells

The maps on cells of a composite are composites, so a composite of maps injective on cells is
injective on cells.

## Main results

* `BraidedDualizability.FramedPart.cellsMap_comp`
* `BraidedDualizability.FramedPart.injectiveOnCells_cellsMap_comp`
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
  MonoidalCategory CartesianMonoidalCategory

open CobordismLow.DualLink

namespace BraidedDualizability.FramedPart

/-- Maps of cells of a composite. -/
theorem cellsMap_comp {N j : ℕ} {X Y Z : NUpleSimplicialSpace.{u} N} (f : Z ⟶ Y) (g : Y ⟶ X) :
    Bridge.cellsMap j (f ≫ g) = Bridge.cellsMap j f ≫ Bridge.cellsMap j g := by
  ext a b : 4
  rfl

/-- Composites of maps injective on cells. -/
theorem injectiveOnCells_cellsMap_comp {N : ℕ} {X Y Z : NUpleSimplicialSpace.{u} (N + 1 + 1)}
    {f : Z ⟶ Y} {g : Y ⟶ X} (hf : InjectiveOnCells (Bridge.cellsMap 1 f))
    (hg : InjectiveOnCells (Bridge.cellsMap 1 g)) :
    InjectiveOnCells (Bridge.cellsMap 1 (f ≫ g)) := by
  rw [cellsMap_comp]
  exact hf.comp hg

/-- A component inclusion followed by two maps injective on cells. -/
theorem injectiveOnCells_cellsMap_comp_comp {N : ℕ} {X Y Z W : NUpleSimplicialSpace.{u} (N + 1 + 1)}
    (ι : W ⟶ Z) (μ : Z ⟶ Y) (r : Y ⟶ X) (hι : ∀ K, IsComponentInclusion (ι.app K))
    (hZ : IsNUpleSegal Z) (hμ : InjectiveOnCells (Bridge.cellsMap 1 μ))
    (hr : InjectiveOnCells (Bridge.cellsMap 1 r)) :
    InjectiveOnCells (Bridge.cellsMap 1 (ι ≫ μ ≫ r)) := by
  refine injectiveOnCells_cellsMap_comp ?_ (injectiveOnCells_cellsMap_comp hμ hr)
  exact injectiveOnCells_of_componentInclusion (fun _ _ => hι _)
    fun a => hZ.isSegalSpace_cells_row (by omega) a

end BraidedDualizability.FramedPart

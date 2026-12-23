/-
Morphisms coming along inclusions of path components of first directions.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Full
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedReadingValues

/-!
# Morphisms along inclusions of components

Along a map which is levelwise an inclusion of path components a morphism between images of two
points comes from a morphism exactly when the vertices of its component of edges are images.

* `BraidedDualizability.FramedPart.exists_map_eq_of_mem_range`: such morphisms come from one.
* `BraidedDualizability.FramedPart.mem_range_of_edgeClass_map`: the converse.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open HigherCat.HoPoint (arrow)

namespace BraidedDualizability.FramedPart

variable {Z Z' : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z} {hZ' : IsSegalSpace Z'}
  {φ : Z ⟶ Z'} (hφ : ∀ l, IsComponentInclusion (φ.app l)) {x y : HoPoint hZ}

include hφ

/-- A morphism between images with an edge among the images comes from a morphism. -/
theorem exists_map_eq_of_mem_range
    (f : (HoPoint.map (hZ' := hZ') φ).obj x ⟶ (HoPoint.map (hZ' := hZ') φ).obj y)
    {w : (Z' _⦋1⦌) _⦋0⦌} (hw : SSet.π₀.mk w = (arrow f).edgeClass)
    (hmem : w ∈ Set.range ((φ.app (op ⦋1⦌)).app (op ⦋0⦌))) :
    ∃ g : x ⟶ y, (HoPoint.map φ).map g = f := by
  have := hZ'.1 1
  obtain ⟨t, ht⟩ := SSet.π₀.mk_surjective (f : SSet.π₀ (mapSpace Z' _ _))
  have he : SSet.π₀.mk ((hoPullback.fst _ _).app (op ⦋0⦌) t) = (arrow f).edgeClass :=
    (SSet.mapπ₀_mk _ t).symm.trans (congrArg (SSet.mapπ₀ _) ht)
  obtain ⟨c, hc⟩ := exists_mapπ₀_eq hφ t
    (((hφ _).mem_range_of_π₀_eq (he.trans hw.symm)).2 hmem)
  exact ⟨c, hc.trans ht⟩

/-- The edges of the component of an image are images. -/
theorem mem_range_of_edgeClass_map (g : x ⟶ y) {w : (Z' _⦋1⦌) _⦋0⦌}
    (hw : SSet.π₀.mk w = (arrow ((HoPoint.map (hZ' := hZ') φ).map g)).edgeClass) :
    w ∈ Set.range ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)) := by
  have := hZ'.1 1
  obtain ⟨t, ht⟩ := SSet.π₀.mk_surjective (g : SSet.π₀ (mapSpace Z _ _))
  have he : SSet.π₀.mk ((hoPullback.fst _ _).app (op ⦋0⦌) t) = (arrow g).edgeClass :=
    (SSet.mapπ₀_mk _ t).symm.trans (congrArg (SSet.mapπ₀ _) ht)
  exact ((hφ _).mem_range_of_π₀_eq (hw.trans ((FFT.edgeClass_arrow_map φ g).trans
    ((congrArg (SSet.mapπ₀ _) he.symm).trans (SSet.mapπ₀_mk _ _))))).2 ⟨_, rfl⟩

end BraidedDualizability.FramedPart

end

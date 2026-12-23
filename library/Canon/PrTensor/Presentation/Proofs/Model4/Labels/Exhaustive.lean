import Canon.PrTensor.Presentation.Proofs.Model4.Labels.ClassifiedExhaust
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.ReplacedCells
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.ReplacedExhaustive
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Classified
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.ObjectPoints

/-!
# The cells exhaust the replaced grids

For a Segal diagram of grids whose boundaries lift, the cells of exhaustive cell data, pushed into
the replaced grids, reach every component of objects, 1-, 2- and 3-morphisms, and transformations
are the components of 4-morphisms, which are contractible.

## Main results

* `CellLabels4.isExhaustive_map_constantPointMap`
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite Limits

namespace BraidedDualizability.BrTensModel.CellLabels4

open Canon Canon.MultiSimplicialSpace PrTensor GridDiagram

variable {k : Type u} [Field k] {S : SubBrTens k} {G : GridDiagram.{u + 1}} {L : CellLabels4 S G}

/-- Braided tensor categories reach every component of the objects of the replaced grids. -/
theorem surjective_π₀_objectPoint (hG : G.IsSegalGrid) (hL : L.IsExhaustive) :
    Function.Surjective fun A : S.Obj ↦
      SSet.π₀.mk ((L.cells.map G.constantPointMap).obj A) := fun c ↦ by
  obtain ⟨z, rfl⟩ := c.mk_surjective
  obtain ⟨x, hx⟩ := exists_π₀_mk_objectPoint hG.isStringDiagram_atSecond (m := 1) z
  obtain ⟨A, f, hf, h₁, h₀⟩ := hL.exists_obj x
  refine ⟨A, Eq.trans ?_ hx⟩
  exact (π₀_mk_objectPoint_eq_of_isInvertibleString hG.isStringDiagram_atSecond hf
    (eqToIso h₁) (eqToIso h₀)).symm

-- Comparing the iterated spaces of morphisms is slow.
set_option maxHeartbeats 1000000 in
/-- The cells of exhaustive cell data exhaust the replaced grids. -/
theorem isExhaustive_map_constantPointMap (hG : G.IsSegalGrid) (hB : G.HasBoundaryLifts)
    (hL : L.IsExhaustive) : (L.cells.map G.constantPointMap).IsExhaustive := by
  have hZ := isInjectivelyFibrant_replacedStrings G
  have hη := InjectiveReplacement.isLevelwiseWeakEquivalence_unit G.stringSpace
  have hX : IsInjectivelyFibrant (G.replacedStrings.level 1) := hZ.gammaLevel _
  have hS : IsSegalAlong 2 (G.replacedStrings.level 1) :=
    isSegalAlong_level hG.isStringDiagram_atSecond hZ hη 1
  have hE := hasFibrantEnds_classify_strings hG hZ hη
  have := quasicategory_directionVertices hS
  have : ∀ (x y : (G.replacedStrings.level 1).Object) l,
      SSet.Quasicategory ((directionVertices 1 (Hom x y)).obj l) := fun x y ↦
    quasicategory_directionVertices (isSegalAlong_hom hX (j := 1) hS x y)
  have : ∀ (x y : (G.replacedStrings.level 1).Object) (f g : (Hom x y).Object) l,
      SSet.Quasicategory ((directionVertices 0 (Hom f g)).obj l) := fun x y f g ↦
    quasicategory_directionVertices (isSegalAlong_hom (isInjectivelyFibrant_hom x y hX) (j := 0)
      (isSegalAlong_hom hX (j := 1) hS x y) f g)
  have hW : IsInjectivelyFibrant (G.replacedGrids.level 1) :=
    hG.isSegalClassified.isInjectivelyFibrant_replacedGrids.gammaLevel _
  have hv : IsLevelwiseWeakEquivalence G.toReplacedGrids :=
    Universe.GammaSpace.isLevelwiseWeakEquivalence_levelComparison 2 _ 1
      (InjectiveReplacement.isLevelwiseWeakEquivalence_unit G.gridSpace)
  have h₀ := surjective_π₀_objectPoint hG hL
  rw [L.map_constantPointMap_eq hX] at h₀ ⊢
  refine ⟨h₀, fun A B ↦ ?_, fun C D ↦ ?_, fun M N ↦ ?_, fun F F' ↦ ?_, fun f ↦ ?_⟩ <;>
    dsimp only [towerCells]
  · exact surjective_π₀_objectMap
      (isLevelwiseWeakEquivalence_classifiedOne G.toReplacedGrids _ _ hX hv hW hS hE)
      (surjective_π₀_classifiedOne hG hZ hη hL A B)
  · exact surjective_π₀_objectMap
      (isLevelwiseWeakEquivalence_classifiedTwo G.toReplacedGrids _ _ _ _ hX hv hW hS hE
        (hasFibrantEnds_classify_hom hG hB hZ hη _ _))
      (surjective_π₀_classifiedTwo hG hZ hη hL hB C D)
  · exact surjective_π₀_classifiedThree (v := G.toReplacedGrids) hG hB hZ hη hv hW hL M N
  · have h := bijective_π₀_classifiedFour (L := L) (v := G.toReplacedGrids) hG hB hZ hη hv hW
      hL F F'
    exact h
  · have h := isWeakEquivalence_classifiedFour_component (L := L) (v := G.toReplacedGrids)
      hG hB hZ hη hv hW f
    exact h

end BraidedDualizability.BrTensModel.CellLabels4

end

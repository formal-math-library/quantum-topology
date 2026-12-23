import Canon.TangleGeneral.Generation.Proofs.BirthPath.Export

/-!
# The births are attached to the maxima

The paths of births over parameters with smooth starts attach the births to the maxima by the cell
of the paths along its boundary relative to the two ends, when at each slot the paths read the
forms of a pair and their ends those with only extrema, by weak equivalences, and the forms
include locally in the framed heights.

## Main results

* `TangleGeneral.Generation.BirthPath.isAttached_births`: the attachment.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherBord HigherTangle
open TangleGeneral.Local (Sub IsLocal)

noncomputable section

namespace TangleGeneral.Generation.BirthPath

variable {k : ℕ} {S : SSet.{0}} (ι : S ⟶ signedTurnSet 0 k) (hι : HasSmoothStarts ι)

/-- The part of the cell which the paths of births send to the maxima. -/
theorem mem_maximaCurves_pathMap_iff {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (z : ((cellWith k (S ⊗ Δ[1])).obj K).obj L) :
    (maximaCurves k).Mem (((pathMap ι hι).app K).app L z) ↔
      (relBoundary (HigherCat.cellIndex (k + 1) (k + 1)) (pathEnds S)).Mem z :=
  mem_maximaCurves_app_iff _ (pathMap_mem_pairPart ι hι) (pathMap_mem_maximaCurves_iff ι hι) z

/-- **The births are attached to the maxima by the paths of births.** -/
theorem isAttached_births (hloc : IsLocal (Sub.homOfLE (pairCurves_le_framedCurves k)))
    (hleg : ∀ K t, Canon.IsWeakEquivalence (partLeg (pathMap ι hι) ⊤ (pairSlot univ K)
      (fun z ↦ (mem_pairPart_app_iff _ (pathMap_mem_pairPart ι hι) z).trans
        ⟨fun h ↦ ⟨h, trivial⟩, And.left⟩)
      (fun _ z h ↦ pairSlot_app _ (pathMap_mem_pairPart ι hι) z h) t))
    (hleg₀ : ∀ K t, Canon.IsWeakEquivalence (partLeg (pathMap ι hι) (pathEnds S)
      (oldSlot (V := maximaCurves k) (fun K ↦ pairPart univ K) (pairSlot univ) K)
      (mem_inf_iff (pathEnds S) _ (mem_maximaCurves_pathMap_iff ι hι)
        (fun K ↦ pairPart univ K) (mem_pairPart_app_iff _ (pathMap_mem_pairPart ι hι)))
      (fun _ z h ↦ pairSlot_app _ (pathMap_mem_pairPart ι hι) z h.1) t)) :
    IsAttached (relBoundary (HigherCat.cellIndex (k + 1) (k + 1)) (pathEnds S)).ι
      (Sub.lift
        ((relBoundary (HigherCat.cellIndex (k + 1) (k + 1)) (pathEnds S)).ι ≫ pathMap ι hι)
        (maximaCurves k) fun z ↦ (mem_maximaCurves_pathMap_iff ι hι z.1).2 z.2)
      (Sub.lift (pathMap ι hι) (pairCurves k)
          (mem_pairCurves_app _ (pathMap_mem_pairPart ι hι)) ≫
        Sub.homOfLE (pairCurves_le_framedCurves k))
      (Sub.homOfLE (maximaCurves_le_framedCurves k)) :=
  isAttached_framedCurves _ (pathMap_mem_pairPart ι hι) (pathMap_mem_maximaCurves_iff ι hι)
    hloc hleg hleg₀

end TangleGeneral.Generation.BirthPath

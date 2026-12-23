import Canon.TangleGeneral.Generation.Proofs.BirthPath
import Canon.TangleGeneral.Generation.Proofs.BirthPath.Form
import Canon.TangleGeneral.Generation.Proofs.Exports.Births
import Canon.TangleGeneral.Generation.Proofs.SmoothParameters

/-!
# The paths of births as a cell of forms of a pair

The members of the paths of births have the form of a pair, and only extrema exactly over the two
ends.  So they attach the births to the maxima, when at each slot they read the forms, and their
ends the forms with extrema, by weak equivalences and the pairs include locally.

## Main results

* `TangleGeneral.Generation.BirthPath.pathMap_mem_pairPart`: the members are forms of a pair.
* `TangleGeneral.Generation.BirthPath.pathMap_mem_maximaCurves_iff`: the ends have extrema.
* `TangleGeneral.Generation.BirthPath.hasSmoothStarts_smoothSignedTurnSet`: parameters.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherBord HigherTangle
open TangleGeneral.Local (Sub IsLocal)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Generation.BirthPath

variable {k : ℕ} {S : SSet.{0}} (ι : S ⟶ signedTurnSet 0 k) (hι : HasSmoothStarts ι)
  (L : SimplexCategoryᵒᵖ) (u : (S ⊗ Δ[1] : SSet.{0}).obj L)

/-- The cell itself goes to the family of its parameter. -/
theorem pathMap_cell :
    ((pathMap ι hι).app (op (HigherCat.cellIndex (k + 1) (k + 1)))).app L (ULift.up (𝟙 _), u) =
      (pathData ι hι u).family :=
  MarkedSimplex.reindex_id _

/-- **The members are forms of a pair.** -/
theorem pathMap_mem_pairPart :
    ((pathMap ι hι).app (op (HigherCat.cellIndex (k + 1) (k + 1)))).app L (ULift.up (𝟙 _), u) ∈
      (pairPart univ _).obj L := by
  rw [pathMap_cell]
  exact (pathData ι hι u).family_mem_pairPart fun _ ↦ trivial

/-- **The members have only extrema exactly over the ends.** -/
theorem pathMap_mem_maximaCurves_iff :
    (maximaCurves k).Mem
      (((pathMap ι hι).app (op (HigherCat.cellIndex (k + 1) (k + 1)))).app L
        (ULift.up (𝟙 _), u)) ↔ u ∈ (pathEnds S).obj L := by
  refine (mem_maximaCurves_iff ι hι _).trans (or_iff_right ?_)
  rw [IsOnBoundary, HigherCat.mem_representableBoundaryPresheaf_iff]
  exact fun ⟨i, hi⟩ ↦ hi Function.surjective_id

variable (k) in
/-- **The turns with signs with smooth starts are parameters of the paths.** -/
theorem hasSmoothStarts_smoothSignedTurnSet :
    HasSmoothStarts (smoothSignedTurnSet 0 k).ι := fun _ z i ↦
  let ⟨G, hG, hG'⟩ := z.2
  ⟨fun y ↦ G y (Sum.inr i.castSucc), (contDiff_euclidean.1 hG) _,
    fun s ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) ↦ v (Sum.inr i.castSucc))
      (hG' s)⟩

end TangleGeneral.Generation.BirthPath

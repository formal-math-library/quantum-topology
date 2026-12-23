import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.Boundary
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.Extremum.Faces

/-!
# An extremum attaches along its two labelled ends

On the boundary of its cell the extremum of a smooth family of turns is the value of the attaching
map of its two ends: nothing, except over the outer interval of the time on its side, where it is
the product of the two points labelled by the turn and the side with the selected intervals.

## Main results

* `TangleGeneral.DimensionOne.turnExtremum_reindex_eq_attachEnds`: the extremum on the boundary.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Generation (Turn turnMember turnExtremum)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k m : ℕ} {B : C(ExtSimplex m, Turn 0 k)}
  {hB : ExtSimplex.IsSmooth fun s ↦ Generation.startVector (B s)} {U : Directions k m}
  (hU : ∀ (s : ExtSimplex m) (i : Fin k),
    U.curve.toFun s i = Generation.startVector (B s) (Sum.inr i.castSucc))

include hU in
/-- An end of the starting directions. -/
theorem endCurve_eq (b : Bool) (s : ExtSimplex m) :
    (U.endCurve b).toFun s = fun i ↦ signOf b / 2 * (turnMember B hB).dir s.1 i := by
  funext i
  have e : U.curve.toFun s i = (turnMember B hB).dir s.1 i :=
    (hU s i).trans (Generation.start_turnMember B hB s i)
  cases b <;> simp [Directions.endCurve, e, signOf]
  ring

include hU in
/-- **On the boundary of its cell the extremum of a smooth family of turns is the value of the
attaching map of its ends** in the starting directions. -/
theorem turnExtremum_reindex_eq_attachEnds (up : Bool) (mk : C(ExtSimplex m, Bool))
    {K : (Fin (k + (0 + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((HigherCat.representableBoundary.{0}
      (HigherCat.cellIndex (k + (0 + 1)) (k + (0 + 1))) ⋙ tensorRight Δ[m]).obj K).obj L) :
    ((turnExtremum B hB up mk).toTangSimplex.reindex fun i ↦ (z.1.1.down i).toOrderHom).spatial
        (SSet.stdSimplex.objEquiv z.2).toOrderHom =
      (((attachEnds B up U).app K).app L z).1 := by
  have hg : ∃ i, ¬ Function.Surjective (z.1.1.down i).toOrderHom :=
    (HigherCat.mem_representableBoundaryPresheaf_iff _).1 z.1.2
  have hI : ∀ (kk : Fin (k + 1) → ℕ) (_ : ∀ i, kk i = 1) (i : Fin (k + 1))
      (g : Fin ((K.unop i).len + 1) →o Fin (kk i + 1))
      (g' : Fin ((K.unop i).len + 1) →o Fin 2), (∀ x, (g x : ℕ) = g' x) →
      (standardIntervals (kk i) L.unop.len).reindex g =
        (standardIntervals 1 L.unop.len).reindex g' := by
    intro kk hk i g g' e
    obtain rfl : kk = fun _ ↦ 1 := funext hk
    obtain rfl : g = g' := OrderHom.ext _ _ (funext fun x ↦ Fin.ext (e x))
    rfl
  refine eq_attachEnds up B U z _ (funext fun i ↦ hI _ Generation.cellLengths_eq i _ _ fun _ ↦ rfl)
    (fun x ↦ ?_) fun s v hv b hbv t ↦ ?_
  · refine (mem_extremumMember_reindex_iff hg
      (Total.map (SSet.stdSimplex.objEquiv z.2).toOrderHom x)).trans (and_congr ?_ ?_)
    · cases up
      · exact (Fin.ext_iff (a := select z.1.1.down (Fin.last (k + 0)) 0) (b := 0)).symm
      · exact (Fin.ext_iff (a := select z.1.1.down (Fin.last (k + 0)) (Fin.last _)) (b := 1)).symm
    · simp only [endCurve_eq (hB := hB) hU, funext_iff]
      exact Iff.rfl
  · exact framing_turnExtremum_reindex hg
      (ExtSimplex.map (SSet.stdSimplex.objEquiv z.2).toOrderHom s) v hv b
      (congrFun (hbv.trans (endCurve_eq (hB := hB) hU b _))) t

end TangleGeneral.DimensionOne

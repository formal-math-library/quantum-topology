import Canon.TangleGeneral.DimensionOne.Proofs.Halves.FaceBoundary
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.StandardCells

/-!
# The faces in two colours on the boundaries of the centred extrema

On the boundary of the cell the centred extremum has the standard intervals selected there, one
point at the origin of radius one half at most, and at the start of the edge the selected standard
intervals of time.  So the faces in two colours restrict to the ends of the extrema there.

## Main results

* `TangleGeneral.DimensionOne.facesBoundary_faceEnds`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Generation (forgetSign edgeTime edgeTime_const)
open HigherCat (initFunctor)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ}

/-- The parts of a selection of the cell keep its values. -/
theorem val_cellSplit_fst {K : (Fin (k + (0 + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (f : ((HigherCat.representable.{0} (timedCellIndex k)).obj K).obj L) (i : Fin (k + 0))
    (j : Fin ((K.unop i.castSucc).len + 1)) :
    ((ULift.down (α := (initFunctor (k + 0)).obj K.unop ⟶ HigherCat.cellIndex (k + 0) k)
      (((cellSplit k).app K).app L f).1 i).toOrderHom j : ℕ) = select f.down i.castSucc j := by
  have h := congrArg (fun g ↦ (g.toOrderHom j : ℕ)) (cellSplit_fst_apply f i)
  refine h.trans ?_
  exact val_eqToHom_apply _ _

/-- **The faces in two colours restrict on the boundaries of the centred extrema to their ends.** -/
theorem facesBoundary_faceEnds (up : Bool) :
    Functor.whiskerRight (facesBoundary k up) (tensorRight (signedTurns k)) ≫ faceEnds k =
      Functor.whiskerLeft _ ((tensoringRight SSet.{0}).map (forgetSign 0 k)) ≫ endsShape k up := by
  refine diagram_hom_ext fun K L z ↦ ?_
  have hψ : ∀ j, (((((cellSplit k).app K).app L z.1.1).2.down).toOrderHom j : ℕ) =
      select z.1.1.down (Fin.last (k + 0)) j := fun j ↦
    val_eqToHom_apply (timedCellIndex_last k) _
  refine Prod.ext ?_ ?_
  · refine endsConfiguration_eq_endsFace (K := K.unop) _ _ _ _ up z.1.1.down hψ (fun i ↦ ?_)
      (fun x ↦ ?_) fun q ↦ rfl
    · have h := val_cellSplit_fst (L := L) z.1.1 i
      exact IntSimplex.ext
        (funext fun j ↦ funext fun _ ↦ congrArg (fun n : ℕ ↦ 4 * (n : ℝ) - 3) (h j))
        (funext fun j ↦ funext fun _ ↦ congrArg (fun n : ℕ ↦ 4 * (n : ℝ) - 1) (h j))
    · constructor
      · rintro ⟨⟨-, h, -⟩, hb⟩
        exact ⟨funext h, hb⟩
      · rintro ⟨h, hb⟩
        refine ⟨⟨Subsingleton.elim _ _, fun b ↦ congrFun h _, fun i ↦ ?_⟩, hb⟩
        rw [h]
        have hbox : ∀ (n : ℕ), n = 1 → (standardIntervals n L.unop.len).a 0 x.2.2 < 0 ∧
            0 < (standardIntervals n L.unop.len).b (Fin.last n) x.2.2 := by
          rintro _ rfl
          norm_num [standardIntervals]
        exact hbox _ (by simp [HigherCat.cellIndex])
  · refine IntSimplex.ext ?_ ?_ <;> funext j s
    · show 4 * (((((((cellSplit k).app K).app L z.1.1).2.down).toOrderHom j : Fin 2) : ℕ) : ℝ) - 3 +
        4 * edgeTime L.unop (SimplexCategory.const L.unop ⦋1⦌ 0) s.1 =
          4 * ((select z.1.1.down (Fin.last (k + 0)) j : ℕ) : ℝ) - 3
      rw [edgeTime_const, hψ]
      simp
    · show 4 * (((((((cellSplit k).app K).app L z.1.1).2.down).toOrderHom j : Fin 2) : ℕ) : ℝ) - 1 +
        4 * edgeTime L.unop (SimplexCategory.const L.unop ⦋1⦌ 0) s.1 =
          4 * ((select z.1.1.down (Fin.last (k + 0)) j : ℕ) : ℝ) - 1
      rw [edgeTime_const, hψ]
      simp

end TangleGeneral.DimensionOne

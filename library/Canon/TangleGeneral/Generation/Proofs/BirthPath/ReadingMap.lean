import Canon.TangleGeneral.Generation.Proofs.BirthPath.Export
import Canon.TangleGeneral.Generation.Proofs.BirthPath.Reading
import Canon.TangleGeneral.Generation.Proofs.Pair.Legs.ReadingSelect

/-!
# The paths of births read as their parameters

Wherever a member of the paths of births has the form of a pair, over the cell or in selected
intervals of it, the reading of its form is the parameter of the path.

## Main results

* `TangleGeneral.Generation.BirthPath.readForm_pathMap`: the reading is the parameter.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherBord HigherTangle

noncomputable section

namespace TangleGeneral.Generation.BirthPath

variable {k l : ℕ}

/-- The data of a family read as its turns with signs. -/
theorem Data.readData_toPairData (D : Data k l) : D.toPairData.readData = D.turns :=
  D.toPairData.standardParams.readData_eq D.turns (fun _ ↦ Generation.sign_eq D.turns _ _)
    fun _ _ ↦ ⟨1, one_pos, (one_smul ℝ _).symm⟩

variable {S : SSet.{0}} (ι : S ⟶ signedTurnSet 0 k) (hι : HasSmoothStarts ι) {J : Set ℝ}
  {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- **The forms of the paths read as their parameters.** -/
theorem readForm_pathMap (z : ((cellWith k (S ⊗ Δ[1])).obj K).obj L)
    (h : ((pathMap ι hι).app K).app L z ∈ (pairPart J K).obj L) :
    ((readForm J K).app L ⟨_, h⟩).1 = ι.app L z.2.1 := by
  have h' : ((pathMap ι hι).app K).app L z ∈ (pairPart univ K).obj L := by
    obtain ⟨c, A, hA, -⟩ := h
    exact ⟨c, A, hA, fun _ ↦ trivial⟩
  have e : ((readForm J K).app L ⟨_, h⟩).1 = ((readForm univ K).app L ⟨_, h'⟩).1 :=
    (readForm_eq (⟨_, h⟩ : (pairPart J K : SSet.{0}).obj L) _
      (toMarked_formData (⟨_, h'⟩ : (pairPart univ K : SSet.{0}).obj L))).trans
      (readForm_eq (⟨_, h'⟩ : (pairPart univ K : SSet.{0}).obj L) _
        (toMarked_formData (⟨_, h'⟩ : (pairPart univ K : SSet.{0}).obj L))).symm
  refine e.trans ?_
  have key : ∀ x (hx : x ∈ (pairPart univ K).obj L),
      x = ((Marked k).map (z.1.down.op : op _ ⟶ K)).app L
        (((pathMap ι hι).app (op (HigherCat.cellIndex (k + 1) (k + 1)))).app L
          (ULift.up (𝟙 _), z.2)) →
      ((readForm univ K).app L ⟨x, hx⟩).1 = ι.app L z.2.1 := by
    rintro x hx rfl
    refine (readForm_map _ ⟨_, pathMap_mem_pairPart ι hι L z.2⟩ hx).trans ?_
    exact (readForm_eq
      (⟨_, pathMap_mem_pairPart ι hι L z.2⟩ : (pairPart univ _ : SSet.{0}).obj L)
      (pathData ι hι z.2).toPairData
      ((pathData ι hι z.2).toMarked_toPairData.trans (pathMap_cell ι hι L z.2).symm)).trans
      (pathData ι hι z.2).readData_toPairData
  exact key _ h' (IsCentredStep.app_eq_map_id (pathMap ι hι) z)

end TangleGeneral.Generation.BirthPath

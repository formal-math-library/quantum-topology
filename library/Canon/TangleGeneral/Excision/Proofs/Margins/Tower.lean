import Canon.TangleGeneral.Excision.Proofs.Margins.Step
import Canon.TangleGeneral.Excision.Proofs.StageTower

/-!
# The margin property of the tower of stages

When the first member of a tower of stages has the margin property for windows, so has each
member from its direction on, and the last member has the margin property of trimmings.

## Main results

* `TangleGeneral.Excision.CutModel.hasWindowMargin_stageTower`, `hasMargin_stageTower`.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism
open CobordismLow (Cuts.CutChain)

noncomputable section

namespace TangleGeneral.Excision.CutModel

variable {n N : ℕ} {M : CutModel n N} {Y : Local.Sub M.diagram}

/-- A member of the next stage over a point has a valid chain. -/
theorem exists_isValidChain_of_mem_nextStage {i : Fin N} {d : Local.Index N}
    {ρ : (M.diagram.obj d).obj (op (SimplexCategory.mk 0))} (h : (nextStage Y i).Mem ρ) :
    ∃ S : Cuts.CutChain, IsValidChain Y i ρ S := by
  obtain ⟨S, O, -, hx, hS⟩ := h (stdSimplex.vertex 0)
  exact ⟨S, hS (m := 0) (ContinuousMap.id _) fun y _ ↦ by
    rwa [CobordismLow.Tower.point_eq y (stdSimplex.vertex 0)]⟩

/-- A family with a valid chain is in the next stage. -/
theorem mem_nextStage_of_isValidChain {i : Fin N} {d : Local.Index N} {L : SimplexCategoryᵒᵖ}
    {τ : (M.diagram.obj d).obj L} {S : Cuts.CutChain} (h : IsValidChain Y i τ S) :
    (nextStage Y i).Mem τ :=
  Local.le_locallyMarked (validMarking Y i) diagramPullbacks map_pull
    (fun u _ _ h ↦ validMarking_pull u h) h

/-- **Margins of the tower.** When the first member has the margin property for windows, each
member has it from its direction on. -/
theorem hasWindowMargin_stageTower (hY : HasWindowMargin Y 0) :
    ∀ j ≤ N, HasWindowMargin (stageTower Y j) j := by
  intro j
  induction j with
  | zero => exact fun _ ↦ hY
  | succ j ih =>
    intro hj
    rw [stageTower_succ hj]
    exact HasWindowMargin.succ (i := ⟨j, hj⟩) (ih (Nat.le_of_succ_le hj))
      exists_isValidChain_of_mem_nextStage mem_nextStage_of_isValidChain

/-- **Margins.** When the first member has the margin property for windows, the last member has
the margin property of trimmings. -/
theorem hasMargin_stageTower (hY : HasWindowMargin Y 0) :
    (trimming M).HasMargin (stageTower Y N) :=
  HasWindowMargin.hasMargin (hasWindowMargin_stageTower hY N le_rfl)

end TangleGeneral.Excision.CutModel

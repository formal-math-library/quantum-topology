import Canon.TangleGeneral.Excision.Proofs.Stages

/-!
# The tower of stages of a cut model

From a subdiagram hereditary in all directions the stages in the directions `0, 1, …` form a
tower.  Its `j`th member is hereditary from the direction `j` on and the first member includes
locally in every other one.

The file adapts `CobordismLow.Structured.Proofs.Stage.Tower` from bordisms with fields to any cut
model.

## Main definitions

* `TangleGeneral.Excision.CutModel.stageTower Y j`: the tower.

## Main results

* `TangleGeneral.Excision.CutModel.isLocal_le_stageTower`.
-/

open CategoryTheory

noncomputable section

namespace TangleGeneral.Excision.CutModel

variable {n N : ℕ} {M : CutModel n N}

/-- The tower of stages: the member after `j` is the next stage in the direction `j`, for `j < N`,
and the tower is constant from `N` on. -/
def stageTower (Y : Local.Sub M.diagram) : ℕ → Local.Sub M.diagram
  | 0 => Y
  | j + 1 => if h : j < N then nextStage (stageTower Y j) ⟨j, h⟩ else stageTower Y j

/-- A member of the tower below `N` is followed by its next stage. -/
theorem stageTower_succ {Y : Local.Sub M.diagram} {j : ℕ} (hj : j < N) :
    stageTower Y (j + 1) = nextStage (stageTower Y j) ⟨j, hj⟩ :=
  dif_pos hj

variable {Y : Local.Sub M.diagram}

/-- The members of the tower are hereditary from their direction on. -/
theorem isHereditary_stageTower (hY : IsHereditary Y 0) :
    ∀ j ≤ N, IsHereditary (stageTower Y j) j
  | 0, _ => hY
  | j + 1, hj => by
    rw [stageTower_succ hj]
    exact isHereditary_nextStage (i := ⟨j, hj⟩)

/-- The first member lies in the others. -/
theorem le_stageTower (hY : IsHereditary Y 0) : ∀ j ≤ N, Y ≤ stageTower Y j
  | 0, _ => fun _ _ _ h ↦ h
  | j + 1, hj => by
    rw [stageTower_succ hj]
    exact fun _ _ _ h ↦ le_nextStage (i := ⟨j, hj⟩) (isHereditary_stageTower hY j (by omega)) _
      (le_stageTower hY j (by omega) _ h)

/-- The first member includes locally in the others. -/
theorem isLocal_le_stageTower (hY : IsHereditary Y 0) :
    ∀ j, (hj : j ≤ N) → Local.IsLocal (Local.Sub.homOfLE (le_stageTower hY j hj))
  | 0, hj => by
    have : IsIso (Local.Sub.homOfLE (le_stageTower hY 0 hj)) :=
      inferInstanceAs (IsIso (𝟙 Y.toDiagram))
    exact Local.isLocal_of_isIso _
  | j + 1, hj => by
    have hs := isHereditary_stageTower hY j (Nat.le_of_succ_le hj)
    have h := (isLocal_le_stageTower hY j (Nat.le_of_succ_le hj)).comp
      (isLocal_le_nextStage (i := ⟨j, hj⟩) hs)
    have key : ∀ {Z : Local.Sub M.diagram} (_ : nextStage (stageTower Y j) ⟨j, hj⟩ = Z)
        (hle : Y ≤ Z), Local.IsLocal (Local.Sub.homOfLE hle) := by
      rintro _ rfl hle
      exact h
    exact key (stageTower_succ hj).symm _

end TangleGeneral.Excision.CutModel

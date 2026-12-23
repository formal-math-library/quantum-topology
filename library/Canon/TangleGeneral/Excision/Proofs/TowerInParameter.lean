import Canon.TangleGeneral.Excision.Proofs.SmallBase
import Canon.TangleGeneral.Excision.Proofs.StageTower

/-!
# The tower of stages is decided near each parameter

Having a valid chain of cuts near each parameter is decided near each parameter.  So if membership
in the first member of a tower of stages is, so is membership in every member; this holds for the
tower over the families lying near each parameter in a hereditary subdiagram, which includes
locally in all of them.

## Main results

* `TangleGeneral.Excision.CutModel.isLocalInParameter_stageTower`.
* `TangleGeneral.Excision.CutModel.isLocal_le_stageTower_smallBase`: a hereditary subdiagram
  includes locally in the members of the tower over its base.
-/

open CategoryTheory Simplicial Opposite
open TangleGeneral.Local (Sub IsLocal)

noncomputable section

namespace TangleGeneral.Excision.CutModel

variable {n N : ℕ} {M : CutModel n N} {Y : Sub M.diagram}

/-- If membership in the first member of the tower is decided near each parameter, so is
membership in each member. -/
theorem isLocalInParameter_stageTower (hY : M.trimming.IsLocalInParameter Y) :
    ∀ j, M.trimming.IsLocalInParameter (stageTower Y j) := by
  intro j
  induction j with
  | zero => exact @hY
  | succ j ih =>
    rcases lt_or_ge j N with hj | hj
    · rw [stageTower_succ hj]
      exact fun _ h ↦ Local.IsLocallyMarked.of_locally h
    · rw [show stageTower Y (j + 1) = stageTower Y j from dif_neg (not_lt.2 hj)]
      exact @ih

/-- A hereditary subdiagram lies in the members of the tower over its base. -/
theorem le_stageTower_smallBase (hY : IsHereditary Y 0) (j : ℕ) (hj : j ≤ N) :
    Y ≤ stageTower (smallBase Y) j :=
  fun _ _ _ h ↦ le_stageTower (isHereditary_smallBase hY) j hj _ (le_smallBase hY _ h)

/-- **Excision up to the tower.** A hereditary subdiagram includes locally in the members of the
tower of stages over the families lying in it near each parameter. -/
theorem isLocal_le_stageTower_smallBase (hY : IsHereditary Y 0) (j : ℕ) (hj : j ≤ N) :
    IsLocal (Sub.homOfLE (le_stageTower_smallBase hY j hj)) := by
  have h := (isLocal_le_smallBase hY).comp
    (isLocal_le_stageTower (isHereditary_smallBase hY) j hj)
  rw [Sub.homOfLE_comp] at h
  exact h

end TangleGeneral.Excision.CutModel

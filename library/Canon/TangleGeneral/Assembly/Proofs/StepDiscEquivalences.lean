import Canon.TangleGeneral.Higher.Proofs.Cap.Turns.Frames
import Canon.TangleGeneral.Labels.Proofs.PlaneSides.Tracks
import Canon.TangleGeneral.Slices.Proofs.LabelCover
import Canon.TangleGeneral.Slices.Proofs.LastShrink
import Canon.TangleGeneral.Slices.Proofs.Setting

/-!
# The labels of slices and the frames of caps as starts of paths of planes

The labels of slices are the paths to the base plane that start at planes orthogonal to the last
time, and the turns of caps those that start at planes containing it.  So the latter, and with
them the paths of frames of caps, are up to homotopy the paths that start at planes of height at
least one half.

## Main definitions

* `TangleGeneral.Slices.labelStartsHomeo r e n`: labels of slices as flat starts.
* `TangleGeneral.Higher.capTurnStartsHomeo k n`: turns of caps as upright starts.
* `TangleGeneral.Higher.capFramesHighEquiv k n`: frames of caps as high starts.
-/

open HigherTangle

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral

namespace Slices

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {d : ℕ}
  {ι : F →ₗᵢ[ℝ] E} {u : E} {B : RealGrassmannian d E}

/-- Paths from a flat plane to `B`, as paths to `B` with a flat start. -/
def pathsFromToHomeo :
    ↥(pathsFromTo u B) ≃ₜ PathsTo.StartsAt B (PlaneSides.flat (d := d) u) where
  toFun γ := ⟨⟨γ.1, γ.2.2⟩, γ.2.1⟩
  invFun γ := ⟨γ.1.1, γ.2, γ.1.2⟩
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

variable (r e n : ℕ)

/-- **Labels of slices are the flat starts** of paths to the base plane. -/
def labelStartsHomeo : SlicedLabel r e n ≃ₜ
    PathsTo.StartsAt (basePoint r e (n + 1)) (PlaneSides.flat (lastVec r (e + n))) :=
  (labelPathsHomeo (range_inclTime r (e + n)) (norm_lastVec r (e + n))).trans pathsFromToHomeo

end Slices

namespace Higher

variable {k n : ℕ}

/-- The vertical vector is the last basis vector. -/
theorem verticalVector_eq_lastVec : verticalVector k n = Slices.lastVec 0 (k + n) := by
  ext (i | i)
  · exact i.elim0
  · simp [verticalVector, lastUnit, Slices.lastVec, Pi.single_apply]

/-- A plane contains the vertical vector exactly when it is upright for the last time. -/
theorem verticalVector_mem_iff (P : Continuous.Plane k (n + 1)) :
    verticalVector k n ∈ P.toSubmodule ↔
      P ∈ PlaneSides.upright (Slices.lastVec 0 (k + n)) := by
  rw [verticalVector_eq_lastVec]
  obtain ⟨K, hK, hP⟩ := isStarProjection_iff_eq_starProjection.1 P.2.1
  show Slices.lastVec 0 (k + n) ∈ P.1.range ↔ P.1 (Slices.lastVec 0 (k + n)) = _
  rw [hP, Submodule.range_starProjection, Submodule.starProjection_eq_self_iff]

variable (k n) in
/-- **Turns of caps are the upright starts** of paths to the base plane. -/
def capTurnStartsHomeo : CapTurn k n ≃ₜ
    PathsTo.StartsAt (basePoint 0 k (n + 1)) (PlaneSides.upright (Slices.lastVec 0 (k + n))) where
  toFun γ := ⟨⟨γ.1, γ.2.2⟩, (verticalVector_mem_iff _).1 γ.2.1⟩
  invFun γ := ⟨γ.1.1, (verticalVector_mem_iff _).2 γ.2, γ.1.2⟩
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

variable (k n) in
/-- **Frames of caps are the high starts**, up to homotopy, by their planes. -/
def capFramesHighEquiv : ContinuousMap.HomotopyEquiv (CapFrames k n)
    (PathsTo.StartsAt (basePoint 0 k (n + 1)) (PlaneSides.high (Slices.lastVec 0 (k + n)))) :=
  (CapFrames.planeEquiv.trans (capTurnStartsHomeo k n).toHomotopyEquiv).trans
    (PlaneSides.raisingEquiv (Slices.norm_lastVec 0 (k + n)) _)

end Higher

end TangleGeneral

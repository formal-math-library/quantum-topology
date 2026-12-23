import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.DualIn
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightStage

/-!
# Walls in after a straight move

At the top axis the plane of a birth is that of a straight frame, with no move of framings before
it.  So after a deformation which ends at the graphs of straight frames at the time zero follow the
straight move and the walls coming in, over the graphs held at its end, and both stay reached.

## Main results

* `TangleGeneral.Higher.SimplexData.Stage.IsReached.straightWallsIn`: **walls in after a straight
  move.**
-/

open CategoryTheory Opposite HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Labels (pathStart Labelled)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n i : ℕ} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet)} {ax : Fin (k + n)} {ι : Type} [Fintype ι]
  {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {f₀ last : S.Stage}

/-- **Walls in after a straight move**: from the graphs of straight frames at the time zero through
the move, and the moving intervals from those of the frames. -/
theorem SimplexData.Stage.IsReached.straightWallsIn (C : FrameChoice S ax R)
    (hreach : SimplexData.Stage.IsReached f₀ last)
    (hzero : ∀ {L} (D : S.Data L),
      S.toSimplex (last.deform (fun _ ↦ 1) D) = C.toGraphChoice.graph (fun _ ↦ 0) D)
    (M : IntervalMove C.toGraphChoice.heldEnd)
    (hfrom : ∀ {L} (D : S.Data L), M.intervals (fun _ ↦ 0) D = C.intervals D) :
    SimplexData.Stage.IsReached f₀ M.toGraphChoice.stage :=
  (hreach.step (g := C.straightStage)
    fun _ D ↦ (hzero D).trans (C.toGraphChoice.toSimplex_stage _ D).symm).step
      fun _ D ↦ M.toSimplex_heldEnd_zero D (hfrom D)

end TangleGeneral.Higher

end

import Canon.TangleGeneral.Higher.Proofs.Birth.NewReach
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.OutStage

/-!
# The straight part of the new leg

A reached deformation which ends where the intervals of straight graphs start to move out stays
reached through the move of the intervals and the straight move over the moved intervals.

## Main results

* `TangleGeneral.Higher.SimplexData.Stage.IsReached.straightMove`: through the straight move.
-/

open CategoryTheory Opposite HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n i : ℕ} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  {ι : Type} [Fintype ι] {S : SimplexData (Z : SSet)} {ax : Fin (k + n)}
  {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {f₀ last : S.Stage}

/-- **A reached deformation stays reached through walls out and the straight move**, when it
ends where the intervals start to move and they end at those of the frames. -/
theorem SimplexData.Stage.IsReached.straightMove
    (hreach : SimplexData.Stage.IsReached f₀ last) (C : FrameChoice S ax R)
    (M : IntervalMove C.toGraphChoice)
    (hjoin : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L),
      S.toSimplex (last.deform (fun _ ↦ 1) D) =
        S.toSimplex (M.toGraphChoice.stage.deform (fun _ ↦ 0) D))
    (hI : ∀ {L} (D : S.Data L), M.intervals (fun _ ↦ 1) D = C.intervals D) :
    SimplexData.Stage.IsReached f₀ C.straightStage :=
  (hreach.step hjoin).step fun _ D ↦
    (M.toSimplex_stage_one D (hI D)).trans (C.toGraphChoice.toSimplex_stage _ D).symm

end TangleGeneral.Higher

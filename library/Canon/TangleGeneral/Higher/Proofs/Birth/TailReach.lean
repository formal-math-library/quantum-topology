import Canon.TangleGeneral.Higher.Proofs.Birth.NewReach
import Canon.TangleGeneral.Higher.Proofs.Birth.RelabelStage
import Canon.TangleGeneral.Higher.Proofs.Birth.ReleaseStage

/-!
# Release, relabelling and waiting

A reached deformation through graphs stays reached through the release of its values, the moving
of its labels to those of models and the waiting of the turns.

## Main results

* `TangleGeneral.Higher.SimplexData.Stage.IsReached.release`: through the release.
* `TangleGeneral.Higher.SimplexData.Stage.IsReached.relabelWait`: through relabelling and waiting.
* `TangleGeneral.Higher.SimplexData.Stage.IsReached.releaseWait`: **through all three.**
-/

open CategoryTheory Opposite HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet)} {r : Fin (k + n)}

variable {f₀ : S.Stage}

/-- **The release of the values keeps reached deformations.** -/
theorem SimplexData.Stage.IsReached.release (C : GraphChoice S r)
    (hreach : SimplexData.Stage.IsReached f₀ C.stage)
    (hrelease : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      planeGraphLabelled (C.isPlaneField _ D) (C.contDiff_centre _ D) (C.contDiff_height _ D)
        (C.placed _ D) C.action (C.releasedShare w D) (C.source (fun _ ↦ 1) D)
        (sectionPoints _ (C.point D) (C.point_mem (fun _ ↦ 1) D))
        (fun q ↦ C.isSource (fun _ ↦ 1) D q.1.2) ∈ Z.obj L) :
    SimplexData.Stage.IsReached f₀ (C.releaseChoice hrelease).stage :=
  hreach.step fun _ D ↦ (C.toSimplex_stage _ D).trans (C.releaseStage_zero hrelease D).symm

/-- **So do relabelling and waiting**, when the values stay at the end. -/
theorem SimplexData.Stage.IsReached.relabelWait (C : GraphChoice S r)
    (hreach : SimplexData.Stage.IsReached f₀ C.stage)
    (hshare : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len), C.share (fun _ ↦ 1) D s = 1)
    (hmem : C.RelabelMem) :
    SimplexData.Stage.IsReached f₀ (C.waitStage hmem) :=
  (hreach.step fun _ D ↦ (C.toSimplex_stage _ D).trans
    (C.relabelStage_zero hmem D (hshare D)).symm).step fun _ D ↦
      C.relabelStage_one hmem D

/-- **Releasing, relabelling and waiting**: the values released stay at the end. -/
theorem SimplexData.Stage.IsReached.releaseWait (C : GraphChoice S r)
    (hreach : SimplexData.Stage.IsReached f₀ C.stage)
    (hrelease : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      planeGraphLabelled (C.isPlaneField _ D) (C.contDiff_centre _ D) (C.contDiff_height _ D)
        (C.placed _ D) C.action (C.releasedShare w D) (C.source (fun _ ↦ 1) D)
        (sectionPoints _ (C.point D) (C.point_mem (fun _ ↦ 1) D))
        (fun q ↦ C.isSource (fun _ ↦ 1) D q.1.2) ∈ Z.obj L)
    (hmem : (C.releaseChoice hrelease).RelabelMem) :
    SimplexData.Stage.IsReached f₀ ((C.releaseChoice hrelease).waitStage hmem) :=
  (hreach.release C hrelease).relabelWait _ (fun D s ↦ C.share_releaseChoice_one hrelease D s)
    hmem

end TangleGeneral.Higher

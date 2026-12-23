import Canon.TangleGeneral.Assembly.Proofs.StepBandTimed
import Canon.TangleGeneral.Glued.Proofs.DiagonalMembers
import Canon.TangleGeneral.Higher.Proofs.Cap.BoundaryStraightening

/-!
# The boundaries of caps in the band with intervals

Over a family of frames a face of a cap gives a member of the band with intervals of the last
time: its middle level, labelled along the boundary spheres, with its own intervals.  These are
natural, so they give the members of the boundary of the cell at all families of frames, and the
bottom of the filtration receives them as the straightened boundary of the caps.

## Main definitions

* `TangleGeneral.Higher.capBoundaryMembers`: the members.

## Main results

* `TangleGeneral.Higher.capBoundaryMembers_receive`: they are received as the straight boundary.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Glued
open TangleGeneral.Generation (cellBoundaryWith)
open TangleGeneral.Slices (labelPlane absorbPath inclTime straightLevel_one)
open TangleGeneral.DimensionOne (suspTimed)
open TangleGeneral.Labels (LabelledSimplex pathMap)
open TangleGeneral.Local (prism)
open scoped unitInterval

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  (z : ((representableBoundary.{0} (cellIndex (k + n + 1) (k + n + 1)) :
    Local.Diagram (k + (n + 1))).obj K).obj L)
  (x : (smoothFrameSet k n : SSet.{0}).obj L)

/-- A simplex of the boundary with a family of frames. -/
abbrev boundaryAt : ((cellBoundaryWith (k + n) (smoothFrameSet k n : SSet.{0})).obj K).obj L :=
  (z, x)

/-- **The member of a face in the band**: its middle level with its intervals of the last time. -/
def capBandMember :
    (((timedBandLabels (k := k) (n := n) (smoothFrameSet k n).ι capBandPlanes).obj
      (element x)).obj K).obj L :=
  (capProduct x (isRegular_boundaryFace (k := k) (n := n) (boundaryAt z x))
    (exists_boundarySelection (k := k) (n := n) (boundaryAt z x)),
    (boundaryFace (k := k) (n := n) (boundaryAt z x)).I (Fin.last (k + n)))

/-- It commutes with maps of parameters. -/
theorem capBandMember_map {L' : SimplexCategoryᵒᵖ} (a : L ⟶ L') :
    (((timedBandLabels (k := k) (n := n) (smoothFrameSet k n).ι capBandPlanes).obj
        (element x)).obj K).map a (capBandMember z x) =
      (((timedBandLabels (k := k) (n := n) (smoothFrameSet k n).ι capBandPlanes).map
        (elementMap a rfl)).app K).app L'
          (capBandMember (((representableBoundary.{0} (cellIndex (k + n + 1) (k + n + 1)) :
            Local.Diagram (k + (n + 1))).obj K).map a z)
              ((smoothFrameSet k n : SSet.{0}).map a x)) :=
  Prod.ext (capProduct_spatial (isRegular_boundaryFace (k := k) (n := n) (boundaryAt z x))
    (exists_boundarySelection (k := k) (n := n) (boundaryAt z x)) a _).symm rfl

/-- It commutes with selections of intervals. -/
theorem capBandMember_reindex {K' : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} (g : K ⟶ K') :
    (((timedBandLabels (k := k) (n := n) (smoothFrameSet k n).ι capBandPlanes).obj
        (element x)).map g).app L (capBandMember z x) =
      capBandMember (((representableBoundary.{0} (cellIndex (k + n + 1) (k + n + 1)) :
        Local.Diagram (k + (n + 1))).map g).app L z) x :=
  Prod.ext (capProduct_reindex (isRegular_boundaryFace (k := k) (n := n) (boundaryAt z x))
    (exists_boundarySelection (k := k) (n := n) (boundaryAt z x))
    (fun i ↦ (g.unop i).toOrderHom) _ _) rfl

variable (k n) in
/-- **The members of the boundaries of caps in the band with intervals.** -/
def capBoundaryMembers :
    elementDegree (smoothFrameSet k n : SSet.{0}) ⋙
        prism (representableBoundary.{0} (cellIndex (k + n + 1) (k + n + 1)) :
          Local.Diagram (k + (n + 1))) ⟶
      timedBandLabels (k := k) (n := n) (smoothFrameSet k n).ι capBandPlanes :=
  diagonalMembers _ (fun _ _ z x ↦ capBandMember z x)
    (fun _ _ _ a z x ↦ capBandMember_map z x a) fun g _ z x ↦ capBandMember_reindex z x g

/-- The slices receive the member as the last stage of straightening. -/
theorem capBandMember_susp :
    (((suspTimed k n).app K).app L
      (LabelledSimplex.move (a' := labelPlane 0 k n)
          (((absorbPath (inclTime 0 (k + n)) (basePoint 0 k (n + 1))).comp
            (pathMap (π := capPlanesAlong x) (π' := labelPlane 0 k n)
              (capBandLabel.comp (capBandMap x)) fun _ ↦ rfl)).comp ContinuousMap.snd)
          (fun _ _ ↦ Slices.slicedPlane_absorbPath _ _ _)
          (ContinuousMap.const _ (0 : I)) (capBandMember z x).1, (capBandMember z x).2)).1 =
      boundaryStage (k := k) (n := n) (boundaryAt z x) (fun _ ↦ 1) := by
  refine Eq.trans ?_ (straightLevel_one (boundaryFace (k := k) (n := n) (boundaryAt z x))
    (isRegular_boundaryFace (k := k) (n := n) (boundaryAt z x))).symm
  exact congrArg (fun τ ↦ Slices.suspLabelledSimplex (K := fun i ↦ (K.unop i).len)
    (Slices.labelPath (inclTime 0 (k + n)) (basePoint 0 k (n + 1))) Slices.labelPath_start
      Slices.labelPath_end τ ((boundaryFace (k := k) (n := n) (boundaryAt z x)).I
        (Fin.last (k + n))))
    (capProduct_receive x (isRegular_boundaryFace (k := k) (n := n) (boundaryAt z x))
      (exists_boundarySelection (k := k) (n := n) (boundaryAt z x)))

variable (v : Mark k n)

/-- **They are received as the straightened boundary of the caps.** -/
theorem capBoundaryMembers_receive (m : SimplexCategory)
    (s : (smoothFrameSet k n : SSet.{0}).obj (op m)) :
    (capBoundaryMembers k n).app (element s) ≫
        (timedBandReceive (k := k) (n := n) (smoothFrameSet k n).ι capBandPlanes v capBandLabel
          fun _ ↦ rfl).app (element s) =
      simplexOfParams (representableBoundary.{0} (cellIndex (k + n + 1) (k + n + 1)) :
          Local.Diagram (k + (n + 1))) s ≫
        (straightEnd k n ≫ regularToBottom v :
          cellBoundaryWith (k + n) (smoothFrameSet k n : SSet.{0}) ⟶
            (markedPart k n 0).toDiagram) := by
  refine diagonalMembers_receive _ _ _ _ _ _ (fun K L z x ↦ ?_) m s
  refine congrArg (((regularToBottom v).app K).app L) (Subtype.ext ?_)
  refine Eq.trans ?_ ((capBandMember_susp z x).trans
    (straightEnd_app (k := k) (n := n) (boundaryAt z x)).symm)
  exact congrArg (fun τ ↦ (((suspTimed k n).app K).app L (τ, (capBandMember z x).2)).1)
    (LabelledSimplex.ext_label rfl fun _ _ _ ↦ rfl)

end TangleGeneral.Higher

end

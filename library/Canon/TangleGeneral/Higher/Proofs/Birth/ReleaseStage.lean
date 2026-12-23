import Canon.Lemmas.TangleGeneral.StepTime
import Canon.TangleGeneral.Higher.Proofs.Birth.GraphStage
import Canon.TangleGeneral.Higher.Proofs.Birth.ShearFollowData

/-!
# The values of graphs released from the shears

At the end of a deformation through graphs whose values follow the shears from the source planes,
the graphs stay and the shares of the values move straight to one, where the values are those of
the source points.  On the way a mark is carried by the straight line from the shear to the
identity, which keeps all coordinates but the last time.

## Main definitions

* `TangleGeneral.Higher.GraphChoice.releasedShare`: the shares on the way.
* `TangleGeneral.Higher.GraphChoice.releaseChoice`: **the graphs with released values.**

## Main results

* `TangleGeneral.Higher.GraphChoice.releaseStage_zero`: it starts at the end of the graphs.
* `TangleGeneral.Higher.GraphChoice.share_releaseChoice_one`: its values stay at the end.
* `TangleGeneral.Higher.timesMatrix_shearPath_eq`: the matrix on the way.
-/

open CategoryTheory Simplicial Opposite Matrix HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Labels (LabelledSimplex pathStart points Labelled)
open scoped unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

/-- **The matrix of a shear on the way to the identity.** -/
theorem timesMatrix_shearPath_eq {k n : ℕ} {e f : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))}
    (P Q : Plane k n) (τ : I) :
    timesMatrix (shearPath e f P Q τ) =
      (τ : ℝ) • 1 + (1 - (τ : ℝ)) • timesMatrix (shearPath e f P Q 0) := by
  have h : shearPath e f P Q τ = (τ : ℝ) • 1 + (1 - (τ : ℝ)) • shearPath e f P Q 0 := by
    show graphShear e f (1 - P.1) (1 - Q.1) (1 - (τ : ℝ)) =
      (τ : ℝ) • 1 + (1 - (τ : ℝ)) • graphShear e f (1 - P.1) (1 - Q.1) (1 - ((0 : I) : ℝ))
    simp only [graphShear, Set.Icc.coe_zero, sub_zero, one_smul]
    module
  refine Matrix.ext fun i j ↦ ?_
  simp [h, timesMatrix, Matrix.one_apply]

namespace GraphChoice

variable {k n : ℕ} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet)} {r : Fin (k + n)} (C : GraphChoice S r) {L : SimplexCategoryᵒᵖ}

/-- The shares on the way: from those at the end of the graphs straight to one. -/
def releasedShare (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) :
    C(ExtSimplex L.unop.len, I) :=
  ⟨fun s ↦ σ (σ ⟨ExtSimplex.stepTime w s, stepTime_mem w s⟩ *
      σ (C.share (fun _ ↦ 1) D s)),
    unitInterval.continuous_symm.comp ((unitInterval.continuous_symm.comp
      ((isSmooth_stepTime w).continuous.subtype_mk _)).mul
        (unitInterval.continuous_symm.comp (C.share (fun _ ↦ 1) D).continuous))⟩

/-- They start at those of the graphs. -/
theorem releasedShare_zero (D : S.Data L) :
    C.releasedShare (fun _ ↦ 0) D = C.share (fun _ ↦ 1) D :=
  ContinuousMap.ext fun s ↦ Subtype.ext (by simp [releasedShare, ExtSimplex.stepTime_zero])

/-- They end at one. -/
theorem releasedShare_one (D : S.Data L) (s : ExtSimplex L.unop.len) :
    C.releasedShare (fun _ ↦ 1) D s = 1 :=
  Subtype.ext (by simp [releasedShare, ExtSimplex.stepTime_one])

/-- **The graphs at the end with released values**, when they stay in the part. -/
def releaseChoice
    (hmem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      planeGraphLabelled (C.isPlaneField _ D) (C.contDiff_centre _ D) (C.contDiff_height _ D)
        (C.placed _ D) C.action (C.releasedShare w D) (C.source (fun _ ↦ 1) D)
        (sectionPoints _ (C.point D) (C.point_mem (fun _ ↦ 1) D))
        (fun q ↦ C.isSource (fun _ ↦ 1) D q.1.2) ∈ Z.obj L) : GraphChoice S r where
  intervals _ D := C.intervals (fun _ ↦ 1) D
  centre _ D := C.centre (fun _ ↦ 1) D
  plane _ D := C.plane (fun _ ↦ 1) D
  height _ D := C.height (fun _ ↦ 1) D
  source _ D := C.source (fun _ ↦ 1) D
  point := C.point
  point_mem _ D := C.point_mem (fun _ ↦ 1) D
  isPlaneField _ D := C.isPlaneField _ D
  contDiff_centre _ D := C.contDiff_centre _ D
  contDiff_height _ D := C.contDiff_height _ D
  placed _ D := C.placed _ D
  action := C.action
  share := C.releasedShare
  isSource _ D := C.isSource _ D
  mem := hmem
  congr _ _ _ h := C.congr (fun _ ↦ 1) h
  natural f _ D := C.natural f (fun _ ↦ 1) D
  share_congr _ _ _ h := by
    refine ContinuousMap.ext fun _ ↦ ?_
    simp only [releasedShare, ContinuousMap.coe_mk]
    rw [C.share_congr (fun _ ↦ 1) h]
  share_natural f w D s := by
    refine Subtype.ext ?_
    have h := C.share_natural f (fun _ ↦ 1) D s
    simp only [Function.comp_def] at h
    simp [releasedShare, ExtSimplex.stepTime_map, Function.comp_def, h]

variable (hmem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
  planeGraphLabelled (C.isPlaneField _ D) (C.contDiff_centre _ D) (C.contDiff_height _ D)
    (C.placed _ D) C.action (C.releasedShare w D) (C.source (fun _ ↦ 1) D)
    (sectionPoints _ (C.point D) (C.point_mem (fun _ ↦ 1) D))
    (fun q ↦ C.isSource (fun _ ↦ 1) D q.1.2) ∈ Z.obj L)

/-- **The release starts at the end of the graphs.** -/
theorem releaseStage_zero (D : S.Data L) :
    S.toSimplex ((C.releaseChoice hmem).stage.deform (fun _ ↦ 0) D) = C.graph (fun _ ↦ 1) D := by
  refine ((C.releaseChoice hmem).toSimplex_stage _ D).trans (Subtype.ext ?_)
  exact planeGraphLabelled_congr (hU := fun q ↦ C.isSource (fun _ ↦ 1) D q.1.2)
    (hU' := fun q ↦ C.isSource (fun _ ↦ 1) D q.1.2) rfl rfl rfl (C.releasedShare_zero D)

/-- **At its end the values stay**, as relabelling asks. -/
theorem share_releaseChoice_one (D : S.Data L) (s : ExtSimplex L.unop.len) :
    (C.releaseChoice hmem).share (fun _ ↦ 1) D s = 1 :=
  C.releasedShare_one D s

end GraphChoice

end TangleGeneral.Higher

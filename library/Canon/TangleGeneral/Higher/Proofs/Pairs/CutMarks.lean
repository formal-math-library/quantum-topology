import Canon.TangleGeneral.Higher.Proofs.Members.MovingMarks
import Canon.TangleGeneral.Higher.Proofs.Pairs.CutBoundary
import Canon.TangleGeneral.Higher.Proofs.Pairs.CutCornerBirth
import Canon.TangleGeneral.Higher.Proofs.Pairs.SeamMember

/-!
# The caps with a middle cut with any mark

With any mark the caps with the middle cut lie in the first step, so along the straight path
between two marks they give a homotopy there: at each parameter their maps with the two marks lie
in one component.  So the corners over the caps with zero marks are those of births.

## Main results

* `TangleGeneral.Higher.π₀_mk_cutCorner_marks`: **the component does not see the mark.**
* `TangleGeneral.Higher.π₀_mk_cutCorner_eq_old`: **with any mark they are the corners of births.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Function HigherBord HigherTangle
open HigherCat (extSimplexTop)
open CobordismGeneral.Generation (cubeFaces cubeOld cubeRegion)
open CobordismLow.Local (pairCorner)
open TangleGeneral.Continuous (movingMark)
open TangleGeneral.Labels (LabelledSimplex)
open TangleGeneral.Local (Sub)
open TangleGeneral.Values (shape cubeShapeIso cornerInOld)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 2)} (v w : Mark k (n + 1))

/-- The marks along the straight path over the interval. -/
def segmentMarks : (Δ[1] : SSet.{0}) ⟶
    ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (n + 1)) where
  app L := TypeCat.ofHom fun θ ↦ (Mark.segment v w).comp (Labels.Labelled.param θ)
  naturality L L' f := by
    refine ConcreteCategory.hom_ext _ _ fun θ ↦ ContinuousMap.ext fun q ↦ ?_
    exact congrArg (fun x ↦ Mark.segment v w (Set.projIcc (0 : ℝ) 1 zero_le_one x))
      (ExtSimplex.affine_map f.unop.toOrderHom
        (fun j ↦ (((SSet.stdSimplex.objEquiv θ).toOrderHom j : ℕ) : ℝ)) q).symm

/-- At a constant parameter of the interval its time is that parameter. -/
theorem param_of_const {L : SimplexCategoryᵒᵖ} (θ : (Δ[1] : SSet.{0}).obj L) (c : Fin 2)
    (h : ∀ i, (SSet.stdSimplex.objEquiv θ).toOrderHom i = c) (q : ExtSimplex L.unop.len) :
    Labels.Labelled.param θ q = Set.projIcc (0 : ℝ) 1 zero_le_one ((c : ℕ) : ℝ) := by
  show Set.projIcc (0 : ℝ) 1 zero_le_one (ExtSimplex.affine _ q) = _
  simp [ExtSimplex.affine, h, ← Finset.sum_mul, q.2]

variable {S : SSet.{0}} (ι : S ⟶ (rowFrameSet k (n + 1) p : SSet.{0})) (s : S _⦋0⦌)

/-- The caps at one parameter with the marks along the path. -/
def cutMarkEdge : (shape (cubeFaces (k + n) pairCorner)).toDiagram ⋙
    tensorRight (Δ[1] : SSet.{0}) ⟶ (markedPart k (n + 1) 1).toDiagram :=
  Sub.lift (movingMark (k := k) (n := n + 2)
      (cutTang ((SSet.const s : (Δ[1] : SSet.{0}) ⟶ S) ≫ ι)) (segmentMarks v w))
    (markedPart k (n + 1) 1) fun z ↦
    Member.tangle_movingMark_mem_of_bases
      (M := (cutBowlFamily ((SSet.const s : (Δ[1] : SSet.{0}) ⟶ S) ≫ ι)).member z.2)
      (isPlacedOver_cutBowlFamily _ z.1 z.2) _ fun _ ↦
        ⟨_, ContinuousLinearMap.id ℝ _, isPlacedOver_cutBowlFamily _ z.1 z.2,
          surjective_id, fun _ ↦ rfl, cutBowl_constMark_mem _ _ z.2 _⟩

/-- **The component of the caps with the middle cut does not see the mark.** -/
theorem π₀_mk_cutCorner_marks :
    SSet.π₀.mk (mapSpace.ofHom (Local.insertAt _ s ≫ cutCorner ι v)) =
      SSet.π₀.mk (mapSpace.ofHom (Local.insertAt _ s ≫ cutCorner ι w)) := by
  refine Canon.mapSpace.π₀_mk_ofHom_of_homotopy (cutMarkEdge v w ι s) (fun K ↦ ?_) fun K ↦ ?_
  all_goals
    refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    refine LabelledSimplex.ext_label rfl fun q hq hq' ↦
      Subtype.ext (Prod.ext (Prod.ext rfl ?_) rfl)
  · show Mark.segment v w (Labels.Labelled.param ((SSet.ι₀.app L x).2 :
      (Δ[1] : SSet.{0}).obj L) q.2) = v
    rw [show Labels.Labelled.param ((SSet.ι₀.app L x).2 : (Δ[1] : SSet.{0}).obj L) q.2 = 0 from
      (param_of_const _ 0 (SSet.ι₀_app_snd_apply x) _).trans (by simp)]
    exact Mark.segment_zero v w
  · show Mark.segment v w (Labels.Labelled.param ((SSet.ι₁.app L x).2 :
      (Δ[1] : SSet.{0}).obj L) q.2) = w
    rw [show Labels.Labelled.param ((SSet.ι₁.app L x).2 : (Δ[1] : SSet.{0}).obj L) q.2 = 1 from
      (param_of_const _ 1 (SSet.ι₁_app_snd_apply x) _).trans (by simp)]
    exact Mark.segment_one v w

/-- **With any mark the caps with the middle cut are at each parameter the corners of births.** -/
theorem π₀_mk_cutCorner_eq_old {S : SSet.{0}}
    (ι : S ⟶ (rowFrameSet k (n + 1) (0 : Fin (n + 2)) : SSet.{0}))
    (hle : cubeOld (k + n) ≤ cubeRegion (k + n)) (hv : ReadsRows (0 : Fin (n + 2)) v) (s : S _⦋0⦌) :
    SSet.π₀.mk (mapSpace.ofHom (Local.insertAt _ s ≫
        Functor.whiskerRight (cubeShapeIso (k + n) pairCorner).hom (tensorRight S) ≫
          cutCorner ι w)) =
      SSet.π₀.mk (mapSpace.ofHom (cornerInOld (k + n) ≫ Local.insertAt _ s ≫
        birthOldCells ι hle (Nat.zero_le n) hv)) := by
  refine Eq.trans ?_ (π₀_mk_cutCorner v ι hle hv s)
  rw [← Category.assoc, ← Category.assoc, Local.whiskerRight_insertAt, Category.assoc,
    Category.assoc]
  exact Canon.mapSpace.π₀_mk_ofHom_comp_left _ (π₀_mk_cutCorner_marks w v ι s)

end TangleGeneral.Higher

end

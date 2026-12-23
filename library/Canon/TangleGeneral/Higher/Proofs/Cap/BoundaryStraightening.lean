import Canon.TangleGeneral.Assembly.Proofs.StepBottom
import Canon.TangleGeneral.Higher.Proofs.Cap.BoundaryProduct
import Canon.TangleGeneral.Higher.Proofs.Members.Centre
import Canon.TangleGeneral.Slices.Proofs.StraightenDiagram

/-!
# Straightening the boundary of the caps

The boundary of a cap has no critical points of the last time, so it straightens to the product
of its slice at the middle level, over its own intervals.  The nonempty faces all have their middle
at height two, so this commutes with faces, and by values at the vertices of the interval it is a
homotopy from the straightened boundary to the attaching map of the caps.

## Main definitions

* `TangleGeneral.Higher.straightBoundary k n`: the homotopy, in the tangles without critical
  points.
* `TangleGeneral.Higher.straightEnd k n`: the straightened boundary.

## Main results

* `TangleGeneral.Higher.straightEnd_app`: the straightened boundary is the last stage.
* `TangleGeneral.Higher.ι₁_straightBoundary`: the homotopy ends at the attaching map.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Generation (cellWith cellBoundaryWith cellBoundaryWithι attachingMap)
open TangleGeneral.Slices (IsRegular spanMiddle regularSub straightLevel KeepsMiddles straighten
  straightenEnd straightenEnd_app ι₁_straighten)
open TangleGeneral.Local (Sub)

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- **Selections keep the middle of a nonempty face.** -/
theorem spanMiddle_reindex_capFace {L : SimplexCategoryᵒᵖ}
    {x : (smoothFrameSet k n : SSet.{0}).obj L} {kk kk' : Fin (k + (n + 1)) → ℕ}
    {g : ∀ i : Fin (k + (n + 1)), Fin (kk i + 1) →o Fin (capLengths k n i + 1)}
    (hg : ∃ i, g i 0 = g i (Fin.last _))
    (h : ∀ i : Fin (k + (n + 1)), Fin (kk' i + 1) →o Fin (kk i + 1))
    (hM : (capFace x g).M.Nonempty) (s : ExtSimplex L.unop.len) :
    spanMiddle (((capFace x g).I (lastBox (k + n))).reindex (h (lastBox (k + n)))) s =
      spanMiddle ((capFace x g).I (lastBox (k + n))) s := by
  obtain ⟨p, hp⟩ := hM
  change ((standardIntervals (capLengths k n (Fin.last (k + n))) _).a (g (Fin.last (k + n)) _) s +
      (standardIntervals (capLengths k n (Fin.last (k + n))) _).b (g (Fin.last (k + n)) _) s) / 2 =
    ((standardIntervals (capLengths k n (Fin.last (k + n))) _).a (g (Fin.last (k + n)) _) s +
      (standardIntervals (capLengths k n (Fin.last (k + n))) _).b (g (Fin.last (k + n)) _) s) / 2
  simp only [standardIntervals, last_eq_one_of_mem hg hp]

variable {K : (Fin (k + n + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  (z : ((cellBoundaryWith (k + n) (smoothFrameSet k n : SSet.{0})).obj K).obj L)

/-- The selections of intervals of a simplex of the boundary. -/
abbrev boundarySelection (i : Fin (k + (n + 1))) :
    Fin ((K.unop i).len + 1) →o Fin (capLengths k n i + 1) :=
  (z.1.1.down i).toOrderHom

/-- In one direction one interval is selected. -/
theorem exists_boundarySelection :
    ∃ i, boundarySelection z i 0 = boundarySelection z i (Fin.last _) := by
  obtain ⟨i, hi⟩ := (mem_representableBoundaryPresheaf_iff _).1 z.1.2
  exact ⟨i, eq_of_not_surjective (i := i) _ hi⟩

/-- The cap over a simplex of the boundary. -/
abbrev boundaryFace : TangSimplex 0 k (n + 1) (fun i ↦ (K.unop i).len) L.unop.len :=
  capFace z.2 (boundarySelection z)

/-- It has no critical points. -/
theorem isRegular_boundaryFace : IsRegular (boundaryFace z).toPBordSimplex :=
  capTang_mem_regularSub
    (((cellBoundaryWithι (k + n) (smoothFrameSet k n : SSet.{0})).app K).app L z) z.1.2

/-- A stage of its straightening. -/
abbrev boundaryStage (c : Fin (L.unop.len + 1) → ℝ) :
    TangSimplex 0 k (n + 1) (fun i ↦ (K.unop i).len) L.unop.len :=
  straightLevel (boundaryFace z) (isRegular_boundaryFace z) c

variable (k n) in
/-- **The boundary of the caps in the tangles without critical points.** -/
def regularBoundary : cellBoundaryWith (k + n) (smoothFrameSet k n : SSet.{0}) ⟶
    (regularSub 0 k n).toDiagram :=
  Sub.lift (cellBoundaryWithι (k + n) (smoothFrameSet k n : SSet.{0}) ≫ capTang)
    (regularSub 0 k n) fun z ↦ isRegular_boundaryFace z

/-- **Selections keep their middles.** -/
theorem keepsMiddles_regularBoundary : KeepsMiddles (r := 0) (e := k) (n := n) (regularBoundary k n) := fun a z hM s ↦
  spanMiddle_reindex_capFace (exists_boundarySelection z) (fun i ↦ (a.unop i).toOrderHom) hM s

variable (k n) in
/-- **The straightening of the boundary of the caps**, by the values of the interval at the
vertices. -/
def straightBoundary :
    cellBoundaryWith (k + n) (smoothFrameSet k n : SSet.{0}) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      (regularSub 0 k n).toDiagram :=
  straighten (r := 0) (e := k) (n := n) (regularBoundary k n) keepsMiddles_regularBoundary

variable (k n) in
/-- **The straightened boundary of the caps.** -/
def straightEnd : cellBoundaryWith (k + n) (smoothFrameSet k n : SSet.{0}) ⟶
    (regularSub 0 k n).toDiagram :=
  straightenEnd (r := 0) (e := k) (n := n) (regularBoundary k n) keepsMiddles_regularBoundary

/-- Its values are the last stages. -/
theorem straightEnd_app :
    (((straightEnd k n).app K).app L z).1 =
      boundaryStage (k := k) (n := n) z (fun _ ↦ 1) :=
  straightenEnd_app (r := 0) (e := k) (n := n) (regularBoundary k n) keepsMiddles_regularBoundary z

variable (v : Mark k n)

variable (K) in
/-- **The straightening ends at the attaching map of the caps.** -/
theorem ι₁_straightBoundary :
    SSet.ι₁ ≫ (straightBoundary k n ≫ regularToBottom v).app K =
      (attachingMap (capMap v) fun z ↦ capMap_mem_zero_iff v z :
        cellBoundaryWith (k + n) (smoothFrameSet k n : SSet.{0}) ⟶
          (markedPart k n 0).toDiagram).app K := by
  refine (congrArg (· ≫ (regularToBottom v).app K)
    (ι₁_straighten (r := 0) (e := k) (n := n) (regularBoundary k n) K keepsMiddles_regularBoundary)).trans ?_
  exact SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext rfl

end TangleGeneral.Higher

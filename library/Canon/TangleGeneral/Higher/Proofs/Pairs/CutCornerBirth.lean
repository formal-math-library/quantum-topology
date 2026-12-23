import Canon.TangleGeneral.Higher.Proofs.Pairs.CutBoundary
import Canon.TangleGeneral.Higher.Proofs.Pairs.CutCornerSlide
import Canon.TangleGeneral.Higher.Proofs.Pairs.OldCells
import Canon.TangleGeneral.Values.Proofs.Pointed.CornerGlue

/-!
# The caps with a middle cut are the corners of births

At one parameter the corner of the configuration of a birth of index zero and the cap with the
middle cut over the same plane are the ends of the moving member.  So as maps out of the cube over
the corner into the first step they lie in one component.

## Main definitions

* `TangleGeneral.Higher.cutEdge`: the moving members on the faces of the corner along the edge.

## Main results

* `TangleGeneral.Higher.π₀_mk_cutCorner`: **the corners of births are the caps with the middle
  cut.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Function HigherBord HigherTangle
open HigherCat hiding cellIndex
open CobordismGeneral.Generation (cubePairIndex cubeFaces cubeFaces_mono cubeOld cubeRegion)
open CobordismLow.Local (pairCorner)
open TangleGeneral.Continuous (constMark markedTangles)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Values (labelledFace shape shapeMap cubeShapeIso cornerInOld
  cubeFaces_pairOld_le)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

namespace Member

variable {M : Member k (n + 1) 0}

/-- **At the start the moving member is the birth.** -/
theorem sameOn_cutDeformation_start
    (hM : M.IsFlatBirth (0 : Fin (n + 2)) (pairAxisProfile true fun _ ↦ 0)) :
    ((M.cutDeformation).spatial fun _ : Fin 1 ↦ (0 : Fin 2)).SameOn M where
  dir s := by rw [Higher.extSimplex_zero_val s]; rfl
  along s := by rw [Higher.extSimplex_zero_val s]; rfl
  height τ s := by
    rw [hM.height_eq τ s]
    show cupHeight (M.dir (Pi.single 0 1) τ,
      bendWeight (ExtSimplex.map (fun _ : Fin 1 ↦ (0 : Fin 2)) s).1) = _
    rw [Values.map_const_eq_vertex, show bendWeight (ExtSimplex.vertex (0 : Fin 2)).1 = 0 by
      simp [bendWeight, ExtSimplex.vertex, Real.smoothTransition.zero_of_nonpos],
      Higher.extSimplex_zero_val s]
    exact cupHeight_zero _ _
  turn := by
    funext q
    exact congrArg (fun s : ExtSimplex 0 ↦ M.turn (s, q.2))
      (Subtype.ext (Higher.extSimplex_zero_val q.1).symm)

/-- **At the end it is the bowl.** -/
theorem sameOn_cutDeformation_finish {M' : Member k (n + 1) 0}
    (hheight : ∀ τ (s : ExtSimplex 0), M'.height (τ, s.1) = 4 * ∑ r, M.dir s.1 τ r ^ 2)
    (hdir : ∀ s : ExtSimplex 0, M'.dir s.1 = M.dir s.1)
    (halong : ∀ s : ExtSimplex 0, M'.along s.1 = M.along s.1) (hturn : M'.turn = M.turn) :
    ((M.cutDeformation).spatial fun _ : Fin 1 ↦ (1 : Fin 2)).SameOn M' where
  dir s := by rw [hdir, Higher.extSimplex_zero_val s]; rfl
  along s := by rw [halong, Higher.extSimplex_zero_val s]; rfl
  height τ s := by
    rw [hheight τ s]
    show cupHeight (M.dir (Pi.single 0 1) τ,
      bendWeight (ExtSimplex.map (fun _ : Fin 1 ↦ (1 : Fin 2)) s).1) = _
    rw [Values.map_const_eq_vertex, show bendWeight (ExtSimplex.vertex (1 : Fin 2)).1 = 1 by
      simp [bendWeight, ExtSimplex.vertex, Real.smoothTransition.one_of_one_le],
      Higher.extSimplex_zero_val s]
    exact cupHeight_one _
  turn := by
    funext q
    rw [hturn]
    exact congrArg (fun s : ExtSimplex 0 ↦ M.turn (s, q.2))
      (Subtype.ext (Higher.extSimplex_zero_val q.1).symm)

end Member

variable {M : Member k (n + 1) 0}
  (hax : HasRowAxes (0 : Fin (n + 2)) (M.dir (Pi.single 0 1))) (v : Mark k (n + 1))

/-- The moving member on a face of the corner, as a marked tangle. -/
def cutEdgeFace {K : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ}
    (g : (shape (cubeFaces (k + n) pairCorner)).toDiagram.obj K |>.obj (op ⦋1⦌)) :
    ((markedPart k (n + 1) 1).toDiagram.obj K) _⦋1⦌ :=
  ⟨((constMark k (n + 2) v).app K).app (op ⦋1⦌)
      ((M.cutDeformation).sheet.tangle (Member.isPlaced_cutDeformation hax (g := g.1.unop) g.2)),
    Member.cutDeformation_mem hax (g := g.1.unop) g.2 v⟩

/-- **The moving members on the corner along the edge.** -/
def cutEdge :
    (shape (cubeFaces (k + n) pairCorner)).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      (markedPart k (n + 1) 1).toDiagram where
  app K :=
    { app := fun L ↦ ↾fun z ↦ ((markedPart k (n + 1) 1).toDiagram.obj K).map
        (SSet.stdSimplex.objEquiv z.2).op (cutEdgeFace hax v ⟨z.1.1, z.1.2⟩)
      naturality := fun L L' θ ↦ by
        ext z
        exact ConcreteCategory.congr_hom
          (((markedPart k (n + 1) 1).toDiagram.obj K).map_comp
            (SSet.stdSimplex.objEquiv z.2).op θ) (cutEdgeFace hax v ⟨z.1.1, z.1.2⟩) }
  naturality K K' u := by
    ext L z
    let h' := (((shape (cubeFaces (k + n) pairCorner)).toDiagram.map u).app L z.1).2
    let φ := (SSet.stdSimplex.objEquiv z.2).op
    show ((markedPart k (n + 1) 1).toDiagram.obj K').map φ
        (cutEdgeFace hax v ⟨z.1.1 ≫ u, h'⟩) =
      ((markedPart k (n + 1) 1).toDiagram.map u).app L
        (((markedPart k (n + 1) 1).toDiagram.obj K).map φ (cutEdgeFace hax v ⟨z.1.1, z.1.2⟩))
    rw [NatTrans.naturality_apply]
    refine congrArg _ (Subtype.ext ?_)
    exact constMark_tangle_reindex (K := K) (K' := K') v u (l := op ⦋1⦌) (M.cutDeformation)
      (Member.isPlaced_cutDeformation hax (g := z.1.1.unop) z.1.2)
      (Member.isPlaced_cutDeformation hax (g := (z.1.1 ≫ u).unop) h') fun _ ↦ rfl

variable {S : SSet.{0}} (ι : S ⟶ (rowFrameSet k (n + 1) (0 : Fin (n + 2)) : SSet.{0}))
  (hle : cubeOld (k + n) ≤ cubeRegion (k + n)) (hv : ReadsRows (0 : Fin (n + 2)) v)

omit hax in
/-- The moving members of a member of a family of births. -/
abbrev birthCutEdge (s : S _⦋0⦌) :
    (shape (cubeFaces (k + n) pairCorner)).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      (markedPart k (n + 1) 1).toDiagram :=
  cutEdge (M := (pairFamily ι true).member s)
    ((isFlatBirth_pairFamily ι true s).hasRowAxes ⟨Pi.single 0 1, by simp⟩) v

/-- An end of the edge is read on the vertices. -/
theorem insertAt_cutEdge (b : Fin 2) {F : (shape (cubeFaces (k + n) pairCorner)).toDiagram ⟶
      (markedPart k (n + 1) 1).toDiagram}
    (hF : ∀ (K : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ)
      (g : ((shape (cubeFaces (k + n) pairCorner)).toDiagram.obj K).obj (op ⦋0⦌)),
      (((markedPart k (n + 1) 1).toDiagram.obj K).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ b).op
        (cutEdgeFace hax v ⟨g.1, g.2⟩)).1 = ((F.app K).app (op ⦋0⦌) g).1) :
    Local.insertAt _ (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ b) :
      (Δ[1] : SSet.{0}) _⦋0⦌) ≫ cutEdge hax v = F := by
  refine NatTrans.ext (funext fun K ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _
    fun g ↦ ?_)
  let c : L.unop ⟶ ⦋0⦌ := SimplexCategory.const L.unop ⦋0⦌ 0
  show ((markedPart k (n + 1) 1).toDiagram.obj K).map
      (c ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ b).op (cutEdgeFace hax v ⟨g.1, g.2⟩) = _
  rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  refine (congrArg (((markedPart k (n + 1) 1).toDiagram.obj K).map c.op)
    (Subtype.ext (hF K ⟨g.1, g.2⟩))).trans ?_
  exact (NatTrans.naturality_apply (F.app K) c.op _).symm

omit hax in
/-- **At the start of the edge is the corner of the birth.** -/
theorem insertAt_birthCutEdge_start (s : S _⦋0⦌) :
    Local.insertAt _ (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :
        (Δ[1] : SSet.{0}) _⦋0⦌) ≫ birthCutEdge v ι s =
      shapeMap ((cubeFaces_mono (k + n) CobordismLow.Local.pairCorner_le_old).trans
          (cubeFaces_pairOld_le (k + n))) ≫
        Local.insertAt _ s ≫ birthOldCells ι hle (Nat.zero_le n) hv := by
  refine insertAt_cutEdge _ v 0 fun K g ↦ ?_
  let g' : ((shape (cubeOld (k + n))).toDiagram.obj K).obj (op ⦋0⦌) :=
    ⟨g.1, ((cubeFaces_mono (k + n) CobordismLow.Local.pairCorner_le_old).trans
      (cubeFaces_pairOld_le (k + n))) g.2⟩
  refine (constMark_tangle_map v (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
    (Member.sameOn_cutDeformation_start (isFlatBirth_pairFamily ι true s))
    (Member.isPlaced_cutDeformation
      ((isFlatBirth_pairFamily ι true s).hasRowAxes ⟨Pi.single 0 1, by simp⟩) (g := g.1.unop) g.2)
    (isPlacedOver_pairFamily ι ⟨g.1, hle g'.2⟩ s) fun i ↦ cutMotion_start g.1.unop i).trans ?_
  show _ = (((birthOldCells ι hle (Nat.zero_le n) hv).app K).app (op ⦋0⦌)
    (g', S.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op s)).1
  rw [Values.map_const_self]
  rfl

omit hax in
/-- **At the end of the edge is the cap with the middle cut.** -/
theorem insertAt_birthCutEdge_finish (s : S _⦋0⦌) :
    Local.insertAt _ (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) :
        (Δ[1] : SSet.{0}) _⦋0⦌) ≫ birthCutEdge v ι s =
      Local.insertAt _ s ≫ cutCorner ι v := by
  refine insertAt_cutEdge _ v 1 fun K g ↦ ?_
  refine (constMark_tangle_map v (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
    (Member.sameOn_cutDeformation_finish (M := (pairFamily ι true).member s)
      (M' := (cutBowlFamily ι).member s) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl)
    (Member.isPlaced_cutDeformation
      ((isFlatBirth_pairFamily ι true s).hasRowAxes ⟨Pi.single 0 1, by simp⟩) (g := g.1.unop) g.2)
    (isPlacedOver_cutBowlFamily ι ⟨g.1, g.2⟩ s) fun i ↦ cutMotion_finish g.1.unop i).trans ?_
  show _ = (((cutCorner ι v).app K).app (op ⦋0⦌)
    (g, S.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op s)).1
  rw [Values.map_const_self]
  rfl

omit hax in
/-- **The caps with the middle cut are the corners of births**, at each parameter. -/
theorem π₀_mk_cutCorner (s : S _⦋0⦌) :
    SSet.π₀.mk (mapSpace.ofHom (Local.insertAt _ s ≫
        Functor.whiskerRight (cubeShapeIso (k + n) pairCorner).hom (tensorRight S) ≫
          cutCorner ι v)) =
      SSet.π₀.mk (mapSpace.ofHom (cornerInOld (k + n) ≫ Local.insertAt _ s ≫
        birthOldCells ι hle (Nat.zero_le n) hv)) := by
  let e := (cubeShapeIso (k + n) pairCorner).hom
  let G := birthCutEdge v ι s
  have hT : SSet.π₀.mk (mapSpace.ofHom (Local.insertAt _ (SSet.stdSimplex.objEquiv.symm
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) : (Δ[1] : SSet.{0}) _⦋0⦌) ≫ G)) =
      SSet.π₀.mk (mapSpace.ofHom (Local.insertAt _ (SSet.stdSimplex.objEquiv.symm
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) : (Δ[1] : SSet.{0}) _⦋0⦌) ≫ G)) := by
    refine Canon.mapSpace.π₀_mk_ofHom_of_homotopy G (fun J ↦ ?_) fun J ↦ ?_
    all_goals
      refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
      refine congrArg (fun y ↦ (G.app J).app L y) (Prod.ext rfl ?_)
      refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun q ↦ ?_)))
      first
        | exact SSet.ι₀_app_snd_apply x q
        | exact SSet.ι₁_app_snd_apply x q
  rw [insertAt_birthCutEdge_start v ι hle hv s, insertAt_birthCutEdge_finish v ι s] at hT
  have h' := congrArg (SSet.mapπ₀ (mapSpace.precomp e (markedPart k (n + 1) 1).toDiagram)) hT.symm
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, Canon.mapSpace.precomp_ofHom] at h'
  refine Eq.trans ?_ (h'.trans ((congrArg SSet.π₀.mk (Canon.mapSpace.precomp_ofHom _ _)).trans ?_))
  · rw [← Category.assoc, Local.whiskerRight_insertAt, Category.assoc]
  · simp only [e, cornerInOld, Category.assoc]
    rfl

end TangleGeneral.Higher

end

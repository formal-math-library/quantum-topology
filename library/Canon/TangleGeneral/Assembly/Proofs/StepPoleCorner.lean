import Canon.TangleGeneral.Assembly.Proofs.StepCapFibre
import Canon.TangleGeneral.Assembly.Proofs.StepCornerLifts

/-!
# The corner read at a pole

A configuration with a constant path and a cap is read as the corner glued from its boundary of
the corner and this cap, and such a glued corner always exists.  When the boundaries of
configurations at a pole are joined to those of caps of the based plane over a homotopy of their
boundaries of the cell, a cap carried along this homotopy gives a corner in the component of the
glued one.

## Main results

* `TangleGeneral.Values.cellCorner_cornerCell`: a filler is the cell of its corner.
* `TangleGeneral.Values.π₀_mk_reading_constPathCaps`: readings at constant paths are glued.
* `TangleGeneral.Values.π₀_mk_gluedCorner_eq_cellCorner`: **the corner glued at a pole is the
  carried cap in its corner.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open CobordismLow.Local (pairCorner cornerBoundary cornerBoundary_le)
open CobordismGeneral.Values (track δ_one_track δ_zero_track)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable {j : ℕ} {X : Local.Diagram (j + 2)} {x : NUpleSimplicialSpace.Obj X} {N : SSet.{0}}
  (gN : N ⟶ mapSpace (shape cornerBoundary).toDiagram (basedPlane j X x))
  (hgN : gN ≫ mapSpace.precomp (shapeMap (outerBase_le_left.trans
      (CobordismLow.Local.cornerLeft_le.trans CobordismLow.Local.cornerSides_le)))
        (basedPlane j X x) =
    SSet.const (constVertex (shape outerBase).toDiagram (basedPoint j X x)))

/-- The corner of a filler restricts to the boundaries on the cube over the boundary. -/
theorem cellCorner_cubeBoundary :
    cellCorner gN hgN ≫ basedEmb j X x _ ≫
        mapSpace.precomp ((cube j).map (shapeMap cornerBoundary_le)) X =
      pullback.fst _ _ ≫ gN ≫ basedEmb j X x _ := by
  rw [basedEmb_precomp, cellCorner, (isPullback_cornerSquare _).lift_fst_assoc, Category.assoc]

/-- **A filler is the cell of its corner.** -/
theorem cellCorner_cornerCell :
    cellCorner gN hgN ≫ basedEmb j X x _ ≫ mapSpace.precomp (cornerCell j) X =
      pullback.snd (cellBoundary gN hgN)
        (mapSpace.precomp (HigherCat.representableBoundaryι _) X) := by
  rw [cornerCell, Canon.mapSpace.precomp_comp, ← Category.assoc (basedEmb j X x _),
    basedEmb_precomp,
    cellCorner, Category.assoc, (isPullback_cornerSquare _).lift_snd_assoc, Category.assoc,
    ← Category.assoc (pullback.fst _ _) (basedEmb j X x _), ← cubeBasedIso_hom_fst, Category.assoc]
  exact (isPullback_squareToCell X x).lift_snd _ _ _

variable {Y : SSet.{0}}
  (β : Y ⟶ mapSpace (HigherCat.representableBoundary.{0} (HigherCat.cellIndex (j + 2) (j + 2))) X)
  (g : Y ⟶ mapSpace ((cube j).obj (shape cornerBoundary).toDiagram) X)
  (hg : g ≫ mapSpace.precomp ((cube j).map
      (faceTraceMap cornerBoundary squareFace squareFace_mem)) X =
    β ≫ mapSpace.precomp (sidesInBoundary j) X)

include hg in
/-- **A configuration with a constant path and a cap** is read as the corner glued from its boundary
of the corner and the cap. -/
theorem π₀_mk_reading_constPathCaps
    {r : pullback (Glued.pathEndValue β)
        (mapSpace.precomp (HigherCat.representableBoundaryι _) X) ⟶
      mapSpace (shape pairCorner).toDiagram (plane j X)}
    (hr : ∀ (e : (pullback (Glued.pathEndValue β)
          (mapSpace.precomp (HigherCat.representableBoundaryι _) X) : SSet.{0}) _⦋0⦌)
        (y : (pathSpace (mapSpace ((cube j).obj (shape cornerBoundary).toDiagram) X)) _⦋0⦌)
        (u : (mapSpace ((cube j).obj (shape pairCorner).toDiagram) X) _⦋0⦌),
        (Glued.pathLift (mapSpace.precomp ((cube j).map
            (faceTraceMap cornerBoundary squareFace squareFace_mem)) X)).app (op ⦋0⦌) y =
          (pullback.fst _ _ ≫ sidesStart β g hg).app (op ⦋0⦌) e →
        (mapSpace.precomp ((cube j).map (shapeMap cornerBoundary_le)) X).app (op ⦋0⦌) u =
          (pathSpace.ev _ 1).app (op ⦋0⦌) y →
        (mapSpace.precomp (cornerCell j) X).app (op ⦋0⦌) u = (pullback.snd (Glued.pathEndValue β)
          (mapSpace.precomp (HigherCat.representableBoundaryι _) X)).app (op ⦋0⦌) e →
        SSet.π₀.mk (r.app (op ⦋0⦌) e) = SSet.π₀.mk ((cubeMaps j _ X).hom.app (op ⦋0⦌) u))
    (z : (pullback β (mapSpace.precomp (HigherCat.representableBoundaryι _) X) : SSet.{0}) _⦋0⦌)
    (u : (mapSpace ((cube j).obj (shape pairCorner).toDiagram) X) _⦋0⦌)
    (hu : (mapSpace.precomp ((cube j).map (shapeMap cornerBoundary_le)) X).app (op ⦋0⦌) u =
      g.app _ ((pullback.fst β _).app _ z))
    (hu' : (mapSpace.precomp (cornerCell j) X).app (op ⦋0⦌) u = (pullback.snd β _).app _ z) :
    SSet.π₀.mk (r.app (op ⦋0⦌) ((Glued.constPathCaps β _).app (op ⦋0⦌) z)) =
      SSet.π₀.mk ((cubeMaps j _ X).hom.app (op ⦋0⦌) u) := by
  let κ := mapSpace.precomp
    (HigherCat.representableBoundaryι.{0} (HigherCat.cellIndex (j + 2) (j + 2))) X
  refine hr _ ((pathSpace.const _).app _ (g.app _ ((pullback.fst β κ).app _ z))) u ?_ ?_ ?_
  · have h : Glued.constPathCaps β κ ≫ pullback.fst _ κ ≫ sidesStart β g hg =
        pullback.fst β κ ≫ g ≫ pathSpace.const _ ≫ Glued.pathLift (mapSpace.precomp ((cube j).map
          (faceTraceMap cornerBoundary squareFace squareFace_mem)) X) := by
      simp only [Glued.constPathCaps, pullback.map, pullback.lift_fst_assoc, Category.assoc]
      refine congrArg (pullback.fst β κ ≫ ·) (pullback.hom_ext ?_ ?_)
      · simp [Glued.withConstPaths, pullback.lift_fst, pullback.lift_fst_assoc,
          pathSpace.const_ev]
      · simp only [Glued.withConstPaths, Category.assoc, pullback.lift_snd,
          pullback.lift_snd_assoc]
        rw [pathSpace.const_map, pathSpace.const_map, reassoc_of% hg]
    have h' := congrArg (fun k ↦ k.app (op ⦋0⦌) z) h
    simp only [NatTrans.comp_app_apply] at h' ⊢
    exact h'.symm
  · rw [hu, ← NatTrans.comp_app_apply (pathSpace.const _), pathSpace.const_ev]
    rfl
  · rw [hu', ← NatTrans.comp_app_apply (Glued.constPathCaps β κ), Glued.constPathCaps,
      pullback.map, pullback.lift_snd, Category.comp_id]

include hg in
/-- A configuration and a cap glue to a map out of the cube over the corner. -/
theorem exists_gluedCorner
    (z : (pullback β (mapSpace.precomp (HigherCat.representableBoundaryι _) X) : SSet.{0}) _⦋0⦌) :
    ∃ u : (mapSpace ((cube j).obj (shape pairCorner).toDiagram) X) _⦋0⦌,
      (mapSpace.precomp ((cube j).map (shapeMap cornerBoundary_le)) X).app (op ⦋0⦌) u =
          g.app _ ((pullback.fst β _).app _ z) ∧
        (mapSpace.precomp (cornerCell j) X).app (op ⦋0⦌) u = (pullback.snd β _).app _ z := by
  let κ := mapSpace.precomp
    (HigherCat.representableBoundaryι.{0} (HigherCat.cellIndex (j + 2) (j + 2))) X
  refine Types.exists_of_isPullback
    ((isPullback_cubeCorner j X).map ((evaluation _ _).obj (op ⦋0⦌)))
    (g.app _ ((pullback.fst β κ).app _ z)) ((pullback.snd β κ).app _ z) ?_
  simp only [evaluation_obj_map]
  rw [← NatTrans.comp_app_apply g, hg, NatTrans.comp_app_apply,
    show mapSpace.precomp (sidesInCell j) X = κ ≫ mapSpace.precomp (sidesInBoundary j) X by
      rw [← Canon.mapSpace.precomp_comp, sidesInBoundary_ι],
    NatTrans.comp_app_apply κ, ← NatTrans.comp_app_apply (pullback.fst β κ), pullback.condition]
  rfl

variable {f : N ⟶ Y} {w : N ⟶ mapSpace
    (HigherCat.representableBoundary.{0} (HigherCat.cellIndex (j + 2) (j + 2))) X}
  {H : N ⊗ Δ[1] ⟶ mapSpace
    (HigherCat.representableBoundary.{0} (HigherCat.cellIndex (j + 2) (j + 2))) X}
  {G : N ⊗ Δ[1] ⟶ mapSpace ((cube j).obj (shape cornerBoundary).toDiagram) X}
  (hG : G ≫ mapSpace.precomp ((cube j).map
      (faceTraceMap cornerBoundary squareFace squareFace_mem)) X =
    H ≫ mapSpace.precomp (sidesInBoundary j) X)
  (hG₀ : SSet.ι₀ ≫ G = f ≫ g) (hG₁ : SSet.ι₁ ≫ G = gN ≫ basedEmb j X x _)

include hG hG₀ hG₁ in
/-- **The corner glued at a pole is the carried cap in its corner**: over a homotopy of boundaries
of the corner from the configurations to those of caps of the based plane, the corner glued from a
configuration and a cap has the component of the corner of the cap carried along. -/
theorem π₀_mk_gluedCorner_eq_cellCorner
    (z₀ : (pullback w (mapSpace.precomp (HigherCat.representableBoundaryι _) X) : SSet.{0}) _⦋0⦌)
    (z₁ : (pullback (cellBoundary gN hgN)
      (mapSpace.precomp (HigherCat.representableBoundaryι _) X) : SSet.{0}) _⦋0⦌)
    (e : SSet.Edge ((pullback.snd w _).app _ z₀) ((pullback.snd (cellBoundary gN hgN) _).app _ z₁))
    (hy : (pullback.fst w _).app _ z₀ = (pullback.fst (cellBoundary gN hgN) _).app _ z₁)
    (he : (mapSpace.precomp (HigherCat.representableBoundaryι _) X).app _ e.edge =
      H.app _ (track ((pullback.fst w _).app _ z₀)))
    (u₀ : (mapSpace ((cube j).obj (shape pairCorner).toDiagram) X) _⦋0⦌)
    (hu₀ : (mapSpace.precomp ((cube j).map (shapeMap cornerBoundary_le)) X).app (op ⦋0⦌) u₀ =
      g.app _ (f.app _ ((pullback.fst w _).app _ z₀)))
    (hu₀' : (mapSpace.precomp (cornerCell j) X).app (op ⦋0⦌) u₀ = (pullback.snd w _).app _ z₀) :
    SSet.π₀.mk ((cubeMaps j _ X).hom.app (op ⦋0⦌) u₀) =
      SSet.π₀.mk ((mapSpace.postcomp _ (basedPlaneIncl j X x)).app (op ⦋0⦌)
        ((cellCorner gN hgN).app (op ⦋0⦌) z₁)) := by
  let κ := mapSpace.precomp
    (HigherCat.representableBoundaryι.{0} (HigherCat.cellIndex (j + 2) (j + 2))) X
  have hκ : κ ≫ mapSpace.precomp (sidesInBoundary j) X = mapSpace.precomp (sidesInCell j) X := by
    rw [← Canon.mapSpace.precomp_comp, sidesInBoundary_ι]
  let u₁ := (basedEmb j X x _).app (op ⦋0⦌) ((cellCorner gN hgN).app (op ⦋0⦌) z₁)
  have hu₁ : (mapSpace.precomp ((cube j).map (shapeMap cornerBoundary_le)) X).app (op ⦋0⦌) u₁ =
      (gN ≫ basedEmb j X x _).app _ ((pullback.fst (cellBoundary gN hgN) κ).app _ z₁) := by
    have h := congrArg (fun k ↦ k.app (op ⦋0⦌) z₁) (cellCorner_cubeBoundary gN hgN)
    simp only [NatTrans.comp_app_apply] at h ⊢
    exact h
  have hu₁' : (mapSpace.precomp (cornerCell j) X).app (op ⦋0⦌) u₁ =
      (pullback.snd (cellBoundary gN hgN) κ).app _ z₁ := by
    have h := congrArg (fun k ↦ k.app (op ⦋0⦌) z₁) (cellCorner_cornerCell gN hgN)
    simp only [NatTrans.comp_app_apply] at h ⊢
    exact h
  have h := congrArg (SSet.mapπ₀ (cubeMaps j (shape pairCorner).toDiagram X).hom)
    (mk_eq_of_cornerEdges u₀ u₁ ?_ ?_ ?_)
  · rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
    refine h.trans (congrArg SSet.π₀.mk ?_)
    exact (NatTrans.comp_app_apply _ _ _ _).symm.trans
      (congrArg (fun k ↦ k.app (op ⦋0⦌) ((cellCorner gN hgN).app (op ⦋0⦌) z₁))
        (basedEmb_cubeMaps j X x _))
  · exact SSet.Edge.mk (G.app _ (track ((pullback.fst w κ).app _ z₀)))
      (by rw [← SSet.δ_naturality_apply, δ_one_track, ← NatTrans.comp_app_apply SSet.ι₀ G, hG₀,
        NatTrans.comp_app_apply, hu₀])
      (by
        rw [← SSet.δ_naturality_apply, δ_zero_track, hu₁, ← hy, ← hG₁,
          NatTrans.comp_app_apply])
  · exact SSet.Edge.mk e.edge (by rw [e.src_eq, hu₀']) (by rw [e.tgt_eq, hu₁'])
  · change (mapSpace.precomp _ X).app _ (G.app _ _) = _
    rw [← NatTrans.comp_app_apply, hG, NatTrans.comp_app_apply, ← he, ← hκ,
      NatTrans.comp_app_apply]
    rfl

end TangleGeneral.Values

end

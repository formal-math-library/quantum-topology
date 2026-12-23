import Canon.TangleGeneral.Assembly.Proofs.StepBandCaps
import Canon.TangleGeneral.Assembly.Proofs.StepCornerMembers
import Canon.TangleGeneral.Assembly.Proofs.StepPoleCorner

/-!
# Lifts at a pole read the carried caps in their corners

Let a reading over parameters with paths read lifts with constant paths as the corners glued from
members and caps, and let two lifts of one configuration be in one component.  If over a pole the
members move to boundaries of caps of the based plane over a homotopy of boundaries of the cell,
every lift of a configuration with a cap there reads the cap carried along in its corner.

## Main results

* `TangleGeneral.π₀_mk_straightLifts_eq_cellCorner`: **lifts read the carried caps.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open CobordismLow.Local (pairCorner cornerBoundary cornerBoundary_le)
open CobordismGeneral.Values (track)
open Canon (mapSpace)
open TangleGeneral.Glued (withConstPaths withPathsFst pathEndValue constPathCaps
  constPathCaps_fst_assoc withConstPaths_pathEndValue)
open TangleGeneral.Values (cube cubeMaps shape shapeMap plane basedPlane basedEmb basedPlaneIncl
  basedPoint constVertex outerBase outerBase_le_left cellBoundary cellCorner sidesInBoundary
  squareFace squareFace_mem faceTraceMap)

noncomputable section

namespace TangleGeneral

variable {j : ℕ} {X : Local.Diagram (j + 2)} {x : NUpleSimplicialSpace.Obj X}
  {N S T Y₀ : SSet.{0}} (f : S ⟶ T) (ρ : Y₀ ⟶ T)
  (β : Y₀ ⟶ mapSpace (representableBoundary.{0} (HigherCat.cellIndex (j + 2) (j + 2))) X)
  (g : (pullback f ρ : SSet.{0}) ⟶ mapSpace ((cube j).obj (shape cornerBoundary).toDiagram) X)
  {r : pullback (pathEndValue f) (pullback.fst (pathEndValue β)
      (mapSpace.precomp (representableBoundaryι _) X) ≫ withPathsFst β ≫ ρ) ⟶
    mapSpace (shape pairCorner).toDiagram (plane j X)}
  (hr : IsGlueReading f ρ β g (constPathCaps f _ ≫ r))
  (hconn : ∀ a b : (pullback (pathEndValue f)
      (pullback.fst β (mapSpace.precomp (representableBoundaryι _) X) ≫ ρ) : SSet.{0}) _⦋0⦌,
    (pullback.snd (pathEndValue f) _).app (op ⦋0⦌) a =
      (pullback.snd (pathEndValue f) _).app (op ⦋0⦌) b → SSet.π₀.mk a = SSet.π₀.mk b)
  (gN : N ⟶ mapSpace (shape cornerBoundary).toDiagram (basedPlane j X x))
  (hgN : gN ≫ mapSpace.precomp (shapeMap (outerBase_le_left.trans
      (CobordismLow.Local.cornerLeft_le.trans CobordismLow.Local.cornerSides_le)))
        (basedPlane j X x) =
    SSet.const (constVertex (shape outerBase).toDiagram (basedPoint j X x)))
  (q : N ⟶ pullback f ρ)
  {w : N ⟶ mapSpace (representableBoundary.{0} (HigherCat.cellIndex (j + 2) (j + 2))) X}
  {H : N ⊗ Δ[1] ⟶ mapSpace (representableBoundary.{0} (HigherCat.cellIndex (j + 2) (j + 2))) X}
  (hH₀ : SSet.ι₀ ≫ H = w)
  {G : N ⊗ Δ[1] ⟶ mapSpace ((cube j).obj (shape cornerBoundary).toDiagram) X}
  (hG : G ≫ mapSpace.precomp ((cube j).map
      (faceTraceMap cornerBoundary squareFace squareFace_mem)) X =
    H ≫ mapSpace.precomp (sidesInBoundary j) X)
  (hG₀ : SSet.ι₀ ≫ G = q ≫ g) (hG₁ : SSet.ι₁ ≫ G = gN ≫ basedEmb j X x _)

include hr hconn hH₀ hG hG₀ hG₁ in
/-- **Lifts of a configuration at a pole read the cap carried along**, in its corner. -/
theorem π₀_mk_straightLifts_eq_cellCorner
    (z₀ : (pullback w (mapSpace.precomp (representableBoundaryι _) X) : SSet.{0}) _⦋0⦌)
    (z₁ : (pullback (cellBoundary gN hgN) (mapSpace.precomp (representableBoundaryι _) X) :
      SSet.{0}) _⦋0⦌)
    (e : SSet.Edge ((pullback.snd w _).app _ z₀)
      ((pullback.snd (cellBoundary gN hgN) _).app _ z₁))
    (hy : (pullback.fst w _).app _ z₀ = (pullback.fst (cellBoundary gN hgN) _).app _ z₁)
    (he : (mapSpace.precomp (representableBoundaryι _) X).app _ e.edge =
      H.app _ (track ((pullback.fst w _).app _ z₀)))
    {z : (pullback β (mapSpace.precomp (representableBoundaryι _) X) : SSet.{0}) _⦋0⦌}
    (hz : (pullback.fst β _).app _ z =
      (q ≫ pullback.snd f ρ).app _ ((pullback.fst w _).app _ z₀))
    (hz' : (pullback.snd β _).app _ z = (pullback.snd w _).app _ z₀)
    (l : (pullback (pathEndValue f)
      (pullback.fst β (mapSpace.precomp (representableBoundaryι _) X) ≫ ρ) : SSet.{0}) _⦋0⦌)
    (hl : (pullback.snd (pathEndValue f) _).app (op ⦋0⦌) l = z) :
    SSet.π₀.mk (r.app _ ((straightLifts β ρ (mapSpace.precomp (representableBoundaryι _) X)
        (pathEndValue f)).app _ l)) =
      SSet.π₀.mk ((mapSpace.postcomp _ (basedPlaneIncl j X x)).app _
        ((cellCorner gN hgN).app _ z₁)) := by
  let κ := mapSpace.precomp
    (representableBoundaryι.{0} (HigherCat.cellIndex (j + 2) (j + 2))) X
  let p := q.app (op ⦋0⦌) ((pullback.fst w κ).app _ z₀)
  let σ := (pullback.fst f ρ).app (op ⦋0⦌) p
  have hp : (pullback.snd f ρ).app (op ⦋0⦌) p = (pullback.fst β κ).app _ z := by
    rw [hz, NatTrans.comp_app_apply]
  have hσ : f.app (op ⦋0⦌) σ = ρ.app (op ⦋0⦌) ((pullback.fst β κ).app _ z) := by
    rw [← hp, ← NatTrans.comp_app_apply _ f, ← NatTrans.comp_app_apply _ ρ, pullback.condition]
  obtain ⟨l₀, hl₀, hl₀'⟩ := Types.exists_of_isPullback
    ((IsPullback.of_hasPullback (pathEndValue f) (pullback.fst β κ ≫ ρ)).map
      ((evaluation _ _).obj (op ⦋0⦌)))
    ((withConstPaths f).app (op ⦋0⦌) σ) z (by
      simp only [evaluation_obj_map]
      rw [← NatTrans.comp_app_apply (withConstPaths f), withConstPaths_pathEndValue,
        NatTrans.comp_app_apply (pullback.fst β _) ρ, hσ])
  simp only [evaluation_obj_map] at hl₀ hl₀'
  obtain ⟨e₀, he₀, he₀'⟩ := Types.exists_of_isPullback
    ((IsPullback.of_hasPullback f (pullback.fst (pathEndValue β) κ ≫ withPathsFst β ≫ ρ)).map
      ((evaluation _ _).obj (op ⦋0⦌)))
    σ ((constPathCaps β κ).app (op ⦋0⦌) z) (by
      simp only [evaluation_obj_map]
      rw [← NatTrans.comp_app_apply (constPathCaps β _), constPathCaps_fst_assoc,
        NatTrans.comp_app_apply (pullback.fst β _) ρ, hσ])
  simp only [evaluation_obj_map] at he₀ he₀'
  have hlift : (straightLifts β ρ κ (pathEndValue f)).app _ l₀ =
      (constPathCaps f _).app _ e₀ := by
    refine Types.ext_of_isPullback ((IsPullback.of_hasPullback (pathEndValue f) _).map
      ((evaluation _ _).obj (op ⦋0⦌))) ?_ ?_ <;> simp only [evaluation_obj_map]
    · rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply]
      simp only [constPathCaps, straightLifts, pullback.map, pullback.lift_fst,
        Category.comp_id, NatTrans.comp_app_apply, he₀, hl₀]
    · rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply]
      simp only [constPathCaps, straightLifts, pullback.map, pullback.lift_snd,
        NatTrans.comp_app_apply, Category.comp_id, hl₀', he₀']
  have hsides : (q ≫ g) ≫ mapSpace.precomp ((cube j).map
      (faceTraceMap cornerBoundary squareFace squareFace_mem)) X =
        w ≫ mapSpace.precomp (sidesInBoundary j) X := by
    rw [← hG₀, Category.assoc, hG, ← Category.assoc, hH₀]
  obtain ⟨u, hu, hu'⟩ := Values.exists_gluedCorner w (q ≫ g) hsides z₀
  have h := congrArg (SSet.mapπ₀ (straightLifts β ρ κ (pathEndValue f) ≫ r))
    (hconn l l₀ (hl.trans hl₀'.symm))
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, NatTrans.comp_app_apply, NatTrans.comp_app_apply, hlift] at h
  refine h.trans (((congrArg SSet.π₀.mk (NatTrans.comp_app_apply _ r _ e₀).symm).trans
    (hr e₀ p z u he₀ he₀' hp (hu.trans (NatTrans.comp_app_apply _ _ _ _))
      (hu'.trans hz'.symm))).trans ?_)
  exact Values.π₀_mk_gluedCorner_eq_cellCorner gN hgN g hG hG₀ hG₁ z₀ z₁ e hy he u
    (hu.trans (NatTrans.comp_app_apply _ _ _ _)) hu'

end TangleGeneral

end

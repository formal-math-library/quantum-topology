import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.Configurations
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.ExtremumBoundary
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.MarkedSlices

/-!
# The boundary of the cell of an extremum over the turns

A family of turns with smooth starting directions gives a family of directions, and so the two
ends of its extrema on the boundary of the cell, labelled by the sides and the parameters.  These
maps form a family over the turns into the configurations over the simplices.

## Main definitions

* `TangleGeneral.DimensionOne.turnDirections`: the starting directions of a family of turns.
* `TangleGeneral.DimensionOne.boundaryFamily k up`: the ends of the extrema over the turns.

## Main results

* `TangleGeneral.DimensionOne.turnExtremum_boundary`: on the boundary of its cell a marked
  extremum is the reading of its ends along the turns.
* `TangleGeneral.DimensionOne.configSection_minimumFamily`: the sections that theories prescribe
  end at the attached minima.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  HigherBord HigherTangle
open TangleGeneral.Generation (Turn smoothTurnSet minimumFamily regularCurves turnExtremum)
open Canon (mapSpace)
open TangleGeneral.Glued
open TangleGeneral.Local (Diagram prism prismed)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ}

/-- The boundary of the cell of an extremum. -/
abbrev cellBoundary (k : ℕ) : Diagram (k + (0 + 1)) :=
  HigherCat.representableBoundary.{0} (HigherCat.cellIndex (k + (0 + 1)) (k + (0 + 1)))

/-- The turns of a simplex of turns. -/
abbrev turnsOf {m : SimplexCategory} (s : (turns k).obj (op m)) :
    C(ExtSimplex m.len, Turn 0 k) :=
  s.1

/-- **The starting directions of a family of turns** with smooth starting directions. -/
def turnDirections {m : SimplexCategory} (s : (turns k).obj (op m)) : Directions k m.len where
  curve :=
    { toFun := fun σ i ↦ Generation.startVector (turnsOf s σ) (Sum.inr i.castSucc)
      smooth := by
        obtain ⟨G, hG, hG'⟩ := s.2
        exact ⟨fun y i ↦ G y (Sum.inr i.castSucc),
          contDiff_pi.2 fun i ↦ (contDiff_euclidean.1 hG) _,
          fun σ ↦ funext fun i ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) ↦
            v (Sum.inr i.castSucc)) (hG' σ)⟩ }
  ne_zero σ e := by
    have h := norm_eq_of_mem_sphere (Turn.start (turnsOf s σ)).1
    rw [show ((Turn.start (turnsOf s σ)).1 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) = 0 from
      PiLp.ext fun j ↦ by
        rcases j with j | j
        · exact j.elim0
        · cases j using Fin.lastCases with
          | cast i => exact congrFun e i
          | last => exact (Turn.start (turnsOf s σ)).2] at h
    simp at h
  abs_le σ i := abs_start_le (turnsOf s σ) i.castSucc

/-- The starting directions over a map of vertices. -/
theorem turnDirections_map {m n : SimplexCategory} (g : m ⟶ n) (s : (turns k).obj (op n)) :
    turnDirections ((turns k).map g.op s) = (turnDirections s).spatial g.toOrderHom :=
  rfl

/-- **The ends of the extrema on the boundary of their cell, over the turns**, minima for `true`
and maxima for `false`. -/
def boundaryFamily (k : ℕ) (up : Bool) :
    SimplexFamily (turns k) (prism (cellBoundary k)) (configFamily k) where
  app _ s := endsBoundary up (turnDirections s)
  naturality {m n} g s := by
    induction m using SimplexCategory.rec with | _ a => ?_
    induction n using SimplexCategory.rec with | _ b => ?_
    rw [turnDirections_map]
    exact (endsBoundary_natural up g (turnDirections s)).symm

/-- **On the boundary of its cell a marked extremum is the reading of its ends** along the turns,
as labelled slices with zero marks. -/
theorem turnExtremum_boundary {m : SimplexCategory} (s : (turns k).obj (op m)) (up : Bool)
    (mk : C(ExtSimplex m.len, Bool)) {K : (Fin (k + (0 + 1)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (z : (((Local.prism (cellBoundary k)).obj m).obj K).obj L) :
    ((turnExtremum (turnsOf s) s.2 up mk).spatial
        (SSet.stdSimplex.objEquiv z.2).toOrderHom).reindex (fun i ↦ (z.1.1.down i).toOrderHom) =
      (((markedSlices k).app K).app L (((timedMap (turnLabels s) fun _ ↦ rfl).app K).app L
        ((((boundaryFamily k up).app m s).app K).app L z))).1 := by
  induction m using SimplexCategory.rec with | _ a => ?_
  refine Generation.MarkedSimplex.ext_mark ?_ fun q hq _ ↦ ?_
  · refine (TangSimplex.spatial_reindex (SSet.stdSimplex.objEquiv z.2).toOrderHom
      (fun i ↦ (z.1.1.down i).toOrderHom) _).symm.trans
      ((turnExtremum_reindex_eq_attachEnds (hB := s.2) (U := turnDirections s) (fun _ _ ↦ rfl)
        up mk z).trans ?_)
    rfl
  · exact mark_extremumMember_reindex ((HigherCat.mem_representableBoundaryPresheaf_iff _).1 z.1.2)
      (q.1, ExtSimplex.map (SSet.stdSimplex.objEquiv z.2).toOrderHom q.2) hq

/-- **The sections that theories prescribe end at the attached minima**, for any attaching map
which is the reading of the ends over each simplex of turns. -/
theorem configSection_boundary {Z : Local.Diagram (k + (0 + 1))}
    {a : cellBoundary k ⋙ tensorRight (turns k) ⟶ (regularCurves k).toDiagram} (up : Bool)
    (h : ∀ (m : SimplexCategory) (s : (turns k).obj (op m)) K L
      (z : (((Local.prism (cellBoundary k)).obj m).obj K).obj L),
      ((markedSlices k).app K).app L (((timedMap (turnLabels s) fun _ ↦ rfl).app K).app L
        ((((boundaryFamily k up).app m s).app K).app L z)) =
      (a.app K).app L (z.1, (turns k).map (SSet.stdSimplex.objEquiv z.2).op s)) :
    configSection (markedSlices k) Z ≫ sectionSpaceι _ ≫
        (ihom (turns k)).map ((boundaryFamily k up).graph.pull Z) =
      mapSpace.precomp a Z ≫ (Local.tensorMapIso (cellBoundary k) Z (turns k)).hom := by
  rw [configSection, familySection_ι_map, Local.tensorMapIso, ← curry_natural_left]
  refine congrArg _ (NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_))
  refine diagram_hom_ext fun K L z ↦ ?_
  change ((x.2 : (regularCurves k).toDiagram ⋙ tensorRight _ ⟶ Z).app K).app L
      (((markedSlices k).app K).app L (((timedMap (turnLabels x.1) fun _ ↦ rfl).app K).app L
        ((((boundaryFamily k up).app l.unop x.1).app K).app L z)), z.2) =
    ((x.2 : (regularCurves k).toDiagram ⋙ tensorRight _ ⟶ Z).app K).app L
      ((a.app K).app L (z.1, (turns k).map (SSet.stdSimplex.objEquiv z.2).op x.1),
        SSet.stdSimplex.objEquiv.symm (𝟙 L.unop ≫ SSet.stdSimplex.objEquiv z.2))
  rw [h, Category.id_comp, Equiv.symm_apply_apply]

variable (k) in
/-- **The sections that theories prescribe end at the minima attached by their cell.** -/
theorem configSection_minimumFamily (Z : Local.Diagram (k + (0 + 1))) :
    configSection (markedSlices k) Z ≫ sectionSpaceι _ ≫
        (ihom (turns k)).map ((boundaryFamily k true).graph.pull Z) =
      mapSpace.precomp (Generation.attachingMap (minimumFamily k).cellMap
        (Generation.IsCentredStep.mem_pointsSub_app_iff
          (hP₀ := Generation.isExactCondition_noPoint) (minimumFamily k).cellMap
          (Generation.isCentred_minimumFamily k).not_mem_regularCurves_cellMap)) Z ≫
        (Local.tensorMapIso (cellBoundary k) Z (turns k)).hom := by
  refine configSection_boundary true fun m s K L z ↦ Subtype.ext ?_
  refine (turnExtremum_boundary s true (ContinuousMap.const _ true) z).symm.trans ?_
  exact congrArg (Generation.MarkedSimplex.reindex fun i ↦ (z.1.1.down i).toOrderHom)
    ((minimumFamily k).member_map (SSet.stdSimplex.objEquiv z.2).op s).symm

end TangleGeneral.DimensionOne

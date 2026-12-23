import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.VertexPower
import Canon.HigherCat.DwyerKan
import Canon.TangleGeneral.Values.Proofs.Plane
import Canon.TangleGeneral.Values.Proofs.Seam.Basic
import Canon.TangleGeneral.Values.Proofs.Seam.Reflect

/-!
# Adjoints along a seam

Along a seam of two-directional Segal spaces into a complete one the pinned cells agree over given
marks.  So a 1-morphism is adjointable exactly when its image is.  When the seam also reaches
every component of objects, as a completion does, every 1-morphism of the target is in the
component of an image; so all of them are adjointable as soon as all those of the source are.

## Main results

* `TangleGeneral.Values.IsSeam.isHomotopyPullback_pinnedMap`
* `TangleGeneral.Values.IsSeam.isAdjointable_iff`
* `TangleGeneral.Values.IsSeam.exists_edge_over`, `IsSeam.forall_isAdjointable`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

namespace TangleGeneral.Values

/-- The multi-index of a level of the cells. -/
abbrev cellPlace (a b : SimplexCategoryᵒᵖ) : Fin 2 → SimplexCategory :=
  (cellIndexFunctor 1 2).obj (a.unop, b.unop)

/-- A level of the vertices of a point of the first direction is a level of objects. -/
theorem vertexLeg_comp_vertexPower (Y : Local.Diagram 2) (a b : SimplexCategoryᵒᵖ) :
    ((vertexLeg (NUpleSimplicialSpace.cells 1 Y)).app a).app b ≫
        (vertexPower.obj a).map (Y.map (vertexAt (cellPlace (op ⦋0⦌) b) (0 : Fin 1)).op) =
      vertices Y (cellPlace a b) := by
  refine vertexPower.hom_ext fun v => ?_
  change Y.map ((cellIndexFunctor 1 2).map
      ((SimplexCategory.const ⦋0⦌ a.unop v, 𝟙 b.unop) : (⦋0⦌, b.unop) ⟶ (a.unop, b.unop))).op ≫
    Y.map (vertexAt (cellPlace (op ⦋0⦌) b) (0 : Fin 1)).op =
      Y.map (vertexAt (cellPlace a b) v).op
  rw [← Y.map_comp, ← op_comp]
  refine congrArg (fun t : zeroIndex 2 ⟶ cellPlace a b => Y.map t.op) (funext fun i => ?_)
  fin_cases i <;> rfl

/-- In a 2-fold Segal space a level of objects is the space of objects. -/
theorem isWeakEquivalence_map_vertexAt {Y : Local.Diagram 2} (hY : IsNFoldSegal Y)
    (b : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (Y.map (vertexAt (cellPlace (op ⦋0⦌) b) (0 : Fin 1)).op) :=
  CobordismGeneral.DualPart.isWeakEquivalence_map_of_globular (hY.2 0) _
    (fun _ hm => absurd hm (Fin.not_lt_zero _)) rfl rfl

variable {Y Z : Local.Diagram 2} {c : Y ⟶ Z}

/-- Along a seam the cells of a level are the homotopy pullback of those of the target along
their vertices. -/
theorem IsSeam.isHomotopyPullback_vertexLeg (hc : IsSeam c) (hY : IsNFoldSegal Y)
    (hZ : IsNFoldSegal Z) (a b : SimplexCategoryᵒᵖ) :
    IsHomotopyPullback (((cellsMap 1 c).app a).app b)
      (((vertexLeg (NUpleSimplicialSpace.cells 1 Y)).app a).app b)
      (((vertexLeg (NUpleSimplicialSpace.cells 1 Z)).app a).app b)
      (((vertexRowsMap ((cellsMap 1 c).app (op ⦋0⦌))).app a).app b) := by
  have kY := fun K => IsNFoldSegal.kanComplex_level hY K
  have kZ := fun K => IsNFoldSegal.kanComplex_level hZ K
  have := kY (op (zeroIndex 2))
  have := kZ (op (zeroIndex 2))
  have := kY (op (cellPlace (op ⦋0⦌) b))
  have := kZ (op (cellPlace (op ⦋0⦌) b))
  have := kY (op (cellPlace a b))
  have := kZ (op (cellPlace a b))
  have hY₀ := (isWeakEquivalence_map_vertexAt hY b).vertexPower_map a
  have hZ₀ := (isWeakEquivalence_map_vertexAt hZ b).vertexPower_map a
  have h := hc.isHomotopyPullback (cellPlace a b)
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) hY₀ hZ₀ (a' := c.app (op (cellPlace a b))) ?_ ?_ ?_ ?_ ?_ h.w).2 h
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact ((vertexLeg_comp_vertexPower Y a b).trans (Category.id_comp _).symm)
  · exact ((vertexLeg_comp_vertexPower Z a b).trans (Category.id_comp _).symm)
  · let j := vertexAt (cellPlace (op ⦋0⦌) b) (0 : Fin 1)
    exact ((vertexPower.obj a).map_comp (c.app (op (cellPlace (op ⦋0⦌) b))) (Z.map j.op)).symm.trans
      ((congrArg (vertexPower.obj a).map (c.naturality j.op).symm).trans
        ((vertexPower.obj a).map_comp (Y.map j.op) (c.app (op (zeroIndex 2)))))
  · exact (congrArg (fun t => (t.app a).app b) (vertexLeg_naturality (cellsMap 1 c))).symm

/-- Along a seam the pinned cells are the homotopy pullback of those of the target along the
marks. -/
theorem IsSeam.isHomotopyPullback_pinnedMap (hc : IsSeam c) (hY : IsNFoldSegal Y)
    (hZ : IsNFoldSegal Z) (a b : SimplexCategoryᵒᵖ) :
    IsHomotopyPullback (((pinnedMap (cellsMap 1 c)).app a).app b)
      (((marksLeg (NUpleSimplicialSpace.cells 1 Y)).app a).app b)
      (((marksLeg (NUpleSimplicialSpace.cells 1 Z)).app a).app b)
      (((vertexRowsMap (pointsSpaceMap ((cellsMap 1 c).app (op ⦋0⦌)))).app a).app b) :=
  isHomotopyPullback_pinnedMap_of_vertexLeg _ (hY.1.isSegalSpace_cells_row (j := 1) (by omega))
    (hZ.1.isSegalSpace_cells_row (j := 1) (by omega)) a b
    (hc.isHomotopyPullback_vertexLeg hY hZ a b)

/-- Along a seam into a complete space a 1-morphism is adjointable exactly when its image is. -/
theorem IsSeam.isAdjointable_iff (hc : IsSeam c) (hY : IsNFoldSegal Y)
    (hZ : IsCompleteNFoldSegal Z) {f : levelPoint (NUpleSimplicialSpace.cells 1 Y) 1} :
    IsAdjointable (NUpleSimplicialSpace.cells 1 Z) (mapPoint (cellsMap 1 c) f) ↔
      IsAdjointable (NUpleSimplicialSpace.cells 1 Y) f :=
  ⟨isAdjointable_of_mapPoint _ (hY.1.isSegalSpace_cells_row (j := 1) (by omega))
    (hY.1.isSegalSpace_cells_column one_pos (by omega))
    (hZ.1.1.isSegalSpace_cells_row (j := 1) (by omega))
    (hZ.1.1.isSegalSpace_cells_column one_pos (by omega))
    (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by omega) (hZ.2.2 _) _)
    (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by omega) (hZ.2.2 _) _)
    (hc.isHomotopyPullback_pinnedMap hY hZ.1 _), fun h => h.map _⟩

/-- A completion reaches every component of objects. -/
theorem exists_object_over (hi : HigherCat.IsCompletion c)
    (z : NUpleSimplicialSpace.Obj Z) :
    ∃ y : NUpleSimplicialSpace.Obj Y, SSet.π₀.mk (NUpleSimplicialSpace.objMap c y) = SSet.π₀.mk z :=
  (hi.2.2.1 z).imp fun _ h => (isEquivalentObj_iff_of_isCompleteNFoldSegal hi.2.1 _ _).1 h

/-- Along a seam which is a completion every 1-morphism is in the component of an image. -/
theorem IsSeam.exists_edge_over (hc : IsSeam c) (hi : HigherCat.IsCompletion c)
    (g : levelPoint (NUpleSimplicialSpace.cells 1 Z) 1) :
    ∃ f : levelPoint (NUpleSimplicialSpace.cells 1 Y) 1,
      SSet.π₀.mk (mapPoint (cellsMap 1 c) f) = SSet.π₀.mk g := by
  let K := cellPlace (op ⦋1⦌) (op ⦋0⦌)
  have kY := fun K => IsNFoldSegal.kanComplex_level hi.1 K
  have kZ := fun K => IsNFoldSegal.kanComplex_level hi.2.1.1 K
  have := kY (op (zeroIndex 2))
  have := kZ (op (zeroIndex 2))
  have := kY (op K)
  have := kZ (op K)
  have := kanComplex_vertexPower (op ⦋1⦌) (Y.obj (op (zeroIndex 2)))
  have := kanComplex_vertexPower (op ⦋1⦌) (Z.obj (op (zeroIndex 2)))
  have : SSet.KanComplex ((vertexPower.obj (op (K 0))).obj (Z.obj (op (zeroIndex 2)))) :=
    kanComplex_vertexPower _ _
  have : SSet.KanComplex ((vertexPower.obj (op (K 0))).obj (Y.obj (op (zeroIndex 2)))) :=
    kanComplex_vertexPower _ _
  choose y hy using fun v : Fin 2 =>
    exists_object_over hi ((Z.map (vertexAt K v).op).app (op ⦋0⦌) g)
  obtain ⟨P, hP, -⟩ := hoPullback.exists_app_fst_eq_of_π₀_mk_eq (f := vertices Z K)
    (g := (vertexPower.obj (op ⦋1⦌)).map (c.app (op (zeroIndex 2)))) g y
    (π₀_vertexPower_one_eq fun v => (hy v).symm)
  obtain ⟨x, hx⟩ :=
    (hc.isHomotopyPullback K).isWeakEquivalence_lift.bijective_mapπ₀.2 (SSet.π₀.mk P)
  obtain ⟨f, rfl⟩ := SSet.π₀.mk_surjective x
  rw [SSet.mapπ₀_mk] at hx
  refine ⟨f, ?_⟩
  have e := Bridge.π₀_mk_app_eq (hoPullback.fst (vertices Z K)
    ((vertexPower.obj (op ⦋1⦌)).map (c.app (op (zeroIndex 2))))) hx
  rw [hP] at e
  refine Eq.trans ?_ e
  exact congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) f)
    (hoPullback.lift_fst (hc.isHomotopyPullback K).w).symm)

/-- Along a seam which is a completion all 1-morphisms of the target are adjointable as soon as
all those of the source are. -/
theorem IsSeam.forall_isAdjointable (hc : IsSeam c) (hi : HigherCat.IsCompletion c)
    (h : ∀ f, IsAdjointable (NUpleSimplicialSpace.cells 1 Y) f)
    (g : levelPoint (NUpleSimplicialSpace.cells 1 Z) 1) :
    IsAdjointable (NUpleSimplicialSpace.cells 1 Z) g :=
  (hc.exists_edge_over hi g).elim fun f e => ((h f).map (cellsMap 1 c)).congr e

end TangleGeneral.Values

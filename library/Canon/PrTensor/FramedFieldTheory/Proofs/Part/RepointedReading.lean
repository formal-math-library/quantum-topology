/-
Cells of a change of objects read as pinned cells.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reduction.MarkedCells
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointedObjects

/-!
# Cells of a change of objects as pinned cells

A vertex of a change of objects at a cell index `(a, b)` is a cell of the diagram with a new
object at each vertex in the first direction and a path to its image. So it is a pinned cell
whose marks are the images of the new objects, naturally in the index and in the diagram.

## Main definitions and results

* `BraidedDualizability.FramedPart.objectMark`: the mark of a new object.
* `BraidedDualizability.FramedPart.repointedPin`: the pinned cell.
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace BraidedDualizability.FramedPart

variable {n : ℕ}

/-- Maps out of the point agree when their values at it do. -/
theorem eq_of_comp_yonedaEquiv {K : SSet.{u}} {φ ψ : Δ[0] ⟶ K}
    (h : SSet.yonedaEquiv φ = SSet.yonedaEquiv ψ) : φ = ψ :=
  SSet.yonedaEquiv.injective h

/-- The index of cells of a size. -/
abbrev cellIndex (n : ℕ) (a b : SimplexCategory) : Fin (n + 2) → SimplexCategory :=
  (cellIndexFunctor 1 (n + 2)).obj (a, b)

/-- The tails of the indices of cells do not depend on the first size. -/
theorem cellIndex_tail (a b : SimplexCategory) (i : Fin (n + 1)) :
    cellIndex n a b i.succ = cellIndex n ⦋0⦌ b i.succ := by
  refine Fin.cases ?_ (fun i => ?_) i <;> rfl

/-- The index of objects of cells, split off in the first direction. -/
def zeroRowHom (n : ℕ) (a b : SimplexCategory) : cellIndex n ⦋0⦌ b ⟶
    (consFunctor (n + 1)).obj (⦋0⦌, fun i : Fin (n + 1) => cellIndex n a b i.succ) :=
  fun i => Fin.cases (𝟙 _) (fun j => eqToHom (cellIndex_tail a b j).symm) i

/-- A vertex of an index of cells. -/
theorem zeroRowHom_comp_vertex (a b : SimplexCategory) (v : Fin (a.len + 1)) :
    zeroRowHom n a b ≫ (consFunctor (n + 1)).map
        (Prod.mkHom (SimplexCategory.const ⦋0⦌ a v)
          (𝟙 (fun i => cellIndex n a b i.succ : Fin (n + 1) → SimplexCategory))) =
      (cellIndexFunctor 1 (n + 2)).map (Prod.mkHom (SimplexCategory.const ⦋0⦌ a v) (𝟙 b)) ≫
        relabelFirst (n + 1) (cellIndex n a b) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · show 𝟙 ⦋0⦌ ≫ SimplexCategory.const ⦋0⦌ a v = SimplexCategory.const ⦋0⦌ a v ≫ 𝟙 a
    simp
  · refine Fin.cases ?_ (fun j => ?_) j
    · show 𝟙 b ≫ 𝟙 b = 𝟙 b ≫ 𝟙 b
      rfl
    · show 𝟙 ⦋0⦌ ≫ 𝟙 ⦋0⦌ = 𝟙 ⦋0⦌ ≫ 𝟙 ⦋0⦌
      rfl

variable {J : Type w} [Category.{v} J] {A : J ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  {Q : J ⥤ SSet.{u}} (g : Q ⟶ A ⋙ objectSpace (n + 1))

/-- The mark of a new object. -/
def objectMark (j : J) (q : (Q.obj j) _⦋0⦌) : levelPoint ((A.obj j).cells 1) 0 :=
  ((A.obj j).map (simplexIndexIso n ⦋0⦌).hom.op).app (op ⦋0⦌) ((g.app j).app (op ⦋0⦌) q)

variable {g} {j : J} {a b : ℕ}

/-- The cell under a vertex of a change of objects. -/
def repointedCell (z : (((repointed A g).obj j).obj (op (cellIndex n ⦋a⦌ ⦋b⦌))) _⦋0⦌) :
    ((((A.obj j).cells 1) _⦋a⦌) _⦋b⦌) _⦋0⦌ :=
  (((repointedι A g).app j).app (op (cellIndex n ⦋a⦌ ⦋b⦌))).app (op ⦋0⦌) z

/-- The components of a vertex of a change of objects. -/
abbrev repointedPoint (z : (((repointed A g).obj j).obj (op (cellIndex n ⦋a⦌ ⦋b⦌))) _⦋0⦌) :
    (hoPullback (vertexLegAt A j (op ⦋a⦌) (op fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ))
      ((vertexPower.obj (op ⦋a⦌)).map
        (markAt A g j (op fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ)))) _⦋0⦌ :=
  z

/-- The new object at a vertex. -/
def repointedObject (z : (((repointed A g).obj j).obj (op (cellIndex n ⦋a⦌ ⦋b⦌))) _⦋0⦌)
    (v : Fin (a + 1)) : (Q.obj j) _⦋0⦌ :=
  (hoPullback.snd _ _ ≫ vertexPower.π (op ⦋a⦌) (Q.obj j) v).app (op ⦋0⦌) (repointedPoint z)

/-- The objects of cells, moved to the rows of the pinned space. -/
abbrev zeroRowMap (j : J) (a b : SimplexCategory) :
    (((splitFirst (n + 1)).obj (A.obj j)).obj (op ⦋0⦌)).obj
        (op fun i : Fin (n + 1) => cellIndex n a b i.succ) ⟶
      (((A.obj j).cells 1) _⦋0⦌).obj (op b) :=
  (A.obj j).map (zeroRowHom n a b).op

variable (z : (((repointed A g).obj j).obj (op (cellIndex n ⦋a⦌ ⦋b⦌))) _⦋0⦌)

/-- The marks of a vertex of a change of objects. -/
abbrev repointedMarksMap : Δ[0] ⟶ (vertexPower.obj (op ⦋a⦌)).obj
    ((discreteSpace (levelPoint ((A.obj j).cells 1) 0)).obj (op ⦋b⦌)) :=
  vertexPower.lift _ fun v => SSet.const (objectMark g j (repointedObject z v))

/-- The paths of a vertex of a change of objects. -/
abbrev repointedPathMap : Δ[0] ⟶ pathSpace ((vertexPower.obj (op ⦋a⦌)).obj
    ((((A.obj j).cells 1) _⦋0⦌).obj (op ⦋b⦌))) :=
  SSet.const (repointedPoint z) ≫ hoPullback.path _ _ ≫
    (ihom Δ[1]).map ((vertexPower.obj (op ⦋a⦌)).map (zeroRowMap j ⦋a⦌ ⦋b⦌))

/-- The cell under a vertex is its first component, relabelled. -/
theorem repointedCell_eq : repointedCell z =
    ((A.obj j).map (relabelFirst (n + 1) (cellIndex n ⦋a⦌ ⦋b⦌)).op).app (op ⦋0⦌)
      ((hoPullback.fst _ _).app (op ⦋0⦌) (repointedPoint z)) := by
  unfold repointedCell
  rw [repointedι_app_app]
  rfl

/-- The vertices of the cell are the starts of the paths. -/
theorem repointedCell_comp_vertexLeg : SSet.const (repointedCell z) ≫
    ((vertexLeg ((A.obj j).cells 1)).app (op ⦋a⦌)).app (op ⦋b⦌) =
      repointedPathMap z ≫ pathSpace.ev _ 0 := by
  have h : repointedPathMap z ≫ pathSpace.ev _ 0 = SSet.const (repointedPoint z) ≫
      hoPullback.fst _ _ ≫ vertexLegAt A j (op ⦋a⦌) _ ≫
        (vertexPower.obj (op ⦋a⦌)).map (zeroRowMap j ⦋a⦌ ⦋b⦌) := by
    simp only [repointedPathMap, Category.assoc, pathSpace.map_ev,
      ← hoPullback.condition₀_assoc]
  rw [h]
  refine vertexPower.hom_ext fun v => ?_
  refine eq_of_comp_yonedaEquiv ?_
  simp only [Category.assoc, vertexPower.map_π]
  have e₁ : ((vertexLeg ((A.obj j).cells 1)).app (op ⦋a⦌)).app (op ⦋b⦌) ≫
      vertexPower.π (op ⦋a⦌) _ v =
        (((A.obj j).cells 1).map (SimplexCategory.const ⦋0⦌ ⦋a⦌ v).op).app (op ⦋b⦌) :=
    vertexPower.lift_π _ _
  have e₂ : vertexLegAt A j (op ⦋a⦌) (op fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ) ≫
      vertexPower.π (op ⦋a⦌) _ v =
        ((((splitFirst (n + 1)).obj (A.obj j)).map (SimplexCategory.const ⦋0⦌ ⦋a⦌ v).op).app
          (op fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ)) := rfl
  rw [e₁, reassoc_of% e₂, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
    SSet.yonedaEquiv_const, SSet.yonedaEquiv_const, NatTrans.comp_app_apply,
    NatTrans.comp_app_apply]
  rw [repointedCell_eq]
  have c₁ : (((A.obj j).cells 1).map (SimplexCategory.const ⦋0⦌ ⦋a⦌ v).op).app (op ⦋b⦌) =
      (A.obj j).map ((cellIndexFunctor 1 (n + 2)).map
        (Prod.mkHom (SimplexCategory.const ⦋0⦌ ⦋a⦌ v) (𝟙 ⦋b⦌))).op := rfl
  have c₂ : ((((splitFirst (n + 1)).obj (A.obj j)).map (SimplexCategory.const ⦋0⦌ ⦋a⦌ v).op).app
      (op fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ)) =
      (A.obj j).map ((consFunctor (n + 1)).map (Prod.mkHom (SimplexCategory.const ⦋0⦌ ⦋a⦌ v)
        (𝟙 (fun i => cellIndex n ⦋a⦌ ⦋b⦌ i.succ : Fin (n + 1) → SimplexCategory)))).op := rfl
  rw [c₁, c₂]
  refine (map_app_map_app (A.obj j) _ _ _).trans
    (Eq.trans ?_ (map_app_map_app (A.obj j) _ _ _).symm)
  exact congrArg (fun t => ((A.obj j).map (Quiver.Hom.op t)).app (op ⦋0⦌) _)
    (zeroRowHom_comp_vertex ⦋a⦌ ⦋b⦌ v).symm

/-- The marks are the ends of the paths. -/
theorem repointedMarks_comp_markLeg : repointedMarksMap z ≫
    ((markLeg ((A.obj j).cells 1)).app (op ⦋a⦌)).app (op ⦋b⦌) =
      repointedPathMap z ≫ pathSpace.ev _ 1 := by
  have h : repointedPathMap z ≫ pathSpace.ev _ 1 = SSet.const (repointedPoint z) ≫
      hoPullback.snd _ _ ≫ (vertexPower.obj (op ⦋a⦌)).map (markAt A g j _) ≫
        (vertexPower.obj (op ⦋a⦌)).map (zeroRowMap j ⦋a⦌ ⦋b⦌) := by
    simp only [repointedPathMap, Category.assoc, pathSpace.map_ev,
      ← hoPullback.condition₁_assoc]
  rw [h]
  refine vertexPower.hom_ext fun v => ?_
  refine eq_of_comp_yonedaEquiv ?_
  have e : zeroRowHom n ⦋a⦌ ⦋b⦌ ≫ (consFunctor (n + 1)).map (Prod.mkHom (𝟙 ⦋0⦌)
      (toZero fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ)) =
      (cellIndexFunctor 1 (n + 2)).map
          (Prod.mkHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0)) ≫
        (simplexIndexIso n ⦋0⦌).hom := funext fun i => by
    refine Fin.cases ?_ (fun i => ?_) i <;> exact Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _
  simp only [Category.assoc, vertexPower.map_π]
  have e₁ : ((markLeg ((A.obj j).cells 1)).app (op ⦋a⦌)).app (op ⦋b⦌) ≫
      vertexPower.π (op ⦋a⦌) _ v =
        vertexPower.π (op ⦋a⦌) _ v ≫ (pointsMap (((A.obj j).cells 1) _⦋0⦌)).app (op ⦋b⦌) :=
    vertexPower.map_π _ _
  rw [e₁]
  simp only [repointedMarksMap, ← Category.assoc, vertexPower.lift_π]
  simp only [Category.assoc]
  have e₂ : (vertexPower.obj (op ⦋a⦌)).map
        (markAt A g j (op fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ)) ≫
      vertexPower.π (op ⦋a⦌) _ v = vertexPower.π (op ⦋a⦌) _ v ≫
        markAt A g j (op fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ) :=
    vertexPower.map_π _ _
  rw [reassoc_of% e₂, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
    SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
  simp only [NatTrans.comp_app_apply]
  have c₁ : ((pointsMap (((A.obj j).cells 1) _⦋0⦌)).app (op ⦋b⦌)).app (op ⦋0⦌)
      (objectMark g j (repointedObject z v)) =
        ((A.obj j).map ((cellIndexFunctor 1 (n + 2)).map
          (Prod.mkHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0))).op).app (op ⦋0⦌)
            (objectMark g j (repointedObject z v)) :=
    congrArg ((((A.obj j).cells 1) _⦋0⦌).map (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0).op |>.app (op ⦋0⦌))
      (discreteVertexMap_app_zero id _)
  have c₂ : ((((splitFirst (n + 1)).obj (A.obj j)) _⦋0⦌).map
      (toZero fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ).op) =
      (A.obj j).map ((consFunctor (n + 1)).map (Prod.mkHom (𝟙 ⦋0⦌)
        (toZero fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ))).op := rfl
  rw [c₁, c₂]
  refine (map_app_map_app (A.obj j) _ _ _).trans
    (Eq.trans ?_ (map_app_map_app (A.obj j) _ _ _).symm)
  exact congrArg (fun t => ((A.obj j).map (Quiver.Hom.op t)).app (op ⦋0⦌) _) e.symm

/-- The pinned cell of a vertex of a change of objects. -/
def repointedPin : (((pinned ((A.obj j).cells 1)) _⦋a⦌) _⦋b⦌) _⦋0⦌ :=
  SSet.yonedaEquiv (hoPullback.mk
    (f := ((vertexLeg ((A.obj j).cells 1)).app (op ⦋a⦌)).app (op ⦋b⦌))
    (g := ((markLeg ((A.obj j).cells 1)).app (op ⦋a⦌)).app (op ⦋b⦌))
    (SSet.const (repointedCell z)) (repointedMarksMap z) (repointedPathMap z)
    (repointedCell_comp_vertexLeg z) (repointedMarks_comp_markLeg z))

/-- The mark of the pinned cell of a cell of objects is the mark of its new object. -/
theorem markOf_repointedPin (z : (((repointed A g).obj j).obj (op (cellIndex n ⦋0⦌ ⦋0⦌))) _⦋0⦌) :
    markOf (pinnedMark ((A.obj j).cells 1)) (repointedPin z) =
      objectMark g j (repointedObject z 0) := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  exact ((congrArg SSet.yonedaEquiv ((hoPullback.mk_snd_assoc _ _ _ _ _ _).trans
    (vertexPower.lift_π _ _))).trans (SSet.yonedaEquiv_const _))

end BraidedDualizability.FramedPart

end

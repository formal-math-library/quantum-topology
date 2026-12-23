/-
The new objects read at the objects of a marked part.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.CellMarks
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedReadingValues
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.ObjectPaths

/-!
# The new objects read at objects

A marked part has at each line vertex a marking, with a path from the vertex to the cell under
its marking. So the new object at which the reading of the marked part points an object lies in
the component of the new object of that object.

## Main results

* `BraidedDualizability.FramedPart.π₀_mk_app_obj_markRowMap`: an object and its row of markings.
* `BraidedDualizability.FramedPart.π₀_mk_markedLabel`: the new object read at an object.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open BraidedDualizability.FramedPointing (line lineMap)

noncomputable section

namespace BraidedDualizability.FramedPart

/-- The index of a line vertex. -/
abbrev lineVertexIndex (n : ℕ) : Fin (n + 2) → SimplexCategory :=
  (sliceFunctor 0 (zeroIndex (n + 2))).obj ⦋0⦌

/-- The index of a face at `⦋0⦌`, as an index of lines. -/
theorem rowIndexHom_markFace_lineIndex (n : ℕ) :
    eqToHom (lineIndex_eq n ⦋0⦌) ≫ rowIndexHom n ⦋0⦌ ≫
        markFace (lineVertexIndex n) (0 : Fin 1) =
      𝟙 (lineVertexIndex n) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- The ends of a family of paths, mapped, are in one component. -/
theorem π₀_mk_app_of_paths {T L K : SSet.{u}} (P : T ⟶ pathSpace L) {f₀ f₁ : T ⟶ L}
    (h₀ : P ≫ pathSpace.ev _ 0 = f₀) (h₁ : P ≫ pathSpace.ev _ 1 = f₁) (F : L ⟶ K) (t : T _⦋0⦌) :
    SSet.π₀.mk ((f₁ ≫ F).app (op ⦋0⦌) t) = SSet.π₀.mk ((f₀ ≫ F).app (op ⦋0⦌) t) := by
  subst h₀ h₁
  have h := congrArg (SSet.mapπ₀ F) (FFT.mapπ₀_ev_zero_eq_one
    (SSet.π₀.mk (P.app (op ⦋0⦌) t)))
  simp only [SSet.mapπ₀_mk] at h
  exact h.symm

section Marks

variable {n : ℕ} {J : Type*} [Category J]

/-- The new objects at an index are the second projection. -/
theorem repointedMarks_app_app (A : J ⥤ NUpleSimplicialSpace.{u} (n + 1)) {Q : J ⥤ SSet.{u}}
    (g : Q ⟶ A ⋙ objectSpace n) (j : J) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    ((repointedMarks A g).app j).app K =
      hoPullback.snd (vertexLegAt A j (op (K.unop 0)) (op fun i => K.unop i.succ))
        ((vertexPower.obj (op (K.unop 0))).map
          (markAt A g j (op fun i => K.unop i.succ))) := by
  refine Eq.trans (b := (hoPullback.snd _ _ ≫ 𝟙 _) ≫ 𝟙 _) rfl ?_
  rw [Category.comp_id, Category.comp_id]
  rfl

/-- The markings at the vertices at an index are those of the change of objects of the rows. -/
theorem markedPartMarks_app_app {B : J ⥤ NUpleSimplicialSpace.{u} (n + 2)}
    {M : J × SimplexCategoryᵒᵖ ⥤ SSet.{u}} (p : M ⟶ rowObjects B) (j : J)
    (K : Fin (n + 2) → SimplexCategory) :
    ((markedPartMarks B p).app j).app (op K) =
      ((repointedMarks (rows B) p).app (j, op (K 0))).app (op fun l => K l.succ) :=
  rfl

/-- The marking of a line vertex is the marked simplex at its vertex. -/
theorem markRowApp_zero {B : J ⥤ NUpleSimplicialSpace.{u} (n + 2)}
    {M : J × SimplexCategoryᵒᵖ ⥤ SSet.{u}} (p : M ⟶ rowObjects B) (j : J) :
    markRowApp B p j (op ⦋0⦌) =
      markedVertexMap (p := p) j ((sliceFunctor 0 (zeroIndex (n + 2))).obj ⦋0⦌) (0 : Fin 1) :=
  congrArg (· ≫ vertexPower.π (op ⦋0⦌) (M.obj (j, op ⦋0⦌)) (0 : Fin 1))
    ((markedPartMarks_app_app p j ((sliceFunctor 0 (zeroIndex (n + 2))).obj ⦋0⦌)).trans
      (repointedMarks_app_app (rows B) p _ _))

/-- The relabelling of the levels `(0, …, 0)` as indices of cells. -/
def rowCellMap (B : J ⥤ NUpleSimplicialSpace.{u} (n + 2)) (j : J) :
    (rowObjects B).obj (j, op ⦋0⦌) ⟶ (((B.obj j).cells 1) _⦋0⦌) _⦋0⦌ :=
  (B.obj j).map (rowIndexHom n ⦋0⦌).op

variable {B : J ⥤ NUpleSimplicialSpace.{u} (n + 2)} {M : J × SimplexCategoryᵒᵖ ⥤ SSet.{u}}
  (p : M ⟶ rowObjects B) (j : J)

/-- The line cell of the face of a line vertex is the vertex below it. -/
theorem markedFaceMap_comp_lineCell :
    markedFaceMap (p := p) j (lineVertexIndex n) (0 : Fin 1) ≫ rowCellMap B j ≫
        lineCell (B.obj j) 0 =
      ((markedPartι B p).app j).app (op (lineVertexIndex n)) := by
  refine (Category.assoc _ _ _).trans ((congrArg (((markedPartι B p).app j).app _ ≫ ·) ?_).trans
    (Category.comp_id _))
  exact ((congrArg (_ ≫ ·) ((B.obj j).map_comp _ _).symm).trans
    ((B.obj j).map_comp _ _).symm).trans
      ((congrArg (fun t => (B.obj j).map t.op) (rowIndexHom_markFace_lineIndex n)).trans
        ((B.obj j).map_id _))

/-- A map sends the face and the marking of a line vertex to one component. -/
theorem π₀_mk_app_markRowApp {K : SSet.{u}} (F : (rowObjects B).obj (j, op ⦋0⦌) ⟶ K)
    (w : (((markedPart B p).obj j).obj (op (lineVertexIndex n))) _⦋0⦌) :
    SSet.π₀.mk ((markRowApp B p j (op ⦋0⦌) ≫ p.app (j, op ⦋0⦌) ≫ F).app (op ⦋0⦌) w) =
      SSet.π₀.mk ((markedFaceMap (p := p) j (lineVertexIndex n) (0 : Fin 1) ≫ F).app
        (op ⦋0⦌) w) := by
  refine Eq.trans ?_ (π₀_mk_app_of_paths (markPathMap (p := p) j (lineVertexIndex n) (0 : Fin 1))
    (markPathMap_zero j (lineVertexIndex n) (0 : Fin 1))
    (markPathMap_one j (lineVertexIndex n) (0 : Fin 1)) F w)
  exact congrArg (fun r : _ ⟶ K => SSet.π₀.mk (r.app (op ⦋0⦌) w))
    ((congrArg (· ≫ p.app (j, op ⦋0⦌) ≫ F) (markRowApp_zero p j)).trans
      (Category.assoc _ _ _).symm)

/-- The line vertex of a vertex of the rows at `(0, …, 0)`. -/
def rowLineMap : (rowObjects B).obj (j, op ⦋0⦌) ⟶
    ((B.obj j).slice 0 (zeroIndex (n + 2))) _⦋0⦌ :=
  rowCellMap B j ≫ lineCell (B.obj j) 0

/-- The line vertex under a marked one. -/
def markedLineMap : (((markedPart B p).obj j).slice 0 (zeroIndex (n + 2))) _⦋0⦌ ⟶
    ((B.obj j).slice 0 (zeroIndex (n + 2))) _⦋0⦌ :=
  ((markedPartι B p).app j).app (op (lineVertexIndex n))

/-- **A map of line vertices sends the marking of a line vertex to the component of the image of
the vertex.** -/
theorem π₀_mk_app_markRowApp_line {K : SSet.{u}}
    (ψ : ((B.obj j).slice 0 (zeroIndex (n + 2))) _⦋0⦌ ⟶ K)
    (w : ((((markedPart B p).obj j).slice 0 (zeroIndex (n + 2))) _⦋0⦌) _⦋0⦌) :
    SSet.π₀.mk ((markRowApp B p j (op ⦋0⦌) ≫ p.app (j, op ⦋0⦌) ≫ rowLineMap j ≫ ψ).app
        (op ⦋0⦌) w) =
      SSet.π₀.mk ((markedLineMap p j ≫ ψ).app (op ⦋0⦌) w) := by
  refine (π₀_mk_app_markRowApp p j (rowLineMap j ≫ ψ) w).trans
    (congrArg (fun t : _ ⟶ K => SSet.π₀.mk (t.app (op ⦋0⦌) w)) ?_)
  refine Eq.trans ?_ (congrArg (· ≫ ψ) (markedFaceMap_comp_lineCell p j))
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ ψ) rfl))

variable {hC : IsSegalSpace (((markedPart B p).obj j).slice 0 (zeroIndex (n + 2)))}

/-- The line vertex under an object of the first direction of a marked part. -/
def markedLineVertex (b : HoPoint hC) : (((B.obj j).slice 0 (zeroIndex (n + 2))) _⦋0⦌) _⦋0⦌ :=
  (markedLineMap p j).app (op ⦋0⦌) b.point

/-- An object and its row of markings have line vertices in one component of any map. -/
theorem π₀_mk_app_obj_markRowMap {hM : IsSegalSpace (markRow M j)} {K : SSet.{u}}
    (ψ : ((B.obj j).slice 0 (zeroIndex (n + 2))) _⦋0⦌ ⟶ K) (b : HoPoint hC) :
    SSet.π₀.mk (ψ.app (op ⦋0⦌) ((rowLineMap j).app (op ⦋0⦌) ((p.app (j, op ⦋0⦌)).app (op ⦋0⦌)
        ((HoPoint.map (hZ' := hM) (markRowMap B p j)).obj b).point))) =
      SSet.π₀.mk (ψ.app (op ⦋0⦌) (markedLineVertex p j b)) :=
  π₀_mk_app_markRowApp_line p j ψ b.point

end Marks

section Repointed

variable {n : ℕ} {J : Type*} [Category J] {A : J ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  {Q : J ⥤ SSet.{u}} (g : Q ⟶ A ⋙ objectSpace (n + 1)) {j : J}

/-- The new object of the line vertex of a cell is that of the cell. -/
theorem lineMark_app_lineCell
    (z : (((((repointed A g).obj j).cells 1) _⦋0⦌) _⦋0⦌) _⦋0⦌) :
    (lineMark g j).app (op ⦋0⦌) ((lineCell ((repointed A g).obj j) 0).app (op ⦋0⦌) z) =
      repointedObject (g := g) (a := 0) (b := 0) z (0 : Fin 1) := by
  refine (congrArg (fun t : _ ⟶ Q.obj j => t.app (op ⦋0⦌) z) (?_ :
    lineCell ((repointed A g).obj j) 0 ≫ lineMark g j =
      repointedObjectMap (g := g) (0 : Fin 1)))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (@IsIso.hom_inv_id _ _ _ _ _ (isIso_lineCell ((repointed A g).obj j) 0))).trans
      (Category.id_comp _))

end Repointed

section Reading

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e} {hA : ∀ m, IsNUpleSegal (A.obj m)}
  {m : SegalGamma} [SSet.KanComplex (Q.obj m)] {hC : IsSegalSpace (markedLine (τ := τ) hA m)}

omit [SSet.KanComplex (Q.obj m)] in
/-- The marked vertex of a vertex of the rows is that of its cell. -/
theorem lineMark_app_rowLineMap
    (x : (simplices (rowObjects (repointed A (pointingTarget τ)))).obj ((m, op ⦋0⦌), op ⦋0⦌)) :
    (lineMark (pointingTarget τ) m).app (op ⦋0⦌)
        ((rowLineMap (B := repointed A (pointingTarget τ)) m).app (op ⦋0⦌) x) =
      repointedObject (rowCell x) (0 : Fin 1) :=
  lineMark_app_lineCell (pointingTarget τ) (rowCell x)

/-- **The new object read at an object lies in the component of that of the object.** -/
theorem π₀_mk_markedLabel (b : HoPoint hC) :
    SSet.π₀.mk (markedLabel b) =
      SSet.π₀.mk ((lineMark (pointingTarget τ) m).app (op ⦋0⦌)
        (markedLineVertex (markingsProj (readingMarks (τ := τ) hA)) m b)) :=
  (congrArg SSet.π₀.mk (lineMark_app_rowLineMap
    ((rowFunctor hA m hC).obj b).point.1).symm).trans
      (π₀_mk_app_obj_markRowMap (markingsProj (readingMarks hA)) m
        (lineMark (pointingTarget τ) m) b)

end Reading

section Vertex

variable {n : ℕ} {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  {M : SegalGamma × SimplexCategoryᵒᵖ ⥤ SSet.{u}} (p : M ⟶ rowObjects B)
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} (ι : D ⟶ markedPart B p) {m : SegalGamma}
  {hD : IsSegalSpace (line D m)}
  {hC : IsSegalSpace (((markedPart B p).obj m).slice 0 (zeroIndex (n + 2)))}

/-- The image of an object over a marked part is the line vertex of its image there. -/
theorem lineMap_app_point_eq_markedLineVertex (b : HoPoint hD) :
    ((lineMap (ι ≫ markedPartι B p) m).app (op ⦋0⦌)).app (op ⦋0⦌) b.point =
      markedLineVertex p m ((HoPoint.map (hZ' := hC) (lineMap ι m)).obj b) :=
  rfl

end Vertex

section Object

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {Q : SegalGamma ⥤ SSet.{u}}
  (g : Q ⟶ A ⋙ objectSpace (n + 1)) {M : SegalGamma × SimplexCategoryᵒᵖ ⥤ SSet.{u}}
  (p : M ⟶ rowObjects (repointed A g)) {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  (ι : D ⟶ markedPart (repointed A g) p) {m : ℕ} {hD : IsSegalSpace (line D (m : SegalGamma))}
  {hC : IsSegalSpace (((markedPart (repointed A g) p).obj m).slice 0 (zeroIndex (n + 2)))}

/-- The new object of an object over a marked part is that of the marked line vertex of its
image. -/
theorem objectNew_markedPartι (b : HoPoint hD) :
    objectNew g (ι ≫ markedPartι (repointed A g) p) b.point =
      (lineMark g (m : SegalGamma)).app (op ⦋0⦌) (markedLineVertex p (m : SegalGamma)
        ((HoPoint.map (hZ' := hC) (lineMap ι (m : SegalGamma))).obj b)) :=
  congrArg ((lineMark g (m : SegalGamma)).app (op ⦋0⦌))
    (lineMap_app_point_eq_markedLineVertex p ι b)

end Object

end BraidedDualizability.FramedPart

end

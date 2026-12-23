/-
The faces of a cell of a marked part as restricted cells.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.CellMarks
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.ReadingClass

/-!
# Faces of marked cells

At an index of cells the face of a point of a marked part at a vertex of the second direction is,
relabelled as a cell, the restriction of the cell under the point to that vertex. The marking of
the face is a simplex of the levels `(a, 0, …, 0)` over it.

* `BraidedDualizability.FramedPart.rowIndex_markedFaceMap`: the face.
* `BraidedDualizability.FramedPart.rowCell_cellMark`: the cell of the marking of the face.
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace BraidedDualizability.FramedPart

/-- Two restrictions in turn after a map are the restriction along the composite. -/
theorem restrict_face {m : ℕ} (Z : NUpleSimplicialSpace.{u} m) {a b c : Fin m → SimplexCategory}
    (s : c ⟶ b) (r : b ⟶ a) (t : c ⟶ a) (e : s ≫ r = t) {W : SSet.{u}} (f : W ⟶ Z.obj (op a))
    (w : W _⦋0⦌) :
    (Z.map s.op).app (op ⦋0⦌) ((f ≫ Z.map r.op).app (op ⦋0⦌) w) =
      (Z.map t.op).app (op ⦋0⦌) (f.app (op ⦋0⦌) w) := by
  subst e
  rw [op_comp, Z.map_comp]
  rfl

/-- The face at a vertex, relabelled as an index of cells. -/
theorem rowIndexHom_comp_markFace {n : ℕ} (a b : ℕ) (v : Fin (b + 1)) :
    rowIndexHom n ⦋a⦌ ≫ markFace (cellIndex n ⦋a⦌ ⦋b⦌) v =
      cellIndexMap n (𝟙 ⦋a⦌) (SimplexCategory.const ⦋0⦌ ⦋b⦌ v) := by
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  · rfl
  · rfl
  · exact SimplexCategory.isTerminalZero.hom_ext _ _

section
variable {n : ℕ} {J : Type w} [Category.{v} J] {A : J ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  {Q : J ⥤ SSet.{u}} {g : Q ⟶ A ⋙ objectSpace (n + 1)}
  {M : J × SimplexCategoryᵒᵖ ⥤ SSet.{u}} {p : M ⟶ rowObjects (repointed A g)} {j : J} {a b : ℕ}

/-- **The face at a vertex is the restricted cell under the point.** -/
theorem rowIndex_markedFaceMap
    (w : (((markedPart (repointed A g) p).obj j).obj (op (cellIndex n ⦋a⦌ ⦋b⦌))) _⦋0⦌)
    (v : Fin (b + 1)) :
    (((repointed A g).obj j).map (rowIndexHom n ⦋a⦌).op).app (op ⦋0⦌)
        ((markedFaceMap (p := p) j (cellIndex n ⦋a⦌ ⦋b⦌) v).app (op ⦋0⦌) w) =
      restrictPoint (𝟙 ⦋a⦌) (SimplexCategory.const ⦋0⦌ ⦋b⦌ v)
        ((((markedPartι (repointed A g) p).app j).app (op (cellIndex n ⦋a⦌ ⦋b⦌))).app
          (op ⦋0⦌) w) :=
  restrict_face ((repointed A g).obj j) (rowIndexHom n ⦋a⦌) _ _
    (rowIndexHom_comp_markFace a b v)
    (((markedPartι (repointed A g) p).app j).app (op (cellIndex n ⦋a⦌ ⦋b⦌))) w

end

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e}
  {M : SegalGamma × SimplexCategoryᵒᵖ ⥤ SSet.{u}}
  {p : M ⟶ rowObjects (repointed A (pointingTarget τ))} (hp : ∀ x, IsCovering (p.app x))
  {m : SegalGamma} {a b : ℕ}

/-- **The cell of the marking of a face is the restricted cell under the point.** -/
theorem rowCell_cellMark
    (w : (((markedPart (repointed A (pointingTarget τ)) p).obj m).obj
      (op (cellIndex n ⦋a⦌ ⦋b⦌))) _⦋0⦌) (v : Fin (b + 1)) :
    rowCell ((p.app (m, op ⦋a⦌)).app (op ⦋0⦌)
        (cellMark (K := cellIndex n ⦋a⦌ ⦋b⦌) hp w v)) =
      restrictPoint (𝟙 ⦋a⦌) (SimplexCategory.const ⦋0⦌ ⦋b⦌ v)
        ((((markedPartι (repointed A (pointingTarget τ)) p).app m).app
          (op (cellIndex n ⦋a⦌ ⦋b⦌))).app (op ⦋0⦌) w) :=
  (congrArg _ (app_cellMark (K := cellIndex n ⦋a⦌ ⦋b⦌) hp w v)).trans (rowIndex_markedFaceMap w v)

end BraidedDualizability.FramedPart

end

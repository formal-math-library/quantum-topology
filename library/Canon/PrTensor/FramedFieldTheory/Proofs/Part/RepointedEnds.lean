/-
Top cells inside a change of objects and their ends.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.DualsPart
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedArrows
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedNaturality
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.ThreeCellValues

/-!
# Top cells inside a change of objects

A cell of dimension three of a change of objects is that of a cell between two arrows between
arrows between the images of its new objects, and the edges at an end of that cell give the
2-cells at that end.

## Main results

* `BraidedDualizability.FramedPart.exists_repointed_lift`: the lift.
* `BraidedDualizability.FramedPart.π₀_repointedSquare_eq`: the ends.
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace
open CobordismGeneral.Algebras
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace BraidedDualizability.FramedPart

variable {J : Type w} [Category.{v} J] {A : J ⥤ NUpleSimplicialSpace.{u} 4} {Q : J ⥤ SSet.{u}}
  (g : Q ⟶ A ⋙ objectSpace 3) (j : J)

/-- The index of arrows between arrows between arrows, after the first. -/
abbrev cubeTail : Fin 3 → SimplexCategory :=
  (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1))

/-- The tail of the index of 2-cells to an end of a 3-cell. -/
abbrev endTail (i : Fin 2) : squareTail 2 ⟶ cubeTail :=
  squareTailHom 2 ≫ (consFunctor 2).map (Prod.mkHom (𝟙 ⦋1⦌) (FFT.endHom 1 i))

/-- The index map from the 2-cells to an end of a 3-cell. -/
abbrev endIndex (i : Fin 2) : cellIndex 2 ⦋1⦌ ⦋1⦌ ⟶ (consFunctor 3).obj (⦋1⦌, cubeTail) :=
  fun l => Fin.cases (𝟙 _) (fun l => endTail i l) l

/-- An edge at an end of a cell between arrows lies, inside a change of objects, in the component
of that end of the cell. -/
theorem π₀_repointedSquare_eq (q : Fin 2 → (Q.obj j) _⦋0⦌)
    {c c' : ((A.obj j).homSpace (markedEnd g j (q 0)) (markedEnd g j (q 1))).Obj}
    (z : ((((A.obj j).homSpace (markedEnd g j (q 0)) (markedEnd g j (q 1))).homSpace c c').obj
      (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))) _⦋0⦌) (i : Fin 2)
    {s : (((A.obj j).homSpace (markedEnd g j (q 0)) (markedEnd g j (q 1))).zeroSlice _⦋1⦌) _⦋0⦌}
    (hs : SSet.π₀.mk s = SSet.π₀.mk (arrowVertex
      (((((A.obj j).homSpace (markedEnd g j (q 0)) (markedEnd g j (q 1))).homSpace c c').map
        (FFT.endHom 1 i).op).app (op ⦋0⦌) z))) :
    SSet.π₀.mk (repointedSquare g j q s) =
      SSet.π₀.mk ((((repointed A g).obj j).map (endIndex i).op).app (op ⦋0⦌)
        ((repointedArrow g j q (op cubeTail)).app (op ⦋0⦌)
          (((homSpaceArrow _ c c').app
            (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌) z))) := by
  let H := (A.obj j).homSpace (markedEnd g j (q 0)) (markedEnd g j (q 1))
  have e₂ : arrowVertex (((H.homSpace c c').map (FFT.endHom 1 i).op).app (op ⦋0⦌) z) =
      (H.map ((consFunctor 2).map (Prod.mkHom (𝟙 ⦋1⦌) (FFT.endHom 1 i))).op).app (op ⦋0⦌)
        (((homSpaceArrow _ c c').app
          (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌) z) :=
    congrArg (fun t => t.app (op ⦋0⦌) z)
      ((homSpaceArrow H c c').naturality (FFT.endHom 1 i).op)
  refine (π₀_mk_app_eq (repointedArrow g j q (op (squareTail 2)))
    ((π₀_mk_app_eq (H.map (squareTailHom 2).op) (hs.trans (congrArg SSet.π₀.mk e₂))).trans
      (congrArg SSet.π₀.mk (map_app_map_app H _ _ _)))).trans (congrArg SSet.π₀.mk ?_)
  rw [repointed_map_eq]
  exact (repointedArrow_map g j q (op cubeTail) (endTail i).op _).symm

/-- A cell of dimension three of a change of objects is that of a cell between arrows between
arrows between the images of its new objects. -/
theorem exists_repointed_lift (hX : IsNFoldSegal (A.obj j))
    (a : (((repointed A g).obj j).obj (op ((consFunctor 3).obj (⦋1⦌, cubeTail)))) _⦋0⦌) :
    ∃ (q : Fin 2 → (Q.obj j) _⦋0⦌)
      (c c' : ((A.obj j).homSpace (markedEnd g j (q 0)) (markedEnd g j (q 1))).Obj)
      (z : ((((A.obj j).homSpace (markedEnd g j (q 0)) (markedEnd g j (q 1))).homSpace c c').obj
        (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))) _⦋0⦌),
      (repointedArrow g j q (op cubeTail)).app (op ⦋0⦌)
        (((homSpaceArrow _ c c').app
          (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌) z) = a := by
  let q := fun v : Fin 2 => (hoPullback.snd _ _ ≫ vertexPower.π (op ⦋1⦌) (Q.obj j) v).app (op ⦋0⦌)
    (show (hoPullback (vertexLegAt A j (op ⦋1⦌) (op cubeTail))
      ((vertexPower.obj (op ⦋1⦌)).map (markAt A g j (op cubeTail)))) _⦋0⦌ from a)
  obtain ⟨w, hw⟩ := exists_repointedArrow_eq g j q (op cubeTail) a fun _ => rfl
  obtain ⟨c, c', z, hz⟩ := exists_homSpace_lift_of_isNFoldSegal (hX.homSpace _ _)
    ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)) w
  exact ⟨q, c, c', z, by rw [← hw, ← hz]⟩

end BraidedDualizability.FramedPart

end

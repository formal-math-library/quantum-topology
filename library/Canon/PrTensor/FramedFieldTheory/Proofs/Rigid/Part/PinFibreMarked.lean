/-
The points over the pins are marked by their labels.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.FibreVertices
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.FibreWitness

/-!
# The marks of the points over the pins

The markings over objects are unique, so the labelled pins with a marked cell over their pointed
cells, with no part imposed, are marked by their labels too.

* `BraidedDualizability.RigidField.isMarked_pinFibre`

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
  PrTensor
open CobordismLow.DimensionTwo.DualPart CobordismProgram.Noncompact

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k} (hA : IsSymmetricMonoidal A)
  (θ : labelledPins (endMark P hP R) ⟶
    ((repointed (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R))).obj (1 : ℕ)).cells 1)

/-- **The points over the pins are marked by their labels.** -/
theorem isMarked_pinFibre : IsMarked (pinFibreMark hA θ) := by
  have hB : IsSymmetricMonoidal (repointed (n := 2 + 1) A (pointingTarget (pointSpaceι P hP R))) :=
    isSymmetricMonoidal_pointed hA
  have hM := isNUpleSegal_markedSpace (P := P) (hP := hP) (R := R) (hA := hA)
  have h : IsMarked (fibreMark (labelMark (endMark P hP R)) θ (spaceCellsMap P hP R hA)) :=
    isMarked_hoPullbackRows
      (isMarked_labelledPins (o := endMark P hP R) (cellsRows (fun m => (hA.1 m).1) _)
        (cellsColumns (fun m => (hA.1 m).1) _))
      (fun a => hM.isSegalSpace_cells_row (by omega) a)
      (fun b => hM.isSegalSpace_cells_column one_pos (by omega) b)
      (fun a => (hB.1 (1 : ℕ)).1.isSegalSpace_cells_row (by omega) a)
      (fun b => (hB.1 (1 : ℕ)).1.isSegalSpace_cells_column one_pos (by omega) b)
      isWeakEquivalence_spaceCellsMap_zero
  with_reducible exact h

end BraidedDualizability.RigidField

end

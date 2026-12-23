/-
Arrows between the images of two points, in the pointed space.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.Predicates
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.FibreHom
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.WitnessLaws

/-!
# Arrows between the images of two points, in the pointed space

The arrows between the objects under two points map to the first level of the pointed space.

* `BraidedDualizability.RigidField.pointedHom`: the map.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink CobordismProgram.Noncompact
open CobordismGeneral.Algebras

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k}

variable (P hP R) in
/-- **The arrows between the objects under two points, in the pointed space.** -/
def pointedHom (q : Fin 2 → ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌) :
    (A.obj (1 : ℕ)).homSpace (markedEnd (pointSpaceTarget P hP R) (1 : ℕ) (q 0))
        (markedEnd (pointSpaceTarget P hP R) (1 : ℕ) (q 1)) ⟶
      ((pointed P hP R).obj (1 : ℕ)).curry.obj (op ⦋1⦌) :=
  repointedHom (pointSpaceTarget P hP R) (1 : ℕ) q

/-- It is the arrows inside the change of objects. -/
theorem pointedHom_app (q : Fin 2 → ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌)
    (K : (Fin 3 → SimplexCategory)ᵒᵖ) :
    (pointedHom P hP R q).app K = repointedArrow (pointSpaceTarget P hP R) (1 : ℕ) q K := by
  unfold pointedHom
  rfl

/-- The object under a new object has the end of the point for mark. -/
theorem markedObj_markedEnd_endMark (q₀ : ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌) :
    markedObj P.complete (markedEnd (pointSpaceTarget P hP R) (1 : ℕ) q₀) =
      (⟨endMark P hP R q₀⟩ : levelHomotopyBicat P.complete.1.1) :=
  congrArg MarkedBicat.mk
    ((levelObject_markedEnd _ _ q₀).trans (objectMark_pointSpaceTarget q₀))

end BraidedDualizability.RigidField

end

/-
The classes of marked cells obey the laws of a part.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.Closure
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.MarkedInvariance
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.MarkedSegal
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.PartRange

/-!
# The laws of the classes of marked cells

Valid marked 1-cells and good marked 2-cells depend on components only, compose, and are tested
at the Segal maps, so they cut out a part of the marked space.

* `BraidedDualizability.RigidField.cellLaws_markedSpace`: the laws.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DualLink

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k} {hA : IsSymmetricMonoidal A}

/-- **The classes of marked cells obey the laws of a part.** -/
theorem cellLaws_markedSpace (hC : Closed P (markedComparison P.complete) R) :
    CellLaws (markedSpace P hP R hA) (validMarked P hP R hA) (goodMarked P hP R hA) :=
  ⟨validMarked_congr, goodMarked_congr, arr_comp_of_arrCell hC.validMarked_comp,
    square_comp_zero_of_squareCell hC.goodMarked_comp_zero,
    square_comp_one_of_squareCell hC.goodMarked_comp_one,
    fun _ z h φ => mem_validMarked_of_segal hC z h φ,
    fun _ z h φ => mem_goodMarked_of_segal hC z h φ⟩

end BraidedDualizability.RigidField

end

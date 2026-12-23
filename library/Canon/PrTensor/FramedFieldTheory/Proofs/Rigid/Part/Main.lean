/-
The part of a presented space over cp-rigid braided tensor categories.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.Assembly
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.HomFibreCells
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.MarkedLaws
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.MarkedUnits
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.Object
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.OneAdjoints
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.PartObjectDuals
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.PartPointings
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.PartRange
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.PointProducts
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.ReadingValid
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.TwoCellAdjoints

/-!
# The rigid part

In a space presented as `BrTens` the valid marked 1-cells and the good marked 2-cells over
`RigidBrTens` cut out a symmetric monoidal part of the marked space of pointed cells. It has duals
below the top dimension, lies over labels of `RigidBrTens`, and has an object at every cp-rigid
braided tensor category.

* `BraidedDualizability.FFT.exists_rigidPart`: the part.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe u

open CategoryTheory Bicategory Simplicial Opposite MonoidalCategory HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DualLink
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.FFT

open Reading LevelOne FramedPart RigidField FFTEngine

/-- **The rigid part**: a part of a presented space with duals, over labels of `RigidBrTens`, with
an object equivalent to each cp-rigid braided tensor category. -/
theorem exists_rigidPart {k : Type u} [Field k] (A : Diagram.{u + 1} 4)
    (P : BrTensPresentation (⊤ : SubBrTens k) A) (e : (A.obj (0 : ℕ)).Obj)
    (hA : IsSymmetricMonoidalComplete A) (hP : BrTensPresentation.IsStrictAtUnitTwo P e)
    (S : SubBrTens k) (hS : S.IsRigidBrTens) (X : BrTensCat k) (hX : IsCpRigid k X.carrier) :
    ∃ (D : Diagram.{u + 1} 4) (F : D ⟶ A) (x : (D.obj (1 : ℕ)).Obj),
      IsSymmetricMonoidal (trunc D) ∧ HasDuals (trunc D) ∧ IsBrTensPartMap P S F ∧
        IsEquivalentObj (A.obj (1 : ℕ)) (objMap (F.app (1 : ℕ)) x) (P.obj ⟨X, trivial⟩) := by
  have hC : Closed P (markedComparison P.complete) S :=
    closed_of_isRigidBrTens (fun x y => essSurj_markedHom P.complete x y) hS
  have L := cellLaws_markedSpace (hP := hP) (hA := hA.1) hC
  have hU := cellUnits_markedSpace (hP := hP) (hA := hA.1) hC
  refine exists_rigidPart_of_classes hP hS hA.1 L (fun D ι hD hinc hrange => ?_) X hX
  have hB : IsSymmetricMonoidal (pointed P hP S) :=
    isSymmetricMonoidal_repointed hA.1 (kanComplex_pointSpace P hP S hA.1)
      (isWeakEquivalence_pointSpace P hP S hA.1 (isPointAt_of_segal hP))
  have hgood := exists_homFibrePointings_part ι hD hinc hrange L hU
  refine ⟨?_, ?_, ?_, fun Y hY => ?_⟩
  · exact exists_exactPairing_markedPart hD hS (fun m K => ⟨hinc m K, hrange m K⟩) L hU
      (have := kanComplex_pointSpace P hP S hA.1; readsValid_markedSpace hC)
  · intro j hj hj'
    obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
    · exact admitsAdjointCells_rigid_one hC (CarrierClosed.of_rigid hS) ι hD hinc hrange L hU
    · exact admitsAdjointCells_two_rigidPart hS hB hD (ι ≫ markedSpaceι P hP S hA.1)
        (pointedHom P hP S) pointedHom_app
        (fun q => injectiveOnCells_fullOnCells_cellsMap_arrowFibreFst hB ι (hinc _)
          (hrange _) _ q) hgood
  · intro b
    obtain ⟨F, hF⟩ : ∃ F : D ⟶ pointed P hP S, F = ι ≫ markedSpaceι P hP S hA.1 := ⟨_, rfl⟩
    rw [← hF] at hgood ⊢
    exact exists_three_rigidPart hS hB hD F (pointedHom P hP S) pointedHom_app
      (fun q => (hgood q).imp fun _ h => h.imp fun _ h => h.imp fun _ h => ⟨h.1, h.2.1⟩) b
  · exact exists_cellClassesPart_object hA.1 hA (isPointAt_of_segal hP) hU
      (fun K z hz => (hrange _ K z).2 hz) hY

end BraidedDualizability.FFT

end

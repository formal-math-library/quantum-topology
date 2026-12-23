/-
The part of a presented space over BrFus.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Assembly.Parts
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Duals
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Duals.TwoDuals
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.ObjectPairings
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.ThreeValues
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.TopDuals

/-!
# The part over `BrFus`

Over every object of a sub-4-category that is `BrFus` lies an object of a symmetric monoidal part
with all duals, whose cells below dimension four lie over labels of `BrFus`.

* `BraidedDualizability.FFT.exists_brFusPart`: the part.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.21.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink

namespace BraidedDualizability.FFT

open Reading LevelOne FramedPart RigidField

variable {k : Type u} [Field k]

/-- **The part over `BrFus`.** In characteristic zero every object of `BrFus` lies under an
object of a symmetric monoidal part with all duals. -/
theorem exists_brFusPart (A : FFTEngine.Diagram.{u + 1} 4)
    (P : BrTensPresentation (⊤ : SubBrTens k) A)
    (e : (A.obj (0 : ℕ)).Obj) (hA : IsSymmetricMonoidalComplete A)
    (hP : BrTensPresentation.IsStrictAtUnitTwo P e) (h0 : CharZero k)
    (S' : SubBrTens k) (hS' : S'.IsBrFus) (X : BrTensCat k) (hX : S'.obj X) :
    ∃ (D : FFTEngine.Diagram.{u + 1} 4) (F : D ⟶ A) (x : (D.obj (1 : ℕ)).Obj),
      IsSymmetricMonoidal D ∧ HasDuals D ∧ IsBrTensPartMap P S' F ∧
        IsEquivalentObj (A.obj (1 : ℕ)) (objMap (F.app (1 : ℕ)) x) (P.obj ⟨X, trivial⟩) := by
  obtain ⟨D, ι, hι, -, hD⟩ := exists_pointedPart (partLaws_topSet (hP := hP) hA hS') hA.1
  have hr := fun m K => (hι m K).2
  obtain ⟨x, hx⟩ := exists_part_object hr hA (fun i hi => isOneIn_pointLabel hS' i hi)
    (isPointAt_of_segal hP) hX
  have hF := isBrTensPartMap_pointedPart hr (closed_markedComparison hS')
    (exists_three_pointedPart hr hS' hA)
  exact ⟨D, ι ≫ repointedι (n := 2 + 1) A (pointSpaceTarget P hP S'), x, hD,
    hasDuals_pointedPart hι hS' hD
      (admitsAdjoints_one_deloopingSpace hD (exists_exactPairing_pointedPart hD hι
        (DualLabels.hasBopCells_of_isBrFus hS') (partLaws_topSet hA hS')))
      (admitsAdjointCells_homSpace_pointedPart hS' hι hD)
      (admitsAdjointCells_homSpace_homSpace_pointedPart hA hS' (fun K => (hι (1 : ℕ) K).1) hr
        (hD.1 _) hF), hF, hx⟩

end BraidedDualizability.FFT

end

import Canon.PrTensor.Presentation.Proofs.Model4.CompA.CompositePairing
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.HCompositeCrossings

/-!
# The pairing of a horizontal composite

A horizontal composite of centered bimodule categories, on codes, is a pairing of their centred
collages on an edge, which restricts to the pairings of the two composites of central algebras at
the two ends.

## Main definitions

* `BraidedDualizability.BrTensModel.hcompositePairing`: the pairing.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod MonoidalLeftAction MonoidalRightAction
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

attribute [local instance] PrTensor.CentralAlg.leftAction PrTensor.CentralAlg.rightAction
  PrTensor.CenteredBimod.leftAction PrTensor.CenteredBimod.rightAction
  PrTensor.CentralAlg.Composite.monoidal bimoduleCategory Canon.prodLeftAction
  Canon.prodRightAction PrTensor.sectLMonoidal PrTensor.sectRMonoidal
  decodedLeftAct decodedRightAct decodedBimod

variable {k : Type u} [Field k] {A₁ A₂ A₃ : PrTensor.BrTensCat k}
  {C₁ D₁ : PrTensor.CentralAlg A₁ A₂} {C₂ D₂ : PrTensor.CentralAlg A₂ A₃}
  {CC DD : PrTensor.CentralAlg A₁ A₃} {M : PrTensor.CenteredBimod C₁ D₁}
  {N : PrTensor.CenteredBimod C₂ D₂} {cC : PrTensor.CentralAlg.Composite C₁ C₂ CC}
  {cD : PrTensor.CentralAlg.Composite D₁ D₂ DD} {Q : PrTensor.CenteredBimod CC DD}
  (h : PrTensor.CenteredBimod.HComposite M N cC cD Q)

/-- The pairing of centred collages of a horizontal composite. -/
def hcompositePairing :
    CentredPairing (centeredCollage M) (centeredCollage N) (centeredCollage Q) where
  prod := hcompositeProduct h
  left
    | 0 => (compositePairing cC).left 0
    | 1 => (compositePairing cD).left 0
  left_naturality
    | 0 => (compositePairing cC).left_naturality 0
    | 1 => (compositePairing cD).left_naturality 0
  left_tensor
    | 0 => (compositePairing cC).left_tensor 0
    | 1 => (compositePairing cD).left_tensor 0
  left_unit
    | 0 => (compositePairing cC).left_unit 0
    | 1 => (compositePairing cD).left_unit 0
  left_cross {p q} g a m n := by
    fin_cases p <;> fin_cases q <;> (try exact absurd g (by decide))
    · exact (compositePairing cC).left_cross (p := 0) (q := 0) le_rfl a m n
    · exact (congrArg (fun t ↦ _ ≫ _ ≫ t ≫ _) (bimap_curry (hcompositeCode h) _ _)).trans
        (hcompositeCodeLeft_crossing h m n a)
    · exact (compositePairing cD).left_cross (p := 0) (q := 0) le_rfl a m n
  right
    | 0 => (compositePairing cC).right 0
    | 1 => (compositePairing cD).right 0
  right_naturality
    | 0 => (compositePairing cC).right_naturality 0
    | 1 => (compositePairing cD).right_naturality 0
  right_tensor
    | 0 => (compositePairing cC).right_tensor 0
    | 1 => (compositePairing cD).right_tensor 0
  right_unit
    | 0 => (compositePairing cC).right_unit 0
    | 1 => (compositePairing cD).right_unit 0
  right_cross {p q} g e m n := by
    fin_cases p <;> fin_cases q <;> (try exact absurd g (by decide))
    · exact (compositePairing cC).right_cross (p := 0) (q := 0) le_rfl e m n
    · exact (congrArg (fun t ↦ _ ≫ _ ≫ t ≫ _) (bimap_curry (hcompositeCode h) _ _)).trans
        (hcompositeCodeRight_crossing h m n e)
    · exact (compositePairing cD).right_cross (p := 0) (q := 0) le_rfl e m n
  middle
    | 0 => (compositePairing cC).middle 0
    | 1 => (compositePairing cD).middle 0
  middle_naturality
    | 0 => (compositePairing cC).middle_naturality 0
    | 1 => (compositePairing cD).middle_naturality 0
  middle_tensor
    | 0 => (compositePairing cC).middle_tensor 0
    | 1 => (compositePairing cD).middle_tensor 0
  middle_unit
    | 0 => (compositePairing cC).middle_unit 0
    | 1 => (compositePairing cD).middle_unit 0
  middle_cross {p q} g b m n := by
    fin_cases p <;> fin_cases q <;> (try exact absurd g (by decide))
    · exact (compositePairing cC).middle_cross (p := 0) (q := 0) le_rfl b m n
    · exact ((congrArg (fun t ↦ _ ≫ _ ≫ t ≫ _) (bimap_curry (hcompositeCode h) _ _)).trans
        (hcompositeCodeMiddle_crossing h m n b)).trans
        (congrArg (fun t ↦ (_ ≫ t ≫ _) ≫ _) (bimap_curry (hcompositeCode h) _ _).symm)
    · exact (compositePairing cD).middle_cross (p := 0) (q := 0) le_rfl b m n

end BraidedDualizability.BrTensModel

end

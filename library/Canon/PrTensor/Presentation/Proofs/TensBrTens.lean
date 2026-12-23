/-
Dualizability of the Morita theories of tensor and of braided tensor categories.
-/
import Canon.BraidedDualizability.BrTensExistence.Proofs
import Canon.BraidedDualizability.TensExistence.Proofs
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Main
import Canon.PrTensor.Presentation.Statements

/-!
# Dualizability of `Tens` and `BrTens`: the proof

* `PrTensor.exists_tens_isKDualizable_and_exists_brTens_isKDualizable_proved`: `Tens` is
  1-dualizable and `BrTens` is 2-dualizable.
-/

namespace PrTensor

open CategoryTheory HigherCat BraidedDualizability

universe u

/-- `Tens` is 1-dualizable and `BrTens` is 2-dualizable, both existing as presented spaces.

Route: the source gives no proof: it cites Lurie for the dual of an algebra, Scheimbauer and
Gwilliam and Scheimbauer for dualizability in Morita categories, and Haugseng for the categories.
Departure: none of these is used, and no coherence of the presented space is assumed. Tens and
the duals in it are `BraidedDualizability.exists_tens_and_isKDualizable_one_proved`; BrTens is
`BraidedDualizability.exists_brTens_proved`. Its objects have the braiding reverse as dual, with
zigzags invertible as they commute with the labels of braided functors and fix points and
copoints (`BrTensModel.Duals.exists_exactPairing`). Adjoints of 1-morphisms, the two opposites of
a central algebra, reduce to those at the vector spaces
(`BrTensModel.isKDualizable_two_of_vectEnds`), where the loops have adjoints and the paired
1-morphisms universal units and counits (`AdjointOne.exists_adjunctions_out`,
`AdjointOne.exists_adjunctions_in`), together `AdjointOne.isKDualizable_two_of_presentation`. -/
theorem exists_tens_isKDualizable_and_exists_brTens_isKDualizable_proved (k : Type u) [Field k] :
    ((∃ T : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 3,
        IsSymmetricMonoidalComplete T ∧ Nonempty (TensPresentation k T)) ∧
      ∀ T : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 3, IsSymmetricMonoidalComplete T →
        Nonempty (TensPresentation k T) → IsKDualizable 1 T) ∧
      (∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4,
        IsSymmetricMonoidalComplete A ∧ Nonempty (BrTensPresentation (⊤ : SubBrTens k) A)) ∧
        ∀ A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4, IsSymmetricMonoidalComplete A →
          Nonempty (BrTensPresentation (⊤ : SubBrTens k) A) → IsKDualizable 2 A :=
  ⟨exists_tens_and_isKDualizable_one_proved k, exists_brTens_proved k,
    fun _ _ ⟨P⟩ => AdjointOne.isKDualizable_two_of_presentation P⟩

end PrTensor

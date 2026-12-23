/-
The 2-dualizability of a presented BrTens, reduced to adjoints at the unit.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.VectEnds
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reduction.LabelLevels
import Canon.BraidedDualizability.TensExistence.Proofs.Homotopy.Duals
import Canon.PrTensor.Presentation.Proofs.Duals.Dual

/-!
# Dualizability of a presented `BrTens` from adjoints at `Vect`

* `BraidedDualizability.BrTensModel.isKDualizable_two_of_vectEnds`: a space presented as
  `BrTens` is 2-dualizable when the labelled 1-morphisms out of and into `Vect` have both
  adjoints.
-/

namespace BraidedDualizability.BrTensModel

open CategoryTheory MonoidalCategory HigherCat HigherCat.Bridge PrTensor
open CobordismLow.DimensionTwo.DualPart BraidedDualizability.Reading
open scoped Bicategory

universe v u

variable {k : Type u} [Field k]

/-- A space presented as `BrTens` is 2-dualizable when every labelled 1-morphism out of or into
`Vect` has both adjoints, its objects having duals. -/
theorem isKDualizable_two_of_vectEnds {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
    (P : BrTensPresentation (⊤ : SubBrTens k) A)
    (hOut : ∀ {Y : (⊤ : SubBrTens k).Obj}
      (f : (⟨⟨BrTensCat.vect k, trivial⟩⟩ : (oneLabels P).Bicat (oneComparison P)) ⟶ ⟨Y⟩),
        (∃ g, Nonempty (f ⊣ g)) ∧ ∃ g, Nonempty (g ⊣ f))
    (hIn : ∀ {X : (⊤ : SubBrTens k).Obj}
      (f : (⟨X⟩ : (oneLabels P).Bicat (oneComparison P)) ⟶ ⟨⟨BrTensCat.vect k, trivial⟩⟩),
        (∃ g, Nonempty (f ⊣ g)) ∧ ∃ g, Nonempty (g ⊣ f)) :
    IsKDualizable 2 A := by
  have dual := Duals.exists_exactPairing P
  refine ⟨admitsAdjoints_one_deloopingSpace P.monoidal.1 dual, fun j hj hj' => ?_⟩
  obtain rfl : j = 1 := by omega
  exact (admitsAdjointCells_one_of_vectEnds P dual (exists_adjunctions_oneBicat P hOut)
    (exists_adjunctions_oneBicat P hIn)).admitsAdjoints fun m => P.complete.2.1 m.unop

end BraidedDualizability.BrTensModel

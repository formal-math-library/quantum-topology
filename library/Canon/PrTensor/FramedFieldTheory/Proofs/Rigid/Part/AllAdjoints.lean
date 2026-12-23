/-
Adjoints of all 1-morphisms of the pinned cells of a presented space.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.PairAdjointCells
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Main

/-!
# Adjoints of all 1-morphisms of a presented space of braided tensor categories

In a space presented by all braided tensor categories every 1-cell has adjoints up to paths, so
every 1-morphism of the homotopy bicategory of pinned 1- and 2-cells has a right and a left
adjoint.

* `BraidedDualizability.RigidField.admitsAdjointCells_one`: the 1-cells.
* `BraidedDualizability.RigidField.exists_adjunctions_levelHomotopyBicat`: the 1-morphisms.
-/

noncomputable section

universe v u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

namespace BraidedDualizability.RigidField

open Reading LevelOne

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  (P : BrTensPresentation (⊤ : SubBrTens k) A)

include P in
/-- The 1-cells of a space presented by all braided tensor categories have adjoints. -/
theorem admitsAdjointCells_one : AdmitsAdjointCells ((A.obj (1 : ℕ)).cells 1) :=
  admitsAdjointCells_one_of_vectEnds P (BrTensModel.Duals.exists_exactPairing P)
    (exists_adjunctions_oneBicat P (AdjointOne.exists_adjunctions_vect_out P))
    (exists_adjunctions_oneBicat P (AdjointOne.exists_adjunctions_vect_in P))

/-- Every 1-morphism of the homotopy bicategory of a space presented by all braided tensor
categories has a right and a left adjoint. -/
theorem exists_adjunctions_levelHomotopyBicat {a b : levelHomotopyBicat P.complete.1.1}
    (f : a ⟶ b) : (∃ g, Nonempty (f ⊣ g)) ∧ ∃ g, Nonempty (g ⊣ f) :=
  exists_adjunctions_of_hasAdjointCells
    (hrows := fun a => P.complete.1.1.isSegalSpace_cells_row (by omega) a)
    (hcols := fun b => P.complete.1.1.isSegalSpace_cells_column one_pos (by omega) b)
    (isCompleteSegalSpace_oneCells_two P.complete) rfl (admitsAdjointCells_one P _)

end BraidedDualizability.RigidField

end

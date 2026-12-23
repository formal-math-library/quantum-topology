/-
Duals of a part in all degrees.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.DualsPart

/-!
# Duals of a part in all degrees

A symmetric monoidal n-fold Segal space whose delooping has adjoints for 1-morphisms and whose
cells of every degree below `n` have adjoints up to paths has duals: no completeness is needed.

## Main results

* `BraidedDualizability.FramedPart.hasDuals_of_cells`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.FramedPart

variable {n : ℕ}

/-- Adjoints in the delooping and adjoints up to paths of all higher cells are duals. -/
theorem hasDuals_of_cells {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}
    (hD : IsSymmetricMonoidal D) (h₀ : AdmitsAdjoints 1 (deloopingSpace D))
    (h : ∀ j, 0 < j → j ≤ n + 1 → AdmitsAdjointCells ((D.obj (1 : ℕ)).cells j)) :
    HasDuals D := by
  have kD : ∀ m K, SSet.KanComplex ((D.obj m).obj K) :=
    fun m K => (hD.1 m).1.kanComplex_obj 0 K.unop
  exact ⟨h₀, fun j hj hjn =>
    AdmitsAdjointCells.admitsAdjoints (kD _) (h j hj (Nat.le_of_lt_succ hjn))⟩

end BraidedDualizability.FramedPart

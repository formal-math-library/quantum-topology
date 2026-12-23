/-
Duals of a part from exact pairings.
-/
import Canon.BraidedDualizability.TensExistence.Proofs.Homotopy.Duals
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.DualsPart

/-!
# Duals of a part from exact pairings

When every object of the monoidal category on points of a symmetric monoidal n-fold Segal space,
complete or not, is in an exact pairing and its cells of every degree below the top have adjoints
up to paths, its truncation has duals.

## Main results

* `BraidedDualizability.FramedPart.hasDuals_truncation_of_exactPairings`
-/

universe u

open CategoryTheory Opposite Simplicial HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
  MonoidalCategory
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.FramedPart

variable {n : ℕ} {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}

/-- Exact pairings of all objects and adjoints up to paths of the cells of the degrees below the
top give duals of the truncation, which is symmetric monoidal. -/
theorem hasDuals_truncation_of_exactPairings (hD : IsSymmetricMonoidal D)
    (h₀ : letI := (segalDiagram_hoPointsDiagram hD).monoidalCategory
      ∀ x : gammaLevel (hoPointsDiagram hD) 1, ∃ y, Nonempty (ExactPairing x y))
    (h : ∀ j, 0 < j → j ≤ n → AdmitsAdjointCells ((D.obj (1 : ℕ)).cells j)) :
    IsSymmetricMonoidal (D ⋙ truncation (n + 1) 1) ∧
      HasDuals (D ⋙ truncation (n + 1) 1) :=
  ⟨⟨fun m => isNFoldSegal_truncation (hD.1 m), fun m _ => hD.2 m _⟩,
    FFTEngine.hasDuals_truncation_of_isKDualizable (Nat.le_add_left 1 n)
      ⟨admitsAdjoints_one_deloopingSpace hD h₀, fun j hj hjn =>
        AdmitsAdjointCells.admitsAdjoints (fun K => (hD.1 _).1.kanComplex_obj 0 K.unop)
          (h j hj (Nat.le_of_lt_succ hjn))⟩⟩

end BraidedDualizability.FramedPart

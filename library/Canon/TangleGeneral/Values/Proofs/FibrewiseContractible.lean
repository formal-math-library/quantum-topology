import Canon.HigherCat.DwyerKan.Witnesses.FibrewiseEquivalence
import Canon.Lemmas.HigherCat.EmbeddingFibre

/-!
# Maps with contractible fibres over one point of each component

A Kan fibration over a Kan complex is a weak homotopy equivalence as soon as, in every path
component of the base, its fibre over some point is weakly contractible.

## Main results

* `TangleGeneral.isWeakEquivalence_of_contractible_fibres`
-/

universe u

open CategoryTheory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
open CartesianMonoidalCategory (toUnit toUnit_unique)
open SSet.modelCategoryQuillen

namespace TangleGeneral

variable {E B X Y Z : SSet.{u}}

/-- **Contractible fibres over enough points.** A Kan fibration over a Kan complex is a weak
homotopy equivalence when each component of the base has a point with weakly contractible
fibre. -/
theorem isWeakEquivalence_of_contractible_fibres [SSet.KanComplex B] (p : E ⟶ B) [Fibration p]
    (h : ∀ x : B _⦋0⦌, ∃ x₀ : B _⦋0⦌, SSet.π₀.mk x = SSet.π₀.mk x₀ ∧
      IsWeakEquivalence (toUnit (pullback p (SSet.const (X := Δ[0]) x₀)))) :
    IsWeakEquivalence p := by
  refine isWeakEquivalence_of_fibration_of_fibres (𝟙 B) fun x ↦ ?_
  obtain ⟨x₀, hx, h₀⟩ := h x
  refine ⟨x₀, hx, ?_⟩
  have ht : IsWeakEquivalence (toUnit (pullback (𝟙 B) (SSet.const (X := Δ[0]) x₀))) :=
    (isWeakEquivalence_toUnit_iff
      (isWeakEquivalence_of_isIso (pullback.snd (𝟙 B) (SSet.const (X := Δ[0]) x₀)))).2
      isWeakEquivalence_toUnit_stdSimplex_zero
  refine IsWeakEquivalence.of_comp_right ht ?_
  rw [toUnit_unique (_ ≫ toUnit _) (toUnit _)]
  exact (isWeakEquivalence_toUnit_iff (isWeakEquivalence_of_isIso
    (pullback.congrHom (Category.comp_id p) rfl).hom)).2 h₀

end TangleGeneral

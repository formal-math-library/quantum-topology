import Canon.TangleGeneral.Local.Proofs.Families

/-!
# The tensor correspondence keeps homotopies

Homotopic families of values over parameters correspond to homotopic maps into the values on the
diagram times the parameters.

## Main results

* `TangleGeneral.Values.isHomotopic_tensorEquiv_symm`: the tensor correspondence keeps homotopies.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (mapSpace IsInjectivelyFibrant)
open TangleGeneral.Local (tensorEquiv_precompose)

noncomputable section

namespace TangleGeneral.Values

variable {J : Type} [SmallCategory J] {Z R : J ⥤ SSet.{0}} {S : SSet.{0}}

/-- The tensor correspondence keeps homotopies. -/
theorem isHomotopic_tensorEquiv_symm (hZ : IsInjectivelyFibrant Z) {L : SSet.{0}}
    {u v : S ⊗ L ⟶ mapSpace R Z} (h : Canon.IsHomotopic u v) :
    Canon.IsHomotopic ((mapSpace.tensorEquiv R Z S L).symm u)
      ((mapSpace.tensorEquiv R Z S L).symm v) := by
  have := Canon.mapSpace.kanComplex (X := R) hZ
  obtain ⟨H, h₀, h₁⟩ := h.exists_homotopy
  refine .of_homotopy
    ((mapSpace.tensorEquiv R Z S _).symm ((α_ S L Δ[1]).inv ≫ H)) ?_ ?_
  · refine (mapSpace.tensorEquiv R Z S L).injective ?_
    rw [tensorEquiv_precompose, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← h₀,
      ← Category.assoc]
    refine congrArg (· ≫ H) ?_
    exact CartesianMonoidalCategory.hom_ext _ _
      (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)) (by simp)
  · refine (mapSpace.tensorEquiv R Z S L).injective ?_
    rw [tensorEquiv_precompose, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← h₁,
      ← Category.assoc]
    refine congrArg (· ≫ H) ?_
    exact CartesianMonoidalCategory.hom_ext _ _
      (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)) (by simp)

end TangleGeneral.Values

import Canon.PrTensor.Presentation.Proofs.Model4.Labels.ArrowMaps
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.NaturalSpan

/-!
# Squares of spaces of arrows and natural spans

Witnesses in an auxiliary space with prescribed images in three spaces over a span give a natural
span of their images.

## Main results

* `BraidedDualizability.BrTensModel.isNaturalSpan_of_squares`: the span.
-/

universe v

noncomputable section

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open PrTensor.BrTensPresentation (IsNaturalSpan)

namespace BraidedDualizability.BrTensModel

variable {n : ℕ} {P' P A' A B' B C' C : NUpleSimplicialSpace.{v} (n + 1)} {p : P' ⟶ P}
  {π₁ : P ⟶ A} {π₂ : P ⟶ B} {π₃ : P ⟶ C} {α : P' ⟶ A'} {β : P' ⟶ B'} {γ : P' ⟶ C'}
  {ψ₁ : A' ⟶ A} {ψ₂ : B' ⟶ B} {ψ₃ : C' ⟶ C}

/-- Witnesses in an auxiliary space with given images in three spaces over the span give a natural
span of the images of these. -/
theorem isNaturalSpan_of_squares (e₁ : p ≫ π₁ = α ≫ ψ₁) (e₂ : p ≫ π₂ = β ≫ ψ₂)
    (e₃ : p ≫ π₃ = γ ≫ ψ₃) (hA : IsCompleteNFoldSegal A) (hB : IsCompleteNFoldSegal B)
    (hC : IsCompleteNFoldSegal C) {T : Type*} {S : T → T → Type*}
    {F : T → A.Obj × B.Obj × C.Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → (A.homSpace (F τ).1 (F τ').1).Obj ×
      (B.homSpace (F τ).2.1 (F τ').2.1).Obj × (C.homSpace (F τ).2.2 (F τ').2.2).Obj}
    (t : T → P'.Obj) (a : T → A'.Obj) (b : T → B'.Obj) (c : T → C'.Obj)
    (ha : ∀ τ, objMap α (t τ) = a τ) (hb : ∀ τ, objMap β (t τ) = b τ)
    (hc : ∀ τ, objMap γ (t τ) = c τ) (h₁ : ∀ τ, objMap ψ₁ (a τ) = (F τ).1)
    (h₂ : ∀ τ, objMap ψ₂ (b τ) = (F τ).2.1) (h₃ : ∀ τ, objMap ψ₃ (c τ) = (F τ).2.2)
    (hs : ∀ {τ τ' : T} (s : S τ τ'), ∃ u : (P'.homSpace (t τ) (t τ')).Obj,
      IsEquivalentObj _ (objMap (homSpaceMapOfEq ψ₁ (h₁ τ) (h₁ τ'))
          (objMap (homSpaceMapOfEq α (ha τ) (ha τ')) u)) (Fm s).1 ∧
        IsEquivalentObj _ (objMap (homSpaceMapOfEq ψ₂ (h₂ τ) (h₂ τ'))
            (objMap (homSpaceMapOfEq β (hb τ) (hb τ')) u)) (Fm s).2.1 ∧
          IsEquivalentObj _ (objMap (homSpaceMapOfEq ψ₃ (h₃ τ) (h₃ τ'))
            (objMap (homSpaceMapOfEq γ (hc τ) (hc τ')) u)) (Fm s).2.2) :
    IsNaturalSpan π₁ π₂ π₃ F Fm := by
  have key : ∀ {D' D : NUpleSimplicialSpace.{v} (n + 1)} {π : P ⟶ D} {δ : P' ⟶ D'} {ψ : D' ⟶ D}
      (e : p ≫ π = δ ≫ ψ) {d : T → D'.Obj} {f : T → D.Obj} (_ : ∀ τ, objMap δ (t τ) = d τ)
      (_ : ∀ τ, objMap ψ (d τ) = f τ) (τ : T), objMap π (objMap p (t τ)) = f τ :=
    fun e _ _ hd hf τ => (congrArg (fun φ => objMap φ (t τ)) e).trans
      ((congrArg (objMap _) (hd τ)).trans (hf τ))
  refine isNaturalSpan_of_images π₁ π₂ π₃ hA hB hC (fun τ => objMap p (t τ))
    (key e₁ ha h₁) (key e₂ hb h₂) (key e₃ hc h₃) fun {τ τ'} s => ?_
  obtain ⟨u, k₁, k₂, k₃⟩ := hs s
  refine ⟨objMap (homSpaceMapOfEq p rfl rfl) u, ?_, ?_, ?_⟩
  · exact (congrArg (fun φ => objMap φ u) (homSpaceMapOfEq_square e₁ rfl rfl (key e₁ ha h₁ τ)
      (key e₁ ha h₁ τ') (ha τ) (ha τ') (h₁ τ) (h₁ τ'))).symm ▸ k₁
  · exact (congrArg (fun φ => objMap φ u) (homSpaceMapOfEq_square e₂ rfl rfl (key e₂ hb h₂ τ)
      (key e₂ hb h₂ τ') (hb τ) (hb τ') (h₂ τ) (h₂ τ'))).symm ▸ k₂
  · exact (congrArg (fun φ => objMap φ u) (homSpaceMapOfEq_square e₃ rfl rfl (key e₃ hc h₃ τ)
      (key e₃ hc h₃ τ') (hc τ) (hc τ') (h₃ τ) (h₃ τ'))).symm ▸ k₃

end BraidedDualizability.BrTensModel

end

import Canon.PrTensor.Presentation.Proofs.Model4.Labels.ArrowSquares

/-!
# Natural spans of images along maps

Witnesses in an auxiliary space with prescribed images in spaces over the targets give a natural
span of the images of these, one map further along.

## Main results

* `BraidedDualizability.BrTensModel.isNaturalSpan_of_factored`: the span of images along maps.
-/

universe v

noncomputable section

open CategoryTheory
open HigherCat HigherCat.NUpleSimplicialSpace
open PrTensor.BrTensPresentation (IsNaturalSpan)

namespace BraidedDualizability.BrTensModel

variable {n : ℕ} {P' P A' B' C' Y₁ Y₂ Y₃ A B C : NUpleSimplicialSpace.{v} (n + 1)} {p : P' ⟶ P}
  {π₁ : P ⟶ A} {π₂ : P ⟶ B} {π₃ : P ⟶ C} {α : P' ⟶ A'} {β : P' ⟶ B'} {γ : P' ⟶ C'}
  {ψ₁ : A' ⟶ Y₁} {ψ₂ : B' ⟶ Y₂} {ψ₃ : C' ⟶ Y₃} {φ₁ : Y₁ ⟶ A} {φ₂ : Y₂ ⟶ B} {φ₃ : Y₃ ⟶ C}

/-- The image along a map of the image along another is that along their composite, between named
ends. -/
theorem objMap_homSpaceMapOfEq_comp {X Y Z : NUpleSimplicialSpace.{v} (n + 1)} (ψ : X ⟶ Y)
    (φ : Y ⟶ Z) {x x' : X.Obj} {y y' : Y.Obj} (hx : objMap ψ x = y) (hy : objMap ψ x' = y')
    (h₀ : objMap (ψ ≫ φ) x = objMap φ y) (h₁ : objMap (ψ ≫ φ) x' = objMap φ y')
    (u : (X.homSpace x x').Obj) :
    objMap (homSpaceMapOfEq (ψ ≫ φ) h₀ h₁) u =
      objMap (homSpaceMap φ y y') (objMap (homSpaceMapOfEq ψ hx hy) u) := by
  rw [homSpaceMapOfEq_comp ψ φ hx hy rfl rfl h₀ h₁, homSpaceMapOfEq_rfl]
  rfl

/-- Witnesses in an auxiliary space with given images in three spaces over the targets give a
natural span of the images of these. -/
theorem isNaturalSpan_of_factored (e₁ : p ≫ π₁ = α ≫ ψ₁ ≫ φ₁) (e₂ : p ≫ π₂ = β ≫ ψ₂ ≫ φ₂)
    (e₃ : p ≫ π₃ = γ ≫ ψ₃ ≫ φ₃) (hA : IsCompleteNFoldSegal A) (hB : IsCompleteNFoldSegal B)
    (hC : IsCompleteNFoldSegal C) {T : Type*} {S : T → T → Type*}
    {g₁ : T → Y₁.Obj} {g₂ : T → Y₂.Obj} {g₃ : T → Y₃.Obj}
    {gm₁ : ∀ {τ τ' : T}, S τ τ' → (Y₁.homSpace (g₁ τ) (g₁ τ')).Obj}
    {gm₂ : ∀ {τ τ' : T}, S τ τ' → (Y₂.homSpace (g₂ τ) (g₂ τ')).Obj}
    {gm₃ : ∀ {τ τ' : T}, S τ τ' → (Y₃.homSpace (g₃ τ) (g₃ τ')).Obj}
    (t : T → P'.Obj) (a : T → A'.Obj) (b : T → B'.Obj) (c : T → C'.Obj)
    (ha : ∀ τ, objMap α (t τ) = a τ) (hb : ∀ τ, objMap β (t τ) = b τ)
    (hc : ∀ τ, objMap γ (t τ) = c τ) (h₁ : ∀ τ, objMap ψ₁ (a τ) = g₁ τ)
    (h₂ : ∀ τ, objMap ψ₂ (b τ) = g₂ τ) (h₃ : ∀ τ, objMap ψ₃ (c τ) = g₃ τ)
    (hs : ∀ {τ τ' : T} (s : S τ τ'), ∃ u : (P'.homSpace (t τ) (t τ')).Obj,
      objMap (homSpaceMapOfEq ψ₁ (h₁ τ) (h₁ τ'))
          (objMap (homSpaceMapOfEq α (ha τ) (ha τ')) u) = gm₁ s ∧
        objMap (homSpaceMapOfEq ψ₂ (h₂ τ) (h₂ τ'))
            (objMap (homSpaceMapOfEq β (hb τ) (hb τ')) u) = gm₂ s ∧
          objMap (homSpaceMapOfEq ψ₃ (h₃ τ) (h₃ τ'))
            (objMap (homSpaceMapOfEq γ (hc τ) (hc τ')) u) = gm₃ s) :
    IsNaturalSpan π₁ π₂ π₃ (T := T) (S := S)
      (fun τ => (objMap φ₁ (g₁ τ), objMap φ₂ (g₂ τ), objMap φ₃ (g₃ τ)))
      (fun s => (objMap (homSpaceMap φ₁ _ _) (gm₁ s), objMap (homSpaceMap φ₂ _ _) (gm₂ s),
        objMap (homSpaceMap φ₃ _ _) (gm₃ s))) := by
  refine isNaturalSpan_of_squares e₁ e₂ e₃ hA hB hC t a b c ha hb hc
    (fun τ => congrArg (objMap φ₁) (h₁ τ)) (fun τ => congrArg (objMap φ₂) (h₂ τ))
    (fun τ => congrArg (objMap φ₃) (h₃ τ)) fun {τ τ'} s => ?_
  obtain ⟨u, k₁, k₂, k₃⟩ := hs s
  refine ⟨u, ?_, ?_, ?_⟩
  · exact (isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hA _ _) _ _).2
      (congrArg SSet.π₀.mk
        ((objMap_homSpaceMapOfEq_comp ψ₁ φ₁ (h₁ τ) (h₁ τ') _ _ _).trans (congrArg _ k₁)))
  · exact (isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hB _ _) _ _).2
      (congrArg SSet.π₀.mk
        ((objMap_homSpaceMapOfEq_comp ψ₂ φ₂ (h₂ τ) (h₂ τ') _ _ _).trans (congrArg _ k₂)))
  · exact (isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hC _ _) _ _).2
      (congrArg SSet.π₀.mk
        ((objMap_homSpaceMapOfEq_comp ψ₃ φ₃ (h₃ τ) (h₃ τ') _ _ _).trans (congrArg _ k₃)))

end BraidedDualizability.BrTensModel

end

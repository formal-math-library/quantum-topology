import Canon.Bridge.Proofs.HigherCat.Cells.NaturalComposite
import Canon.PrTensor.Presentation

/-!
# Natural spans from witnesses with prescribed images

A relation of `PrTensor.BrTensPresentation.IsNaturalSpan` between complete spaces follows from
witnesses whose three images are the members of the family, once every arrow of the family has an
arrow of witnesses with images equivalent to it: the invertible arrows are identities.

## Main results

* `BraidedDualizability.BrTensModel.isNaturalSpan_of_images`
-/

universe v

noncomputable section

open CategoryTheory
open HigherCat HigherCat.NUpleSimplicialSpace
open PrTensor.BrTensPresentation (IsNaturalSpan)

namespace BraidedDualizability.BrTensModel

variable {n : ℕ} {P A B C : NUpleSimplicialSpace.{v} (n + 1)}

/-- Between complete spaces, witnesses with the given images and arrows of witnesses with
equivalent images give a natural span. -/
theorem isNaturalSpan_of_images (α : P ⟶ A) (β : P ⟶ B) (γ : P ⟶ C)
    (hA : IsCompleteNFoldSegal A) (hB : IsCompleteNFoldSegal B) (hC : IsCompleteNFoldSegal C)
    {T : Type*} {S : T → T → Type*} {F : T → A.Obj × B.Obj × C.Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → (A.homSpace (F τ).1 (F τ').1).Obj ×
      (B.homSpace (F τ).2.1 (F τ').2.1).Obj × (C.homSpace (F τ).2.2 (F τ').2.2).Obj}
    (t : T → P.Obj) (h₁ : ∀ τ, objMap α (t τ) = (F τ).1)
    (h₂ : ∀ τ, objMap β (t τ) = (F τ).2.1) (h₃ : ∀ τ, objMap γ (t τ) = (F τ).2.2)
    (hs : ∀ {τ τ' : T} (s : S τ τ'), ∃ u : (P.homSpace (t τ) (t τ')).Obj,
      IsEquivalentObj _ (objMap (homSpaceMapOfEq α (h₁ τ) (h₁ τ')) u) (Fm s).1 ∧
        IsEquivalentObj _ (objMap (homSpaceMapOfEq β (h₂ τ) (h₂ τ')) u) (Fm s).2.1 ∧
          IsEquivalentObj _ (objMap (homSpaceMapOfEq γ (h₃ τ) (h₃ τ')) u) (Fm s).2.2) :
    IsNaturalSpan α β γ F Fm := by
  obtain rfl : (fun τ => (objMap α (t τ), objMap β (t τ), objMap γ (t τ))) = F :=
    funext fun τ => Prod.ext (h₁ τ) (Prod.ext (h₂ τ) (h₃ τ))
  refine ⟨t, fun τ => A.idHom _, fun τ => B.idHom _, fun τ => C.idHom _,
    fun τ => ⟨Bridge.isInvertibleArrow_idHom hA _, Bridge.isInvertibleArrow_idHom hB _,
      Bridge.isInvertibleArrow_idHom hC _⟩, fun {τ τ'} s => ?_⟩
  obtain ⟨u, e₁, e₂, e₃⟩ := hs s
  rw [homSpaceMapOfEq_rfl] at e₁ e₂ e₃
  exact ⟨u, Bridge.isCommutingSquare_idHom hA e₁, Bridge.isCommutingSquare_idHom hB e₂,
    Bridge.isCommutingSquare_idHom hC e₃⟩

end BraidedDualizability.BrTensModel

end

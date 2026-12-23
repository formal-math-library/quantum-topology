import Canon.PrTensor.Presentation.Proofs.Model4.CompB.MiddleExchange

/-!
# Exchanges along trivial and composite crossings

Coherence of exchanges of middle factors needed where two categories act on a product: exchanges
along crossings with units regroup by unitors, and for a crossing of two composed factors by
crossings of the factors the exchanges on the two sides agree.

## Main results

* `BraidedDualizability.BrTensModel.middleExchange_unit_left`,
  `BraidedDualizability.BrTensModel.middleExchange_unit_right`: exchanges along units.
* `BraidedDualizability.BrTensModel.middleExchange_crossing`: exchanges and composite crossings.
-/

open CategoryTheory Bicategory

namespace BraidedDualizability.BrTensModel

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

/-- An exchange of a pair of units acting on the left is the left unitor. -/
theorem middleExchange_unit_left (n : a ⟶ b) (n' : b ⟶ c) :
    (λ_ (𝟙 a)).inv ▷ (n ≫ n') ≫ middleExchange (𝟙 a) ((λ_ n).hom ≫ (ρ_ n).inv) n' ≫
        ((λ_ n).hom ▷ (𝟙 b ≫ n') ≫ n ◁ (λ_ n').hom) =
      (λ_ (n ≫ n')).hom := by
  unfold middleExchange; bicategory

/-- An exchange of a pair of units acting on the right is the right unitor. -/
theorem middleExchange_unit_right (m : a ⟶ b) (m' : b ⟶ c) :
    (m ≫ m') ◁ (λ_ (𝟙 c)).inv ≫ middleExchange m ((ρ_ m').hom ≫ (λ_ m').inv) (𝟙 c) ≫
        ((ρ_ m).hom ▷ (m' ≫ 𝟙 c) ≫ m ◁ (ρ_ m').hom) =
      (ρ_ (m ≫ m')).hom := by
  unfold middleExchange; bicategory

/-- Two loops cross a composite: after the exchange on the right they cross the factors one by
one, as before the exchange on the left they cross the composite. -/
theorem middleExchange_crossing {F : a ⟶ b} {G : b ⟶ c} {u₀ v₀ : a ⟶ a} {u₁ v₁ : b ⟶ b}
    {u₂ v₂ : c ⟶ c} (δF : u₀ ≫ F ≅ F ≫ u₁) (δG : u₁ ≫ G ≅ G ≫ u₂) (εF : v₀ ≫ F ≅ F ≫ v₁)
    (εG : v₁ ≫ G ≅ G ≫ v₂) :
    middleExchange F δG.inv v₂ ≫ δF.inv ▷ (G ≫ v₂) ≫ (u₀ ≫ F) ◁ εG.inv =
      (α_ (F ≫ G) u₂ v₂).inv ≫
        ((α_ F G u₂).hom ≫ F ◁ δG.inv ≫ (α_ F u₁ G).inv ≫ δF.inv ▷ G ≫
            (α_ u₀ F G).hom) ▷ v₂ ≫
          (α_ u₀ (F ≫ G) v₂).hom ≫
            u₀ ◁ ((α_ F G v₂).hom ≫ F ◁ εG.inv ≫ (α_ F v₁ G).inv ≫ εF.inv ▷ G ≫
              (α_ v₀ F G).hom) ≫
              (α_ u₀ v₀ (F ≫ G)).inv ≫ middleExchange u₀ εF.hom G := by
  calc _ = 𝟙 _ ⊗≫ F ◁ δG.inv ▷ v₂ ⊗≫ δF.inv ▷ G ▷ v₂ ⊗≫ u₀ ◁ F ◁ εG.inv ⊗≫ 𝟙 _ := by
        unfold middleExchange; bicategory
    _ = 𝟙 _ ⊗≫ F ◁ δG.inv ▷ v₂ ⊗≫ δF.inv ▷ G ▷ v₂ ⊗≫ u₀ ◁ F ◁ εG.inv ⊗≫
          u₀ ◁ (εF.inv ≫ εF.hom) ▷ G ⊗≫ 𝟙 _ := by
        rw [εF.inv_hom_id]; bicategory
    _ = _ := by
        unfold middleExchange; bicategory

end BraidedDualizability.BrTensModel

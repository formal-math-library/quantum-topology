/-
Tests of the bimodule category of a right module category over a product.
-/
import Canon.Lemmas.Links3.TensorCat.PairingAction
import Canon.Lemmas.TensorCat.Dual.TwoSidedAction
import Canon.Published3.TensorCat.PairBimodule
import Mathlib.Algebra.FreeMonoid.Basic

/-!
# Tests of `pairBimodule`

The values of the two actions, the middle associator compared with the action of a pair, the
regular bimodule category, and an action of two groups whose middle associator is not trivial.
-/

namespace Published3.TensorCat.PairBimoduleSanity

open CategoryTheory MonoidalCategory MonoidalOpposite _root_.TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe v u

section General

variable {C D M : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} M] [MonoidalRightAction (C × D) M]

/-- Property. The middle associator respects the isomorphisms of both its sides with
`m ⊙ᵣ (c, d)`. -/
theorem middleAssocIso_merge (c : C) (m : M) (d : D) :
    (@BimoduleCategory.middleAssocIso _ _ _ _ _ _ _ _ (pairLeftAction C D M)
        (pairRightAction C D M) (pairBimodule C D M) (mop c) m d).hom ≫
        (αᵣ m ((𝟙_ C, d) : C × D) (c, 𝟙_ D)).inv ≫
          m ⊴ᵣ (Prod.mkHom (λ_ c).hom (ρ_ d).hom : ((𝟙_ C, d) : C × D) ⊗ (c, 𝟙_ D) ⟶ (c, d)) =
      (αᵣ m ((c, 𝟙_ D) : C × D) (𝟙_ C, d)).inv ≫
        m ⊴ᵣ (Prod.mkHom (ρ_ c).hom (λ_ d).hom : ((c, 𝟙_ D) : C × D) ⊗ (𝟙_ C, d) ⟶ (c, d)) :=
  exchangeAct_merge (factorExchange c d) (by ext <;> simp [factorExchange]) m

end General

section Regular

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

attribute [local instance] twoSidedRightAction

/-- Example. A monoidal category `C` is a right module category over `Cᴹᵒᵖ × C`, by tensoring on
both sides. Its bimodule category is the regular one: up to unitors the first factor acts by
`x ⊗ m`, the second by `m ⊗ y`, and the middle associator is the associator of `C`. -/
theorem middleAssocIso_regular (x m y : C) :
    (@BimoduleCategory.middleAssocIso _ _ _ _ _ _ _ _ (pairLeftAction Cᴹᵒᵖ C C)
        (pairRightAction Cᴹᵒᵖ C C) (pairBimodule Cᴹᵒᵖ C C) (mop (mop x)) m y).hom ≫
          (ρ_ _).hom ≫ x ◁ ((λ_ m).hom ▷ y) =
      ((λ_ _).hom ≫ (ρ_ _).hom) ▷ y ≫ (α_ x m y).hom := by
  have e : (((((α_ (𝟙_ C) (x ⊗ m) (𝟙_ C)).inv ≫ (α_ (𝟙_ C) x m).inv ▷ 𝟙_ C) ▷ y) ≫
      (α_ ((𝟙_ C ⊗ x) ⊗ m) (𝟙_ C) y).hom) ≫
        ((((λ_ x).hom ≫ (ρ_ x).inv) ▷ m) ⊗ₘ ((λ_ y).hom ≫ (ρ_ y).inv)) ≫
          (α_ ((x ⊗ 𝟙_ C) ⊗ m) y (𝟙_ C)).inv ≫
            (((α_ x (𝟙_ C) m).hom ▷ y ≫ (α_ x (𝟙_ C ⊗ m) y).hom) ▷ 𝟙_ C)) ≫
              (ρ_ (x ⊗ (𝟙_ C ⊗ m) ⊗ y)).hom ≫ x ◁ ((λ_ m).hom ▷ y) =
      ((λ_ ((x ⊗ m) ⊗ 𝟙_ C)).hom ≫ (ρ_ (x ⊗ m)).hom) ▷ y ≫ (α_ x m y).hom := by
    simp only [tensorHom_def]
    monoidal
  exact e

/-- Value. Words act on words from both sides: the first factor puts its word in front. -/
theorem leftAction_word :
    (((pairLeftAction (DiscreteIn.{0} (FreeMonoid ℕ))ᴹᵒᵖ (DiscreteIn.{0} (FreeMonoid ℕ))
      (DiscreteIn.{0} (FreeMonoid ℕ))).actionObj (mop (mop (.mk (.of 2))))
        (.mk (.of 3))).as : FreeMonoid ℕ) = .of 2 * .of 3 :=
  rfl

/-- Value. Words act on words from both sides: the second factor puts its word behind. -/
theorem rightAction_word :
    (((pairRightAction (DiscreteIn.{0} (FreeMonoid ℕ))ᴹᵒᵖ (DiscreteIn.{0} (FreeMonoid ℕ))
      (DiscreteIn.{0} (FreeMonoid ℕ))).actionObj (.mk (.of 3)) (.mk (.of 2))).as : FreeMonoid ℕ) =
      .of 3 * .of 2 :=
  rfl

end Regular

section Pairing

variable {G H A : Type} [Group G] [Group H] [CommGroup A]

/-- Value. Let `G × H` act on the one-object category of `A` with a pairing `χ` as associator. Both
factors act by the identity functor, and the middle associator at `g` and `h` is `χ(g, h)⁻¹`. So
the actions on objects and morphisms do not determine the bimodule category. -/
theorem middleAssocIso_pairing (χ : G →* H →* A) (g : G) (m : SingleObj A) (h : H) :
    letI := pairingRightAction χ
    (@BimoduleCategory.middleAssocIso _ _ _ _ _ _ _ _
      (pairLeftAction (DiscreteIn.{0} G) (DiscreteIn.{0} H) (SingleObj A))
      (pairRightAction (DiscreteIn.{0} G) (DiscreteIn.{0} H) (SingleObj A))
      (pairBimodule (DiscreteIn.{0} G) (DiscreteIn.{0} H) (SingleObj A))
      (mop (.mk g)) m (.mk h)).hom = (χ g h)⁻¹ := by
  let := pairingRightAction χ
  change (exchangeAct (factorExchange (DiscreteIn.mk g) (DiscreteIn.mk h)) m).hom = _
  rw [exchangeAct_hom]
  change χ 1 1 * 1 * (χ g h)⁻¹ = _
  simp

end Pairing

end Published3.TensorCat.PairBimoduleSanity

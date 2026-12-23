import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Exchanges of middle factors in a bicategory

A crossing of the two middle factors of a composite of four 1-morphisms gives a 2-morphism of the
composite. The lemmas say that successive exchanges agree when they differ by crossings in
disjoint positions. They are the coherence of the interchange of a plane with two side categories.

## Main definitions

* `BraidedDualizability.BrTensModel.middleExchange`: the exchange along a crossing.
-/

open CategoryTheory Bicategory

namespace BraidedDualizability.BrTensModel

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b b' c c' d d' e : B}

/-- The exchange of the middle factors of a composite of four along a crossing of these two. -/
def middleExchange (f : a ⟶ b) {g : b ⟶ c} {h : c ⟶ d} {g' : b ⟶ c'} {h' : c' ⟶ d}
    (γ : g ≫ h ⟶ g' ≫ h') (i : d ⟶ e) : (f ≫ g) ≫ h ≫ i ⟶ (f ≫ g') ≫ h' ≫ i :=
  (α_ f g (h ≫ i)).hom ≫ f ◁ ((α_ g h i).inv ≫ γ ▷ i ≫ (α_ g' h' i).hom) ≫
    (α_ f g' (h' ≫ i)).inv

/-- Exchanges along crossings are natural in the outer factors and in the crossing. -/
theorem middleExchange_naturality {f f' : a ⟶ b} (φ : f ⟶ f') {g k : b ⟶ c} (χ : g ⟶ k)
    {h l : c ⟶ d} (η : h ⟶ l) {g' k' : b ⟶ c'} (χ' : g' ⟶ k') {h' l' : c' ⟶ d} (η' : h' ⟶ l')
    {i i' : d ⟶ e} (ι : i ⟶ i') (γ : g ≫ h ⟶ g' ≫ h') (γ' : k ≫ l ⟶ k' ≫ l')
    (w : (χ ▷ h ≫ k ◁ η) ≫ γ' = γ ≫ χ' ▷ h' ≫ k' ◁ η') :
    ((φ ▷ g ≫ f' ◁ χ) ▷ (h ≫ i) ≫ (f' ≫ k) ◁ (η ▷ i ≫ l ◁ ι)) ≫ middleExchange f' γ' i' =
      middleExchange f γ i ≫ (φ ▷ g' ≫ f' ◁ χ') ▷ (h' ≫ i) ≫
        (f' ≫ k') ◁ (η' ▷ i ≫ l' ◁ ι) := by
  calc ((φ ▷ g ≫ f' ◁ χ) ▷ (h ≫ i) ≫ (f' ≫ k) ◁ (η ▷ i ≫ l ◁ ι)) ≫ middleExchange f' γ' i'
      = 𝟙 _ ⊗≫ φ ▷ (g ≫ h ≫ i) ⊗≫ f' ◁ (χ ▷ h ≫ k ◁ η) ▷ i ⊗≫
          (f' ◁ ((k ≫ l) ◁ ι ≫ γ' ▷ i')) ⊗≫ 𝟙 _ := by
        unfold middleExchange; bicategory
    _ = 𝟙 _ ⊗≫ φ ▷ (g ≫ h ≫ i) ⊗≫ f' ◁ ((χ ▷ h ≫ k ◁ η) ≫ γ') ▷ i ⊗≫
          (f' ◁ (k' ≫ l') ◁ ι) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (φ ▷ ((g ≫ h) ≫ i) ≫ f' ◁ γ ▷ i) ⊗≫ f' ◁ (χ' ▷ h' ≫ k' ◁ η') ▷ i ⊗≫
          (f' ◁ (k' ≫ l') ◁ ι) ⊗≫ 𝟙 _ := by
        rw [w]; bicategory
    _ = 𝟙 _ ⊗≫ (f ◁ γ ▷ i ≫ φ ▷ ((g' ≫ h') ≫ i)) ⊗≫ f' ◁ (χ' ▷ h' ≫ k' ◁ η') ▷ i ⊗≫
          (f' ◁ (k' ≫ l') ◁ ι) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        unfold middleExchange; bicategory

/-- Two pairs of factors act one after the other: a crossing over a composite of the acting
factors agrees with two crossings, one of them braided past the first acting factor. -/
theorem middleExchange_left_left {u₁ u₂ v₁ v₂ : a ⟶ a} {w₁ w₂ : b ⟶ b} (m : a ⟶ b) (n : b ⟶ c)
    (γ : v₁ ≫ u₂ ⟶ u₂ ≫ v₁) (δ₁ : v₁ ≫ m ⟶ m ≫ w₁) (δ₂ : v₂ ≫ m ⟶ m ≫ w₂) :
    middleExchange u₁ γ v₂ ▷ (m ≫ n) ≫
        middleExchange (u₁ ≫ u₂)
          ((α_ v₁ v₂ m).hom ≫ v₁ ◁ δ₂ ≫ (α_ v₁ m w₂).inv ≫ δ₁ ▷ w₂ ≫ (α_ m w₁ w₂).hom) n ≫
          (α_ u₁ u₂ m).hom ▷ ((w₁ ≫ w₂) ≫ n) ≫ (u₁ ≫ u₂ ≫ m) ◁ (α_ w₁ w₂ n).hom =
      (α_ (u₁ ≫ v₁) (u₂ ≫ v₂) (m ≫ n)).hom ≫ (u₁ ≫ v₁) ◁ middleExchange u₂ δ₂ n ≫
        middleExchange u₁
          ((α_ v₁ u₂ m).inv ≫ γ ▷ m ≫ (α_ u₂ v₁ m).hom ≫ u₂ ◁ δ₁ ≫ (α_ u₂ m w₁).inv)
          (w₂ ≫ n) := by
  calc _ = 𝟙 _ ⊗≫ u₁ ◁ (γ ▷ (v₂ ≫ m) ≫ (u₂ ≫ v₁) ◁ δ₂) ▷ n ⊗≫
          u₁ ◁ u₂ ◁ δ₁ ▷ w₂ ▷ n ⊗≫ 𝟙 _ := by
        unfold middleExchange; bicategory
    _ = 𝟙 _ ⊗≫ u₁ ◁ ((v₁ ≫ u₂) ◁ δ₂ ≫ γ ▷ (m ≫ w₂)) ▷ n ⊗≫
          u₁ ◁ u₂ ◁ δ₁ ▷ w₂ ▷ n ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        unfold middleExchange; bicategory

/-- Factors act on the two sides: the two orders of exchange agree when one crossing serves for
the middle pair. -/
theorem middleExchange_left_right {u v : a ⟶ a} {w₁ y : b ⟶ b} {z : c ⟶ c} (m : a ⟶ b)
    (n : b ⟶ c) (δ : v ≫ m ⟶ m ≫ w₁) (η : n ≫ z ⟶ y ≫ n) (κ : w₁ ≫ y ⟶ y ≫ w₁) {t : c ⟶ c} :
    middleExchange u δ n ▷ (z ≫ t) ≫
        middleExchange (u ≫ m)
          ((α_ w₁ n z).hom ≫ w₁ ◁ η ≫ (α_ w₁ y n).inv ≫ κ ▷ n ≫ (α_ y w₁ n).hom) t ≫
          (α_ u m y).hom ▷ ((w₁ ≫ n) ≫ t) ≫ (u ≫ m ≫ y) ◁ (α_ w₁ n t).hom =
      (α_ (u ≫ v) (m ≫ n) (z ≫ t)).hom ≫ (u ≫ v) ◁ middleExchange m η t ≫
        middleExchange u
          ((α_ v m y).inv ≫ δ ▷ y ≫ (α_ m w₁ y).hom ≫ m ◁ κ ≫ (α_ m y w₁).inv) (n ≫ t) := by
  calc _ = 𝟙 _ ⊗≫ u ◁ (δ ▷ (n ≫ z) ≫ (m ≫ w₁) ◁ η) ▷ t ⊗≫
          u ◁ m ◁ κ ▷ n ▷ t ⊗≫ 𝟙 _ := by
        unfold middleExchange; bicategory
    _ = 𝟙 _ ⊗≫ u ◁ ((v ≫ m) ◁ η ≫ δ ▷ (y ≫ n)) ▷ t ⊗≫
          u ◁ m ◁ κ ▷ n ▷ t ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        unfold middleExchange; bicategory

/-- Two pairs of factors act one after the other on the right. -/
theorem middleExchange_right_right {z₁ z₂ t₁ t₂ : c ⟶ c} {y₁ y₂ : b ⟶ b} (m : a ⟶ b) (n : b ⟶ c)
    (κ : t₁ ≫ z₂ ⟶ z₂ ≫ t₁) (η₁ : n ≫ z₁ ⟶ y₁ ≫ n) (η₂ : n ≫ z₂ ⟶ y₂ ≫ n) :
    middleExchange m η₁ t₁ ▷ (z₂ ≫ t₂) ≫
        middleExchange (m ≫ y₁)
          ((α_ n t₁ z₂).hom ≫ n ◁ κ ≫ (α_ n z₂ t₁).inv ≫ η₂ ▷ t₁ ≫ (α_ y₂ n t₁).hom) t₂ ≫
          (α_ m y₁ y₂).hom ▷ ((n ≫ t₁) ≫ t₂) ≫ (m ≫ y₁ ≫ y₂) ◁ (α_ n t₁ t₂).hom =
      (α_ (m ≫ n) (z₁ ≫ t₁) (z₂ ≫ t₂)).hom ≫ (m ≫ n) ◁ middleExchange z₁ κ t₂ ≫
        middleExchange m ((α_ n z₁ z₂).inv ≫ η₁ ▷ z₂ ≫ (α_ y₁ n z₂).hom ≫ y₁ ◁ η₂ ≫
          (α_ y₁ y₂ n).inv) (t₁ ≫ t₂) := by
  calc _ = 𝟙 _ ⊗≫ m ◁ (η₁ ▷ (t₁ ≫ z₂) ≫ (y₁ ≫ n) ◁ κ) ▷ t₂ ⊗≫
          m ◁ y₁ ◁ η₂ ▷ t₁ ▷ t₂ ⊗≫ 𝟙 _ := by
        unfold middleExchange; bicategory
    _ = 𝟙 _ ⊗≫ m ◁ ((n ≫ z₁) ◁ κ ≫ η₁ ▷ (z₂ ≫ t₁)) ▷ t₂ ⊗≫
          m ◁ y₁ ◁ η₂ ▷ t₁ ▷ t₂ ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        unfold middleExchange; bicategory

/-- Exchange with acting factors on the left commutes with regrouping along the composed
direction. -/
theorem middleExchange_assoc_left {p q r s : B} {u v₂ v₃ : p ⟶ p} {w₂ w₃ : q ⟶ q} {w₃' : r ⟶ r}
    (m₁ : p ⟶ q) (m₂ : q ⟶ r) (m₃ : r ⟶ s) (δ₂ : v₂ ≫ m₁ ⟶ m₁ ≫ w₂)
    (δ₃ : v₃ ≫ m₁ ⟶ m₁ ≫ w₃) (δ₃' : w₃ ≫ m₂ ⟶ m₂ ≫ w₃') :
    middleExchange (u ≫ v₂)
          ((α_ v₃ m₁ m₂).inv ≫ δ₃ ▷ m₂ ≫ (α_ m₁ w₃ m₂).hom ≫ m₁ ◁ δ₃' ≫ (α_ m₁ m₂ w₃').inv) m₃ ≫
        middleExchange u δ₂ m₂ ▷ (w₃' ≫ m₃) ≫ (α_ (u ≫ m₁) (w₂ ≫ m₂) (w₃' ≫ m₃)).hom =
      ((α_ u v₂ v₃).hom ▷ ((m₁ ≫ m₂) ≫ m₃) ≫ (u ≫ v₂ ≫ v₃) ◁ (α_ m₁ m₂ m₃).hom) ≫
        middleExchange u
          ((α_ v₂ v₃ m₁).hom ≫ v₂ ◁ δ₃ ≫ (α_ v₂ m₁ w₃).inv ≫ δ₂ ▷ w₃ ≫ (α_ m₁ w₂ w₃).hom)
          (m₂ ≫ m₃) ≫
          (u ≫ m₁) ◁ middleExchange w₂ δ₃' m₃ := by
  calc _ = 𝟙 _ ⊗≫ u ◁ (v₂ ◁ δ₃ ▷ m₂) ▷ m₃ ⊗≫
          u ◁ ((v₂ ≫ m₁) ◁ δ₃' ≫ δ₂ ▷ (m₂ ≫ w₃')) ▷ m₃ ⊗≫ 𝟙 _ := by
        unfold middleExchange; bicategory
    _ = 𝟙 _ ⊗≫ u ◁ (v₂ ◁ δ₃ ▷ m₂) ▷ m₃ ⊗≫
          u ◁ (δ₂ ▷ (w₃ ≫ m₂) ≫ (m₁ ≫ w₂) ◁ δ₃') ▷ m₃ ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        unfold middleExchange; bicategory

/-- Exchange with acting factors on the right commutes with regrouping along the composed
direction. -/
theorem middleExchange_assoc_right {p q r s : B} {y₁ : q ⟶ q} {z₂ : r ⟶ r} {y₁' : r ⟶ r}
    {t z₁ z₂' : s ⟶ s} (m₁ : p ⟶ q) (m₂ : q ⟶ r) (m₃ : r ⟶ s)
    (η₁ : m₂ ≫ y₁' ⟶ y₁ ≫ m₂) (η₁' : m₃ ≫ z₁ ⟶ y₁' ≫ m₃) (η₂ : m₃ ≫ z₂' ⟶ z₂ ≫ m₃) :
    middleExchange (m₁ ≫ m₂)
          ((α_ m₃ z₁ z₂').inv ≫ η₁' ▷ z₂' ≫ (α_ y₁' m₃ z₂').hom ≫ y₁' ◁ η₂ ≫
            (α_ y₁' z₂ m₃).inv) t ≫
        middleExchange m₁ η₁ z₂ ▷ (m₃ ≫ t) ≫ (α_ (m₁ ≫ y₁) (m₂ ≫ z₂) (m₃ ≫ t)).hom =
      ((α_ m₁ m₂ m₃).hom ▷ ((z₁ ≫ z₂') ≫ t) ≫ (m₁ ≫ m₂ ≫ m₃) ◁ (α_ z₁ z₂' t).hom) ≫
        middleExchange m₁
          ((α_ m₂ m₃ z₁).hom ≫ m₂ ◁ η₁' ≫ (α_ m₂ y₁' m₃).inv ≫ η₁ ▷ m₃ ≫ (α_ y₁ m₂ m₃).hom)
          (z₂' ≫ t) ≫
          (m₁ ≫ y₁) ◁ middleExchange m₂ η₂ t := by
  calc _ = 𝟙 _ ⊗≫ m₁ ◁ (m₂ ◁ η₁' ▷ z₂') ▷ t ⊗≫
          m₁ ◁ ((m₂ ≫ y₁') ◁ η₂ ≫ η₁ ▷ (z₂ ≫ m₃)) ▷ t ⊗≫ 𝟙 _ := by
        unfold middleExchange; bicategory
    _ = 𝟙 _ ⊗≫ m₁ ◁ (m₂ ◁ η₁' ▷ z₂') ▷ t ⊗≫
          m₁ ◁ (η₁ ▷ (m₃ ≫ z₂') ≫ (y₁ ≫ m₂) ◁ η₂) ▷ t ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        unfold middleExchange; bicategory

/-- An exchange along the crossing with a unit is a regrouping by unitors. -/
theorem middleExchange_unit (f : a ⟶ b) (h : b ⟶ c) (i : c ⟶ d) :
    middleExchange f ((λ_ h).hom ≫ (ρ_ h).inv) i =
      (ρ_ f).hom ▷ (h ≫ i) ≫ (α_ f h i).inv ≫ (f ≫ h) ◁ (λ_ i).inv := by
  unfold middleExchange; bicategory

/-- An exchange along the crossing of a unit on the right is a regrouping by unitors. -/
theorem middleExchange_unit' (f : a ⟶ b) (g : b ⟶ c) (i : c ⟶ d) :
    middleExchange f ((ρ_ g).hom ≫ (λ_ g).inv) i =
      (f ≫ g) ◁ (λ_ i).hom ≫ (α_ f g i).hom ≫ (ρ_ f).inv ▷ (g ≫ i) := by
  unfold middleExchange; bicategory

end BraidedDualizability.BrTensModel

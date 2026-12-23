import Canon.PrTensor.Presentation.Proofs.Model4.CompB.MiddleExchange

/-!
# Exchanges along crossings of products

The laws of middle exchanges in the form in which they occur in planes: the acting 1-morphisms
are isomorphic to composites, and the crossings of these composites are composite crossings.

## Main definitions

* `BraidedDualizability.BrTensModel.leftMiddle`, `BraidedDualizability.BrTensModel.rightMiddle`:
  exchanges after a decomposition of the acting 1-morphism.

## Main results

* `BraidedDualizability.BrTensModel.leftMiddle_assoc`,
  `BraidedDualizability.BrTensModel.middle_assoc_mixed`,
  `BraidedDualizability.BrTensModel.rightMiddle_assoc`: associativity against the acting
  direction.
* `BraidedDualizability.BrTensModel.leftMiddle_regroup`,
  `BraidedDualizability.BrTensModel.rightMiddle_regroup`: compatibility with regrouping along
  the composed direction.
-/

open CategoryTheory Bicategory

namespace BraidedDualizability.BrTensModel

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

/-- An exchange after a decomposition of the 1-morphism acting on the left. -/
def leftMiddle {u v Z : a ⟶ a} (μ : u ≫ v ≅ Z) {m : a ⟶ b} {w : b ⟶ b}
    (δ : v ≫ m ⟶ m ≫ w) (n : b ⟶ c) : Z ≫ m ≫ n ⟶ (u ≫ m) ≫ w ≫ n :=
  μ.inv ▷ (m ≫ n) ≫ middleExchange u δ n

/-- An exchange after a decomposition of the 1-morphism acting on the right. -/
def rightMiddle {z t Z : c ⟶ c} (μ : z ≫ t ≅ Z) {n : b ⟶ c} {y : b ⟶ b} (m : a ⟶ b)
    (η : n ≫ z ⟶ y ≫ n) : (m ≫ n) ≫ Z ⟶ (m ≫ y) ≫ n ≫ t :=
  (m ≫ n) ◁ μ.inv ≫ middleExchange m η t

/-- A pair of isomorphisms followed by its inverse and two regroupings is the regroupings. -/
theorem pair_cancel {p q r : B} {F F' F'' : p ⟶ q} {G G' G'' : q ⟶ r} (f : F ≅ F') (g : G ≅ G')
    (φ : F ⟶ F'') (ψ : G ⟶ G'') :
    f.hom ▷ G ≫ F' ◁ g.hom ≫ (f.inv ≫ φ) ▷ G' ≫ F'' ◁ (g.inv ≫ ψ) = φ ▷ G ≫ F'' ◁ ψ := by
  rw [← Category.assoc (F' ◁ g.hom), whisker_exchange, Category.assoc, ← comp_whiskerRight_assoc,
    Iso.hom_inv_id_assoc, ← whiskerLeft_comp, Iso.hom_inv_id_assoc]

/-- Two actions on the left, one after the other. -/
theorem leftMiddle_assoc {u₁ u₂ v₁ v₂ X Y Z₁ Z₂ T T' : a ⟶ a} {w₁ w₂ W : b ⟶ b} {m : a ⟶ b}
    {n : b ⟶ c} (μX : u₁ ≫ u₂ ≅ X) (μY : v₁ ≫ v₂ ≅ Y) (μ₁ : u₁ ≫ v₁ ≅ Z₁) (μ₂ : u₂ ≫ v₂ ≅ Z₂)
    (μT : Z₁ ≫ Z₂ ≅ T) (μT' : X ≫ Y ≅ T') (μW : w₁ ≫ w₂ ≅ W) (t : T ⟶ T')
    (γ : v₁ ≫ u₂ ⟶ u₂ ≫ v₁) (δ₁ : v₁ ≫ m ⟶ m ≫ w₁) (δ₂ : v₂ ≫ m ⟶ m ≫ w₂)
    (δ : Y ≫ m ⟶ m ≫ W)
    (ht : t = μT.inv ≫ μ₁.inv ▷ Z₂ ≫ (u₁ ≫ v₁) ◁ μ₂.inv ≫ middleExchange u₁ γ v₂ ≫
      (μX.hom ▷ (v₁ ≫ v₂) ≫ X ◁ μY.hom) ≫ μT'.hom)
    (hδ : μY.hom ▷ m ≫ δ =
      ((α_ v₁ v₂ m).hom ≫ v₁ ◁ δ₂ ≫ (α_ v₁ m w₂).inv ≫ δ₁ ▷ w₂ ≫ (α_ m w₁ w₂).hom) ≫ m ◁ μW.hom) :
    t ▷ (m ≫ n) ≫ leftMiddle μT' δ n ≫
        (μX.inv ▷ m ≫ (α_ u₁ u₂ m).hom) ▷ (W ≫ n) ≫
          (u₁ ≫ u₂ ≫ m) ◁ (μW.inv ▷ n ≫ (α_ w₁ w₂ n).hom) =
      (μT.inv ▷ (m ≫ n) ≫ (α_ Z₁ Z₂ (m ≫ n)).hom) ≫ Z₁ ◁ leftMiddle μ₂ δ₂ n ≫
        leftMiddle μ₁
          ((α_ v₁ u₂ m).inv ≫ γ ▷ m ≫ (α_ u₂ v₁ m).hom ≫ u₂ ◁ δ₁ ≫ (α_ u₂ m w₁).inv)
          (w₂ ≫ n) := by
  have nat := middleExchange_naturality μX.hom μY.hom (𝟙 m) (𝟙 m) μW.hom (𝟙 n)
    ((α_ v₁ v₂ m).hom ≫ v₁ ◁ δ₂ ≫ (α_ v₁ m w₂).inv ≫ δ₁ ▷ w₂ ≫ (α_ m w₁ w₂).hom) δ
    (by simpa using hδ)
  simp only [id_whiskerRight, whiskerLeft_id, Category.comp_id] at nat
  have cancel := pair_cancel (whiskerRightIso μX m) (whiskerRightIso μW n)
    (α_ u₁ u₂ m).hom (α_ w₁ w₂ n).hom
  simp only [whiskerRightIso_hom, whiskerRightIso_inv] at cancel
  calc _ = 𝟙 _ ⊗≫ μT.inv ▷ (m ≫ n) ⊗≫ (μ₁.inv ▷ Z₂ ≫ (u₁ ≫ v₁) ◁ μ₂.inv) ▷ (m ≫ n) ⊗≫
          middleExchange u₁ γ v₂ ▷ (m ≫ n) ⊗≫
          ((μX.hom ▷ (v₁ ≫ v₂) ≫ X ◁ μY.hom) ▷ (m ≫ n) ≫ (μT'.hom ≫ μT'.inv) ▷ (m ≫ n) ≫
            middleExchange X δ n) ≫
          (μX.inv ▷ m ≫ (α_ u₁ u₂ m).hom) ▷ (W ≫ n) ≫
            (u₁ ≫ u₂ ≫ m) ◁ (μW.inv ▷ n ≫ (α_ w₁ w₂ n).hom) := by
        rw [ht]; unfold leftMiddle; bicategory
    _ = 𝟙 _ ⊗≫ μT.inv ▷ (m ≫ n) ⊗≫ (μ₁.inv ▷ Z₂ ≫ (u₁ ≫ v₁) ◁ μ₂.inv) ▷ (m ≫ n) ⊗≫
          middleExchange u₁ γ v₂ ▷ (m ≫ n) ⊗≫
          (middleExchange (u₁ ≫ u₂)
            ((α_ v₁ v₂ m).hom ≫ v₁ ◁ δ₂ ≫ (α_ v₁ m w₂).inv ≫ δ₁ ▷ w₂ ≫ (α_ m w₁ w₂).hom) n ≫
              (μX.hom ▷ m) ▷ ((w₁ ≫ w₂) ≫ n) ≫
            (X ≫ m) ◁ μW.hom ▷ n) ≫
          (μX.inv ▷ m ≫ (α_ u₁ u₂ m).hom) ▷ (W ≫ n) ≫
            (u₁ ≫ u₂ ≫ m) ◁ (μW.inv ▷ n ≫ (α_ w₁ w₂ n).hom) := by
        rw [Iso.hom_inv_id, id_whiskerRight, Category.id_comp, nat]
    _ = 𝟙 _ ⊗≫ μT.inv ▷ (m ≫ n) ⊗≫ (μ₁.inv ▷ Z₂ ≫ (u₁ ≫ v₁) ◁ μ₂.inv) ▷ (m ≫ n) ⊗≫
          (middleExchange u₁ γ v₂ ▷ (m ≫ n) ≫ middleExchange (u₁ ≫ u₂)
            ((α_ v₁ v₂ m).hom ≫ v₁ ◁ δ₂ ≫ (α_ v₁ m w₂).inv ≫ δ₁ ▷ w₂ ≫ (α_ m w₁ w₂).hom) n ≫
            (α_ u₁ u₂ m).hom ▷ ((w₁ ≫ w₂) ≫ n) ≫ (u₁ ≫ u₂ ≫ m) ◁ (α_ w₁ w₂ n).hom) := by
        simp only [Category.assoc]
        rw [cancel]
        bicategory
    _ = 𝟙 _ ⊗≫ μT.inv ▷ (m ≫ n) ⊗≫
          (μ₁.inv ▷ (Z₂ ≫ m ≫ n) ≫ (u₁ ≫ v₁) ◁ leftMiddle μ₂ δ₂ n) ⊗≫
          middleExchange u₁
            ((α_ v₁ u₂ m).inv ≫ γ ▷ m ≫ (α_ u₂ v₁ m).hom ≫ u₂ ◁ δ₁ ≫ (α_ u₂ m w₁).inv)
            (w₂ ≫ n) := by
        rw [middleExchange_left_left]
        unfold leftMiddle
        bicategory
    _ = _ := by
        rw [← whisker_exchange]
        unfold leftMiddle
        bicategory

/-- An action on the left and one on the right. -/
theorem middle_assoc_mixed {u v Z : a ⟶ a} {w y : b ⟶ b} {z t Z' : c ⟶ c} {m : a ⟶ b}
    {n : b ⟶ c} (μ₁ : u ≫ v ≅ Z) (μ₂ : z ≫ t ≅ Z') (δ : v ≫ m ⟶ m ≫ w) (η : n ≫ z ⟶ y ≫ n)
    (κ : w ≫ y ⟶ y ≫ w) :
    leftMiddle μ₁ δ n ▷ Z' ≫
        rightMiddle μ₂ (u ≫ m)
          ((α_ w n z).hom ≫ w ◁ η ≫ (α_ w y n).inv ≫ κ ▷ n ≫ (α_ y w n).hom) ≫
          (α_ u m y).hom ▷ ((w ≫ n) ≫ t) ≫ (u ≫ m ≫ y) ◁ (α_ w n t).hom =
      (α_ Z (m ≫ n) Z').hom ≫ Z ◁ rightMiddle μ₂ m η ≫
        leftMiddle μ₁
          ((α_ v m y).inv ≫ δ ▷ y ≫ (α_ m w y).hom ≫ m ◁ κ ≫ (α_ m y w).inv) (n ≫ t) := by
  calc _ = 𝟙 _ ⊗≫ μ₁.inv ▷ (m ≫ n) ▷ Z' ⊗≫
          (middleExchange u δ n ▷ Z' ≫ ((u ≫ m) ≫ w ≫ n) ◁ μ₂.inv) ⊗≫
          middleExchange (u ≫ m)
            ((α_ w n z).hom ≫ w ◁ η ≫ (α_ w y n).inv ≫ κ ▷ n ≫ (α_ y w n).hom) t ≫
          (α_ u m y).hom ▷ ((w ≫ n) ≫ t) ≫ (u ≫ m ≫ y) ◁ (α_ w n t).hom := by
        unfold leftMiddle rightMiddle; bicategory
    _ = 𝟙 _ ⊗≫ μ₁.inv ▷ (m ≫ n) ▷ Z' ⊗≫ ((u ≫ v) ≫ m ≫ n) ◁ μ₂.inv ⊗≫
          (middleExchange u δ n ▷ (z ≫ t) ≫ middleExchange (u ≫ m)
            ((α_ w n z).hom ≫ w ◁ η ≫ (α_ w y n).inv ≫ κ ▷ n ≫ (α_ y w n).hom) t ≫
          (α_ u m y).hom ▷ ((w ≫ n) ≫ t) ≫ (u ≫ m ≫ y) ◁ (α_ w n t).hom) := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (μ₁.inv ▷ ((m ≫ n) ≫ Z') ≫ (u ≫ v) ◁ rightMiddle μ₂ m η) ⊗≫
          middleExchange u
            ((α_ v m y).inv ≫ δ ▷ y ≫ (α_ m w y).hom ≫ m ◁ κ ≫ (α_ m y w).inv) (n ≫ t) := by
        rw [middleExchange_left_right]
        unfold rightMiddle
        bicategory
    _ = _ := by
        rw [← whisker_exchange]
        unfold leftMiddle
        bicategory

/-- Two actions on the right, one after the other. -/
theorem rightMiddle_assoc {z₁ z₂ t₁ t₂ X Y Z₁ Z₂ T T' : c ⟶ c} {y₁ y₂ W : b ⟶ b} {m : a ⟶ b}
    {n : b ⟶ c} (μX : z₁ ≫ z₂ ≅ X) (μY : t₁ ≫ t₂ ≅ Y) (μ₁ : z₁ ≫ t₁ ≅ Z₁) (μ₂ : z₂ ≫ t₂ ≅ Z₂)
    (μT : Z₁ ≫ Z₂ ≅ T) (μT' : X ≫ Y ≅ T') (μW : y₁ ≫ y₂ ≅ W) (τ : T ⟶ T')
    (κ : t₁ ≫ z₂ ⟶ z₂ ≫ t₁) (η₁ : n ≫ z₁ ⟶ y₁ ≫ n) (η₂ : n ≫ z₂ ⟶ y₂ ≫ n)
    (η : n ≫ X ⟶ W ≫ n)
    (hτ : τ = μT.inv ≫ μ₁.inv ▷ Z₂ ≫ (z₁ ≫ t₁) ◁ μ₂.inv ≫ middleExchange z₁ κ t₂ ≫
      (μX.hom ▷ (t₁ ≫ t₂) ≫ X ◁ μY.hom) ≫ μT'.hom)
    (hη : n ◁ μX.hom ≫ η =
      ((α_ n z₁ z₂).inv ≫ η₁ ▷ z₂ ≫ (α_ y₁ n z₂).hom ≫ y₁ ◁ η₂ ≫ (α_ y₁ y₂ n).inv) ≫
        μW.hom ▷ n) :
    rightMiddle μ₁ m η₁ ▷ Z₂ ≫
        rightMiddle μ₂ (m ≫ y₁)
          ((α_ n t₁ z₂).hom ≫ n ◁ κ ≫ (α_ n z₂ t₁).inv ≫ η₂ ▷ t₁ ≫ (α_ y₂ n t₁).hom) ≫
          ((α_ m y₁ y₂).hom ≫ m ◁ μW.hom) ▷ ((n ≫ t₁) ≫ t₂) ≫
            (m ≫ W) ◁ ((α_ n t₁ t₂).hom ≫ n ◁ μY.hom) =
      ((α_ (m ≫ n) Z₁ Z₂).hom ≫ (m ≫ n) ◁ μT.hom) ≫ (m ≫ n) ◁ τ ≫ rightMiddle μT' m η := by
  have nat := middleExchange_naturality (𝟙 m) (𝟙 n) μX.hom μW.hom (𝟙 n) μY.hom
    ((α_ n z₁ z₂).inv ≫ η₁ ▷ z₂ ≫ (α_ y₁ n z₂).hom ≫ y₁ ◁ η₂ ≫ (α_ y₁ y₂ n).inv) η
    (by simpa using hη)
  simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp] at nat
  calc _ = 𝟙 _ ⊗≫ ((m ≫ n) ◁ μ₁.inv) ▷ Z₂ ⊗≫
          (middleExchange m η₁ t₁ ▷ Z₂ ≫ ((m ≫ y₁) ≫ n ≫ t₁) ◁ μ₂.inv) ⊗≫
          middleExchange (m ≫ y₁)
            ((α_ n t₁ z₂).hom ≫ n ◁ κ ≫ (α_ n z₂ t₁).inv ≫ η₂ ▷ t₁ ≫ (α_ y₂ n t₁).hom) t₂ ≫
          ((α_ m y₁ y₂).hom ≫ m ◁ μW.hom) ▷ ((n ≫ t₁) ≫ t₂) ≫
            (m ≫ W) ◁ ((α_ n t₁ t₂).hom ≫ n ◁ μY.hom) := by
        unfold rightMiddle; bicategory
    _ = 𝟙 _ ⊗≫ ((m ≫ n) ◁ μ₁.inv) ▷ Z₂ ⊗≫ ((m ≫ n) ≫ z₁ ≫ t₁) ◁ μ₂.inv ⊗≫
          (middleExchange m η₁ t₁ ▷ (z₂ ≫ t₂) ≫ middleExchange (m ≫ y₁)
            ((α_ n t₁ z₂).hom ≫ n ◁ κ ≫ (α_ n z₂ t₁).inv ≫ η₂ ▷ t₁ ≫ (α_ y₂ n t₁).hom) t₂ ≫
          ((α_ m y₁ y₂).hom ▷ ((n ≫ t₁) ≫ t₂) ≫
            ((m ◁ μW.hom) ▷ ((n ≫ t₁) ≫ t₂) ≫ (m ≫ W) ◁ (α_ n t₁ t₂).hom) ≫
              (m ≫ W) ◁ n ◁ μY.hom)) := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ((m ≫ n) ◁ μ₁.inv) ▷ Z₂ ⊗≫ ((m ≫ n) ≫ z₁ ≫ t₁) ◁ μ₂.inv ⊗≫
          (middleExchange m η₁ t₁ ▷ (z₂ ≫ t₂) ≫ middleExchange (m ≫ y₁)
            ((α_ n t₁ z₂).hom ≫ n ◁ κ ≫ (α_ n z₂ t₁).inv ≫ η₂ ▷ t₁ ≫ (α_ y₂ n t₁).hom) t₂ ≫
          (α_ m y₁ y₂).hom ▷ ((n ≫ t₁) ≫ t₂) ≫ (m ≫ y₁ ≫ y₂) ◁ (α_ n t₁ t₂).hom) ⊗≫
            (m ◁ μW.hom) ▷ (n ≫ t₁ ≫ t₂) ⊗≫ (m ≫ W) ◁ n ◁ μY.hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ((m ≫ n) ◁ μ₁.inv) ▷ Z₂ ⊗≫ ((m ≫ n) ≫ z₁ ≫ t₁) ◁ μ₂.inv ⊗≫
          (m ≫ n) ◁ middleExchange z₁ κ t₂ ⊗≫
          (middleExchange m
              ((α_ n z₁ z₂).inv ≫ η₁ ▷ z₂ ≫ (α_ y₁ n z₂).hom ≫ y₁ ◁ η₂ ≫ (α_ y₁ y₂ n).inv)
              (t₁ ≫ t₂) ≫
            (m ◁ μW.hom) ▷ (n ≫ t₁ ≫ t₂) ≫ (m ≫ W) ◁ n ◁ μY.hom) ⊗≫ 𝟙 _ := by
        rw [middleExchange_right_right]; bicategory
    _ = _ := by
        rw [← nat, hτ]
        unfold rightMiddle
        simp only [whiskerLeft_comp, Category.assoc, whiskerLeft_hom_inv_assoc]
        bicategory

/-- An action on the left commutes with regrouping along the composed direction. -/
theorem leftMiddle_regroup {d : B} {u v₂ v₃ X Y T T' : a ⟶ a} {w₂ w₃ W : b ⟶ b} {w₃' : c ⟶ c}
    {m₁ : a ⟶ b} {m₂ : b ⟶ c} {m₃ : c ⟶ d} (μX : u ≫ v₂ ≅ X) (μY : v₂ ≫ v₃ ≅ Y)
    (μT : X ≫ v₃ ≅ T) (μT' : u ≫ Y ≅ T') (μW : w₂ ≫ w₃ ≅ W) (τ : T ⟶ T')
    (δ₂ : v₂ ≫ m₁ ⟶ m₁ ≫ w₂) (δ₃ : v₃ ≫ m₁ ⟶ m₁ ≫ w₃) (δ₃' : w₃ ≫ m₂ ⟶ m₂ ≫ w₃')
    (δ : Y ≫ m₁ ⟶ m₁ ≫ W)
    (hτ : τ = μT.inv ≫ μX.inv ▷ v₃ ≫ (α_ u v₂ v₃).hom ≫ u ◁ μY.hom ≫ μT'.hom)
    (hδ : μY.hom ▷ m₁ ≫ δ =
      ((α_ v₂ v₃ m₁).hom ≫ v₂ ◁ δ₃ ≫ (α_ v₂ m₁ w₃).inv ≫ δ₂ ▷ w₃ ≫ (α_ m₁ w₂ w₃).hom) ≫
        m₁ ◁ μW.hom) :
    leftMiddle μT
          ((α_ v₃ m₁ m₂).inv ≫ δ₃ ▷ m₂ ≫ (α_ m₁ w₃ m₂).hom ≫ m₁ ◁ δ₃' ≫ (α_ m₁ m₂ w₃').inv) m₃ ≫
        leftMiddle μX δ₂ m₂ ▷ (w₃' ≫ m₃) ≫ (α_ (u ≫ m₁) (w₂ ≫ m₂) (w₃' ≫ m₃)).hom =
      (τ ▷ ((m₁ ≫ m₂) ≫ m₃) ≫ T' ◁ (α_ m₁ m₂ m₃).hom) ≫ leftMiddle μT' δ (m₂ ≫ m₃) ≫
        (u ≫ m₁) ◁ leftMiddle μW δ₃' m₃ := by
  have nat := middleExchange_naturality (𝟙 u) μY.hom (𝟙 m₁) (𝟙 m₁) μW.hom (𝟙 (m₂ ≫ m₃))
    ((α_ v₂ v₃ m₁).hom ≫ v₂ ◁ δ₃ ≫ (α_ v₂ m₁ w₃).inv ≫ δ₂ ▷ w₃ ≫ (α_ m₁ w₂ w₃).hom) δ
    (by simpa using hδ)
  simp only [id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.id_comp] at nat
  have ex := middleExchange_naturality μX.inv (𝟙 v₃) (𝟙 (m₁ ≫ m₂)) (𝟙 (m₁ ≫ m₂)) (𝟙 w₃') (𝟙 m₃)
    ((α_ v₃ m₁ m₂).inv ≫ δ₃ ▷ m₂ ≫ (α_ m₁ w₃ m₂).hom ≫ m₁ ◁ δ₃' ≫ (α_ m₁ m₂ w₃').inv)
    ((α_ v₃ m₁ m₂).inv ≫ δ₃ ▷ m₂ ≫ (α_ m₁ w₃ m₂).hom ≫ m₁ ◁ δ₃' ≫ (α_ m₁ m₂ w₃').inv)
    (by simp)
  simp only [id_whiskerRight, whiskerLeft_id, Category.comp_id] at ex
  calc _ = 𝟙 _ ⊗≫ μT.inv ▷ ((m₁ ≫ m₂) ≫ m₃) ⊗≫
          (middleExchange X
              ((α_ v₃ m₁ m₂).inv ≫ δ₃ ▷ m₂ ≫ (α_ m₁ w₃ m₂).hom ≫ m₁ ◁ δ₃' ≫ (α_ m₁ m₂ w₃').inv)
              m₃ ≫
            (μX.inv ▷ (m₁ ≫ m₂)) ▷ (w₃' ≫ m₃)) ⊗≫
          middleExchange u δ₂ m₂ ▷ (w₃' ≫ m₃) ≫ (α_ (u ≫ m₁) (w₂ ≫ m₂) (w₃' ≫ m₃)).hom := by
        unfold leftMiddle; bicategory
    _ = 𝟙 _ ⊗≫ μT.inv ▷ ((m₁ ≫ m₂) ≫ m₃) ⊗≫ (μX.inv ▷ v₃) ▷ ((m₁ ≫ m₂) ≫ m₃) ⊗≫
          (middleExchange (u ≫ v₂)
              ((α_ v₃ m₁ m₂).inv ≫ δ₃ ▷ m₂ ≫ (α_ m₁ w₃ m₂).hom ≫ m₁ ◁ δ₃' ≫ (α_ m₁ m₂ w₃').inv)
              m₃ ≫
          middleExchange u δ₂ m₂ ▷ (w₃' ≫ m₃) ≫ (α_ (u ≫ m₁) (w₂ ≫ m₂) (w₃' ≫ m₃)).hom) := by
        rw [← ex]; bicategory
    _ = 𝟙 _ ⊗≫ μT.inv ▷ ((m₁ ≫ m₂) ≫ m₃) ⊗≫ (μX.inv ▷ v₃) ▷ ((m₁ ≫ m₂) ≫ m₃) ⊗≫
          middleExchange u
            ((α_ v₂ v₃ m₁).hom ≫ v₂ ◁ δ₃ ≫ (α_ v₂ m₁ w₃).inv ≫ δ₂ ▷ w₃ ≫ (α_ m₁ w₂ w₃).hom)
            (m₂ ≫ m₃) ⊗≫
          (u ≫ m₁) ◁ (μW.hom ≫ μW.inv) ▷ (m₂ ≫ m₃) ⊗≫
          (u ≫ m₁) ◁ middleExchange w₂ δ₃' m₃ := by
        rw [middleExchange_assoc_left, Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ μT.inv ▷ ((m₁ ≫ m₂) ≫ m₃) ⊗≫ (μX.inv ▷ v₃) ▷ ((m₁ ≫ m₂) ≫ m₃) ⊗≫
          (middleExchange u
              ((α_ v₂ v₃ m₁).hom ≫ v₂ ◁ δ₃ ≫ (α_ v₂ m₁ w₃).inv ≫ δ₂ ▷ w₃ ≫ (α_ m₁ w₂ w₃).hom)
              (m₂ ≫ m₃) ≫
            (u ≫ m₁) ◁ μW.hom ▷ (m₂ ≫ m₃)) ⊗≫
          (u ≫ m₁) ◁ leftMiddle μW δ₃' m₃ := by
        unfold leftMiddle; bicategory
    _ = _ := by
        rw [← nat, hτ]
        unfold leftMiddle
        simp only [comp_whiskerRight, Category.assoc]
        rw [← whisker_exchange_assoc μT'.hom, hom_inv_whiskerRight_assoc]
        bicategory

/-- An action on the right commutes with regrouping along the composed direction. -/
theorem rightMiddle_regroup {p q r d : B} {z₁ z₂ t X Y T T' : d ⟶ d} {y₁' y₂ W : r ⟶ r}
    {y₁ : q ⟶ q} {m₁ : p ⟶ q} {m₂ : q ⟶ r} {m₃ : r ⟶ d} (μX : z₁ ≫ z₂ ≅ X)
    (μY : z₂ ≫ t ≅ Y) (μT : X ≫ t ≅ T) (μT' : z₁ ≫ Y ≅ T') (μW : y₁' ≫ y₂ ≅ W) (τ : T ⟶ T')
    (η₁ : m₂ ≫ y₁' ⟶ y₁ ≫ m₂) (η₁' : m₃ ≫ z₁ ⟶ y₁' ≫ m₃) (η₂ : m₃ ≫ z₂ ⟶ y₂ ≫ m₃)
    (η : m₃ ≫ X ⟶ W ≫ m₃)
    (hτ : τ = μT.inv ≫ μX.inv ▷ t ≫ (α_ z₁ z₂ t).hom ≫ z₁ ◁ μY.hom ≫ μT'.hom)
    (hη : m₃ ◁ μX.hom ≫ η =
      ((α_ m₃ z₁ z₂).inv ≫ η₁' ▷ z₂ ≫ (α_ y₁' m₃ z₂).hom ≫ y₁' ◁ η₂ ≫ (α_ y₁' y₂ m₃).inv) ≫
        μW.hom ▷ m₃) :
    rightMiddle μT (m₁ ≫ m₂) η ≫ rightMiddle μW m₁ η₁ ▷ (m₃ ≫ t) ≫
        (α_ (m₁ ≫ y₁) (m₂ ≫ y₂) (m₃ ≫ t)).hom =
      ((α_ m₁ m₂ m₃).hom ▷ T ≫ (m₁ ≫ m₂ ≫ m₃) ◁ τ) ≫
        rightMiddle μT' m₁
          ((α_ m₂ m₃ z₁).hom ≫ m₂ ◁ η₁' ≫ (α_ m₂ y₁' m₃).inv ≫ η₁ ▷ m₃ ≫ (α_ y₁ m₂ m₃).hom) ≫
        (m₁ ≫ y₁) ◁ rightMiddle μY m₂ η₂ := by
  have nat := middleExchange_naturality (𝟙 (m₁ ≫ m₂)) (𝟙 m₃) μX.hom μW.hom (𝟙 m₃) (𝟙 t)
    ((α_ m₃ z₁ z₂).inv ≫ η₁' ▷ z₂ ≫ (α_ y₁' m₃ z₂).hom ≫ y₁' ◁ η₂ ≫ (α_ y₁' y₂ m₃).inv) η
      (by simpa using hη)
  simp only [id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.id_comp] at nat
  have ex := middleExchange_naturality (𝟙 m₁) (𝟙 (m₂ ≫ m₃)) (𝟙 z₁) (𝟙 y₁) (𝟙 (m₂ ≫ m₃)) μY.hom
    ((α_ m₂ m₃ z₁).hom ≫ m₂ ◁ η₁' ≫ (α_ m₂ y₁' m₃).inv ≫ η₁ ▷ m₃ ≫ (α_ y₁ m₂ m₃).hom)
    ((α_ m₂ m₃ z₁).hom ≫ m₂ ◁ η₁' ≫ (α_ m₂ y₁' m₃).inv ≫ η₁ ▷ m₃ ≫ (α_ y₁ m₂ m₃).hom)
    (by simp)
  simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp] at ex
  calc _ = 𝟙 _ ⊗≫ ((m₁ ≫ m₂) ≫ m₃) ◁ μT.inv ⊗≫
          ((m₁ ≫ m₂) ≫ m₃) ◁ (μX.inv ≫ μX.hom) ▷ t ⊗≫
          middleExchange (m₁ ≫ m₂) η t ⊗≫
          rightMiddle μW m₁ η₁ ▷ (m₃ ≫ t) ≫ (α_ (m₁ ≫ y₁) (m₂ ≫ y₂) (m₃ ≫ t)).hom := by
        rw [Iso.inv_hom_id]; unfold rightMiddle; bicategory
    _ = 𝟙 _ ⊗≫ ((m₁ ≫ m₂) ≫ m₃) ◁ μT.inv ⊗≫ ((m₁ ≫ m₂) ≫ m₃) ◁ μX.inv ▷ t ⊗≫
          (((m₁ ≫ m₂) ≫ m₃) ◁ μX.hom ▷ t ≫ middleExchange (m₁ ≫ m₂) η t) ⊗≫
          rightMiddle μW m₁ η₁ ▷ (m₃ ≫ t) ≫ (α_ (m₁ ≫ y₁) (m₂ ≫ y₂) (m₃ ≫ t)).hom := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((m₁ ≫ m₂) ≫ m₃) ◁ μT.inv ⊗≫ ((m₁ ≫ m₂) ≫ m₃) ◁ μX.inv ▷ t ⊗≫
          middleExchange (m₁ ≫ m₂)
            ((α_ m₃ z₁ z₂).inv ≫ η₁' ▷ z₂ ≫ (α_ y₁' m₃ z₂).hom ≫ y₁' ◁ η₂ ≫ (α_ y₁' y₂ m₃).inv) t ⊗≫
          ((m₁ ≫ m₂) ◁ (μW.hom ≫ μW.inv)) ▷ (m₃ ≫ t) ⊗≫
          middleExchange m₁ η₁ y₂ ▷ (m₃ ≫ t) ≫ (α_ (m₁ ≫ y₁) (m₂ ≫ y₂) (m₃ ≫ t)).hom := by
        rw [nat]; unfold rightMiddle; bicategory
    _ = 𝟙 _ ⊗≫ ((m₁ ≫ m₂) ≫ m₃) ◁ μT.inv ⊗≫ ((m₁ ≫ m₂) ≫ m₃) ◁ μX.inv ▷ t ⊗≫
          (middleExchange (m₁ ≫ m₂)
            ((α_ m₃ z₁ z₂).inv ≫ η₁' ▷ z₂ ≫ (α_ y₁' m₃ z₂).hom ≫ y₁' ◁ η₂ ≫ (α_ y₁' y₂ m₃).inv) t ≫
          middleExchange m₁ η₁ y₂ ▷ (m₃ ≫ t) ≫ (α_ (m₁ ≫ y₁) (m₂ ≫ y₂) (m₃ ≫ t)).hom) := by
        rw [μW.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ ((m₁ ≫ m₂) ≫ m₃) ◁ μT.inv ⊗≫ ((m₁ ≫ m₂) ≫ m₃) ◁ μX.inv ▷ t ⊗≫
          middleExchange m₁
            ((α_ m₂ m₃ z₁).hom ≫ m₂ ◁ η₁' ≫ (α_ m₂ y₁' m₃).inv ≫ η₁ ▷ m₃ ≫ (α_ y₁ m₂ m₃).hom)
            (z₂ ≫ t) ⊗≫
          (m₁ ≫ y₁) ◁ (m₂ ≫ m₃) ◁ (μY.hom ≫ μY.inv) ⊗≫
          (m₁ ≫ y₁) ◁ middleExchange m₂ η₂ t := by
        rw [middleExchange_assoc_right, Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ ((m₁ ≫ m₂) ≫ m₃) ◁ μT.inv ⊗≫ ((m₁ ≫ m₂) ≫ m₃) ◁ μX.inv ▷ t ⊗≫
          (middleExchange m₁
            ((α_ m₂ m₃ z₁).hom ≫ m₂ ◁ η₁' ≫ (α_ m₂ y₁' m₃).inv ≫ η₁ ▷ m₃ ≫ (α_ y₁ m₂ m₃).hom)
            (z₂ ≫ t) ≫
          (m₁ ≫ y₁) ◁ (m₂ ≫ m₃) ◁ μY.hom) ⊗≫
          (m₁ ≫ y₁) ◁ rightMiddle μY m₂ η₂ := by
        unfold rightMiddle; bicategory
    _ = _ := by
        rw [← ex, hτ]
        unfold rightMiddle
        simp only [whiskerLeft_comp, Category.assoc, whiskerLeft_hom_inv_assoc]
        bicategory

end BraidedDualizability.BrTensModel

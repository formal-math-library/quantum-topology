import Canon.PrTensor.Presentation.Proofs.Model4.CompB.ExchangeLaws

/-!
# Exchanges along crossings of units

An exchange along the crossing of a unit is a regrouping by unitors, both when the unit is the
factor that crosses and when it is the one that is crossed.

## Main results

* `BraidedDualizability.BrTensModel.leftMiddle_unit`,
  `BraidedDualizability.BrTensModel.rightMiddle_unit`: both acting factors are units.
* `BraidedDualizability.BrTensModel.leftMiddle_leftUnitor`,
  `BraidedDualizability.BrTensModel.leftMiddle_rightUnitor`,
  `BraidedDualizability.BrTensModel.rightMiddle_leftUnitor`,
  `BraidedDualizability.BrTensModel.rightMiddle_rightUnitor`: one of the cells is a unit.
-/

open CategoryTheory Bicategory

namespace BraidedDualizability.BrTensModel

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

/-- Units acting on the left of a composite act on both factors. -/
theorem leftMiddle_unit {E Z Z₀ : a ⟶ a} {F : b ⟶ b} {m : a ⟶ b} {n : b ⟶ c} (e : 𝟙 a ≅ E)
    (f : 𝟙 b ≅ F) (e₀ : 𝟙 a ≅ Z₀) (μ : E ≫ E ≅ Z) (τ : Z₀ ⟶ Z) (δ : E ≫ m ⟶ m ≫ F)
    (hτ : τ ≫ μ.inv = e₀.inv ≫ e.hom ≫ (λ_ E).inv ≫ e.hom ▷ E)
    (hδ : e.hom ▷ m ≫ δ = (λ_ m).hom ≫ (ρ_ m).inv ≫ m ◁ f.hom) :
    τ ▷ (m ≫ n) ≫ leftMiddle μ δ n ≫ (e.inv ▷ m ≫ (λ_ m).hom) ▷ (F ≫ n) ≫
        m ◁ (f.inv ▷ n ≫ (λ_ n).hom) =
      e₀.inv ▷ (m ≫ n) ≫ (λ_ (m ≫ n)).hom := by
  have hδ' : δ = e.inv ▷ m ≫ (λ_ m).hom ≫ (ρ_ m).inv ≫ m ◁ f.hom := by
    rw [← hδ, inv_hom_whiskerRight_assoc]
  unfold leftMiddle
  rw [Category.assoc, ← comp_whiskerRight_assoc, hτ, hδ']
  calc _ = 𝟙 _ ⊗≫ e₀.inv ▷ (m ≫ n) ⊗≫ e.hom ▷ (m ≫ n) ⊗≫
          (e.hom ▷ (E ≫ m ≫ n) ≫ E ◁ e.inv ▷ (m ≫ n)) ⊗≫
          ((E ≫ m) ◁ (f.hom ▷ n) ≫ (e.inv ▷ m) ▷ (F ≫ n)) ⊗≫
          m ◁ f.inv ▷ n ⊗≫ 𝟙 _ := by
        unfold middleExchange; bicategory
    _ = 𝟙 _ ⊗≫ e₀.inv ▷ (m ≫ n) ⊗≫ (e.hom ≫ e.inv) ▷ (m ≫ n) ⊗≫
          (e.hom ≫ e.inv) ▷ (m ≫ n) ⊗≫
          m ◁ (f.hom ≫ f.inv) ▷ n ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, whisker_exchange (e.inv ▷ m)]; bicategory
    _ = _ := by
        simp only [Iso.hom_inv_id]; bicategory

/-- Units acting on the right of a composite act on both factors. -/
theorem rightMiddle_unit {E Z Z₀ : c ⟶ c} {F : b ⟶ b} {m : a ⟶ b} {n : b ⟶ c} (e : 𝟙 c ≅ E)
    (f : 𝟙 b ≅ F) (e₀ : 𝟙 c ≅ Z₀) (μ : E ≫ E ≅ Z) (τ : Z₀ ⟶ Z) (η : n ≫ E ⟶ F ≫ n)
    (hτ : τ ≫ μ.inv = e₀.inv ≫ e.hom ≫ (λ_ E).inv ≫ e.hom ▷ E)
    (hη : n ◁ e.hom ≫ η = (ρ_ n).hom ≫ (λ_ n).inv ≫ f.hom ▷ n) :
    (m ≫ n) ◁ τ ≫ rightMiddle μ m η ≫ (m ◁ f.inv ≫ (ρ_ m).hom) ▷ (n ≫ E) ≫
        m ◁ (n ◁ e.inv ≫ (ρ_ n).hom) =
      (m ≫ n) ◁ e₀.inv ≫ (ρ_ (m ≫ n)).hom := by
  have hη' : η = n ◁ e.inv ≫ (ρ_ n).hom ≫ (λ_ n).inv ≫ f.hom ▷ n := by
    rw [← hη, whiskerLeft_inv_hom_assoc]
  unfold rightMiddle
  rw [Category.assoc, ← whiskerLeft_comp_assoc, hτ, hη']
  calc _ = 𝟙 _ ⊗≫ (m ≫ n) ◁ e₀.inv ⊗≫ (m ≫ n) ◁ e.hom ⊗≫
          (m ≫ n) ◁ (e.hom ≫ e.inv) ▷ E ⊗≫
          m ◁ (f.hom ≫ f.inv) ▷ (n ≫ E) ⊗≫
          (m ≫ n) ◁ e.inv ⊗≫ 𝟙 _ := by
        unfold middleExchange; bicategory
    _ = 𝟙 _ ⊗≫ (m ≫ n) ◁ e₀.inv ⊗≫ (m ≫ n) ◁ (e.hom ≫ e.inv) ⊗≫ 𝟙 _ := by
        conv_lhs => simp only [Iso.hom_inv_id]
        bicategory
    _ = _ := by
        simp only [Iso.hom_inv_id]; bicategory

/-- An exchange over a unit cell on the left, followed by left unitors, is a left unitor. -/
theorem leftMiddle_leftUnitor {E v Z : a ⟶ a} {n : a ⟶ c} (e : 𝟙 a ≅ E) (μ : E ≫ v ≅ Z)
    (l : Z ⟶ v) (hl : e.inv ▷ v ≫ (λ_ v).hom = μ.hom ≫ l) :
    leftMiddle μ ((ρ_ v).hom ≫ (λ_ v).inv) n ≫
        (e.inv ▷ 𝟙 a ≫ (λ_ (𝟙 a)).hom) ▷ (v ≫ n) ≫ (λ_ (v ≫ n)).hom =
      l ▷ (𝟙 a ≫ n) ≫ v ◁ (λ_ n).hom := by
  have hl' : l = μ.inv ≫ e.inv ▷ v ≫ (λ_ v).hom := (Iso.eq_inv_comp _).mpr hl.symm
  subst hl'
  unfold leftMiddle
  rw [middleExchange_unit']
  calc _ = 𝟙 _ ⊗≫ μ.inv ▷ (𝟙 a ≫ n) ⊗≫ e.inv ▷ (v ≫ n) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by bicategory

/-- An exchange over a unit cell on the right, followed by right unitors, is a right unitor. -/
theorem leftMiddle_rightUnitor {u E Z : a ⟶ a} {F : b ⟶ b} {m : a ⟶ b} (e : 𝟙 a ≅ E)
    (f : 𝟙 b ≅ F) (μ : u ≫ E ≅ Z) (l : Z ⟶ u) (δ : E ≫ m ⟶ m ≫ F)
    (hl : u ◁ e.inv ≫ (ρ_ u).hom = μ.hom ≫ l)
    (hδ : e.hom ▷ m ≫ δ = (λ_ m).hom ≫ (ρ_ m).inv ≫ m ◁ f.hom) :
    leftMiddle μ δ (𝟙 b) ≫ (u ≫ m) ◁ (f.inv ▷ 𝟙 b ≫ (λ_ (𝟙 b)).hom) ≫ (ρ_ (u ≫ m)).hom =
      l ▷ (m ≫ 𝟙 b) ≫ u ◁ (ρ_ m).hom := by
  have hl' : l = μ.inv ≫ u ◁ e.inv ≫ (ρ_ u).hom := (Iso.eq_inv_comp _).mpr hl.symm
  subst hl'
  have hδ' : δ = e.inv ▷ m ≫ (λ_ m).hom ≫ (ρ_ m).inv ≫ m ◁ f.hom := by
    rw [← hδ, inv_hom_whiskerRight_assoc]
  unfold leftMiddle
  rw [hδ']
  calc _ = 𝟙 _ ⊗≫ μ.inv ▷ (m ≫ 𝟙 b) ⊗≫ u ◁ e.inv ▷ m ⊗≫
          (u ≫ m) ◁ (f.hom ≫ f.inv) ⊗≫ 𝟙 _ := by
        unfold middleExchange; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- An exchange over a unit cell on the left, followed by left unitors, is a left unitor. -/
theorem rightMiddle_leftUnitor {E t Z : c ⟶ c} {F : b ⟶ b} {n : b ⟶ c} (e : 𝟙 c ≅ E)
    (f : 𝟙 b ≅ F) (μ : E ≫ t ≅ Z) (l : Z ⟶ t) (η : n ≫ E ⟶ F ≫ n)
    (hl : e.inv ▷ t ≫ (λ_ t).hom = μ.hom ≫ l)
    (hη : n ◁ e.hom ≫ η = (ρ_ n).hom ≫ (λ_ n).inv ≫ f.hom ▷ n) :
    rightMiddle μ (𝟙 b) η ≫ (𝟙 b ◁ f.inv ≫ (ρ_ (𝟙 b)).hom) ▷ (n ≫ t) ≫ (λ_ (n ≫ t)).hom =
      (λ_ n).hom ▷ Z ≫ n ◁ l := by
  have hl' : l = μ.inv ≫ e.inv ▷ t ≫ (λ_ t).hom := (Iso.eq_inv_comp _).mpr hl.symm
  subst hl'
  have hη' : η = n ◁ e.inv ≫ (ρ_ n).hom ≫ (λ_ n).inv ≫ f.hom ▷ n := by
    rw [← hη, whiskerLeft_inv_hom_assoc]
  unfold rightMiddle
  rw [hη']
  calc _ = 𝟙 _ ⊗≫ n ◁ μ.inv ⊗≫ n ◁ e.inv ▷ t ⊗≫ (f.hom ≫ f.inv) ▷ (n ≫ t) ⊗≫ 𝟙 _ := by
        unfold middleExchange; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- An exchange over a unit cell on the right, followed by right unitors, is a right unitor. -/
theorem rightMiddle_rightUnitor {z E Z : c ⟶ c} {m : a ⟶ c} (e : 𝟙 c ≅ E) (μ : z ≫ E ≅ Z)
    (l : Z ⟶ z) (hl : z ◁ e.inv ≫ (ρ_ z).hom = μ.hom ≫ l) :
    rightMiddle μ m ((λ_ z).hom ≫ (ρ_ z).inv) ≫
        (m ≫ z) ◁ (𝟙 c ◁ e.inv ≫ (ρ_ (𝟙 c)).hom) ≫ (ρ_ (m ≫ z)).hom =
      (ρ_ m).hom ▷ Z ≫ m ◁ l := by
  have hl' : l = μ.inv ≫ z ◁ e.inv ≫ (ρ_ z).hom := (Iso.eq_inv_comp _).mpr hl.symm
  subst hl'
  unfold rightMiddle
  rw [middleExchange_unit]
  calc _ = 𝟙 _ ⊗≫ (m ≫ 𝟙 c) ◁ μ.inv ⊗≫ ((m ≫ z) ◁ e.inv) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by bicategory

end BraidedDualizability.BrTensModel

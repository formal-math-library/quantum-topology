import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentralUnit

/-!
# Exchanges with one acting factor and one cell a unit

Where one of the two acting objects is the unit and one of the two cells is the unit of the
collage, an exchange of a central system is either a regrouping by unitors or the crossing of the
other object and the other cell. So the exchanges determine the crossings.

## Main results

* `BraidedDualizability.BrTensModel.CentralSystem.leftExchange_outer`,
  `BraidedDualizability.BrTensModel.CentralSystem.rightExchange_outer`: the regroupings.
* `BraidedDualizability.BrTensModel.CentralSystem.leftExchange_inner`,
  `BraidedDualizability.BrTensModel.CentralSystem.rightExchange_inner`: the crossings.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u w v u'

section Bicategory

open Bicategory

variable {W : Type u'} [Bicategory.{w, v} W] {a b c : W}

/-- An exchange past a unit cell whose crossing object is the unit is a regrouping. -/
theorem leftMiddle_outer {x E F Z : a ⟶ a} {n : a ⟶ c} (e : 𝟙 a ≅ E) (f : 𝟙 a ≅ F)
    (μ : x ≫ E ≅ Z) (l : Z ⟶ x) (δ : E ≫ 𝟙 a ⟶ 𝟙 a ≫ F)
    (hl : x ◁ e.inv ≫ (ρ_ x).hom = μ.hom ≫ l)
    (hδ : e.hom ▷ 𝟙 a ≫ δ = (λ_ (𝟙 a)).hom ≫ (ρ_ (𝟙 a)).inv ≫ 𝟙 a ◁ f.hom) :
    leftMiddle μ δ n ≫ (ρ_ x).hom ▷ (F ≫ n) ≫ x ◁ (f.inv ▷ n ≫ (λ_ n).hom) =
      l ▷ (𝟙 a ≫ n) ≫ x ◁ (λ_ n).hom := by
  have hl' : l = μ.inv ≫ x ◁ e.inv ≫ (ρ_ x).hom := (Iso.eq_inv_comp _).mpr hl.symm
  subst hl'
  have hδ' : δ = e.inv ▷ 𝟙 a ≫ (λ_ (𝟙 a)).hom ≫ (ρ_ (𝟙 a)).inv ≫ 𝟙 a ◁ f.hom := by
    rw [← hδ, inv_hom_whiskerRight_assoc]
  unfold leftMiddle
  rw [hδ']
  calc _ = 𝟙 _ ⊗≫ μ.inv ▷ (𝟙 a ≫ n) ⊗≫ x ◁ e.inv ▷ n ⊗≫
          x ◁ (f.hom ≫ f.inv) ▷ n ⊗≫ 𝟙 _ := by
        unfold middleExchange; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- An exchange of a crossing between two units is that crossing. -/
theorem leftMiddle_inner {E v Z : a ⟶ a} {G : b ⟶ b} {m : a ⟶ b} (e : 𝟙 a ≅ E) (μ : E ≫ v ≅ Z)
    (l : Z ⟶ v) (δ : v ≫ m ⟶ m ≫ G) (hl : e.inv ▷ v ≫ (λ_ v).hom = μ.hom ≫ l) :
    leftMiddle μ δ (𝟙 b) ≫ (e.inv ▷ m ≫ (λ_ m).hom) ▷ (G ≫ 𝟙 b) ≫ m ◁ (ρ_ G).hom =
      l ▷ (m ≫ 𝟙 b) ≫ v ◁ (ρ_ m).hom ≫ δ := by
  have hl' : l = μ.inv ≫ e.inv ▷ v ≫ (λ_ v).hom := (Iso.eq_inv_comp _).mpr hl.symm
  subst hl'
  unfold leftMiddle
  calc _ = 𝟙 _ ⊗≫ μ.inv ▷ (m ≫ 𝟙 b) ⊗≫ (E ◁ δ ≫ e.inv ▷ (m ≫ G)) ⊗≫ 𝟙 _ := by
        unfold middleExchange; bicategory
    _ = 𝟙 _ ⊗≫ μ.inv ▷ (m ≫ 𝟙 b) ⊗≫ (e.inv ▷ (v ≫ m) ≫ 𝟙 a ◁ δ) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by bicategory

/-- An exchange past a unit cell whose crossing object is the unit, on the right. -/
theorem rightMiddle_outer {E F x Z : c ⟶ c} {m : a ⟶ c} (e : 𝟙 c ≅ E) (f : 𝟙 c ≅ F)
    (μ : E ≫ x ≅ Z) (l : Z ⟶ x) (η : 𝟙 c ≫ E ⟶ F ≫ 𝟙 c)
    (hl : e.inv ▷ x ≫ (λ_ x).hom = μ.hom ≫ l)
    (hη : 𝟙 c ◁ e.hom ≫ η = (ρ_ (𝟙 c)).hom ≫ (λ_ (𝟙 c)).inv ≫ f.hom ▷ 𝟙 c) :
    rightMiddle μ m η ≫ (m ◁ f.inv ≫ (ρ_ m).hom) ▷ (𝟙 c ≫ x) ≫ m ◁ (λ_ x).hom =
      (ρ_ m).hom ▷ Z ≫ m ◁ l := by
  have hl' : l = μ.inv ≫ e.inv ▷ x ≫ (λ_ x).hom := (Iso.eq_inv_comp _).mpr hl.symm
  subst hl'
  have hη' : η = 𝟙 c ◁ e.inv ≫ (ρ_ (𝟙 c)).hom ≫ (λ_ (𝟙 c)).inv ≫ f.hom ▷ 𝟙 c := by
    rw [← hη, whiskerLeft_inv_hom_assoc]
  unfold rightMiddle
  rw [hη']
  calc _ = 𝟙 _ ⊗≫ m ◁ μ.inv ⊗≫ m ◁ e.inv ▷ x ⊗≫
          m ◁ (f.hom ≫ f.inv) ▷ x ⊗≫ 𝟙 _ := by
        unfold middleExchange; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- An exchange of a crossing between two units is that crossing, on the right. -/
theorem rightMiddle_inner {v E Z : c ⟶ c} {y : b ⟶ b} {n : b ⟶ c} (e : 𝟙 c ≅ E)
    (μ : v ≫ E ≅ Z) (l : Z ⟶ v) (η : n ≫ v ⟶ y ≫ n)
    (hl : v ◁ e.inv ≫ (ρ_ v).hom = μ.hom ≫ l) :
    rightMiddle μ (𝟙 b) η ≫ (λ_ y).hom ▷ (n ≫ E) ≫ y ◁ (n ◁ e.inv ≫ (ρ_ n).hom) =
      (λ_ n).hom ▷ Z ≫ n ◁ l ≫ η := by
  have hl' : l = μ.inv ≫ v ◁ e.inv ≫ (ρ_ v).hom := (Iso.eq_inv_comp _).mpr hl.symm
  subst hl'
  unfold rightMiddle
  calc _ = 𝟙 _ ⊗≫ n ◁ μ.inv ⊗≫ (η ▷ E ≫ (y ≫ n) ◁ e.inv) ⊗≫ 𝟙 _ := by
        unfold middleExchange; bicategory
    _ = 𝟙 _ ⊗≫ n ◁ μ.inv ⊗≫ ((n ≫ v) ◁ e.inv ≫ η ▷ 𝟙 c) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

end Bicategory

namespace CentralSystem

open MonoidalCategory

variable {k : Type u} [Field k] {Q : Type} [Preorder Q] {A : Type (u + 1)} [Category.{u} A]
  [MonoidalCategory A] [Preadditive A] [Linear k A] {br : ∀ a a' : A, a ⊗ a' ≅ a' ⊗ a}
  {B : Collage k Q} (S : CentralSystem B A br) {p q : Q} (g : p ≤ q)

/-- The right unitor of the acting category through the constraints. -/
theorem mulLeft_ε_inv_ru (q : Q) (a : A) :
    B.mulLeft le_rfl le_rfl ((S.obj q).obj a) (S.ε q).inv ≫ (B.ru le_rfl _).hom =
      (S.μ q a (𝟙_ A)).hom ≫ (S.obj q).map (ρ_ a).hom := by
  rw [← S.μ_ru, ← B.mulLeft_comp_assoc, Iso.inv_hom_id]
  simp [Collage.mulLeft]

/-- The left unitor of the acting category through the constraints. -/
theorem mulRight_ε_inv_lu (q : Q) (a : A) :
    B.mulRight le_rfl le_rfl (S.ε q).inv ((S.obj q).obj a) ≫ (B.lu le_rfl _).hom =
      (S.μ q (𝟙_ A) a).hom ≫ (S.obj q).map (λ_ a).hom := by
  rw [← S.μ_lu, ← B.mulRight_comp_assoc, Iso.inv_hom_id]
  simp [Collage.mulRight]

/-- The exchange past a unit cell, with the crossing object a unit. -/
theorem leftExchange_outer (a : A) (X : B.Cell p q g) :
    (S.leftExchange le_rfl g a (𝟙_ A) (B.unit p) X).hom ≫
        B.mulHom le_rfl g (B.ru le_rfl ((S.obj p).obj a)).hom
          (B.mulRight le_rfl g (S.ε p).inv X ≫ (B.lu g X).hom) =
      B.mulHom le_rfl g ((S.obj p).map (ρ_ a).hom) (B.lu g X).hom := by
  rw [S.leftExchange_hom]
  exact leftMiddle_outer (W := CollagePoints B) (n := cellArrow X) (S.εArrow p) (S.εArrow p)
    (S.μArrow p a (𝟙_ A)) ((S.obj p).map (ρ_ a).hom) (S.cross le_rfl (𝟙_ A) (B.unit p)).hom
    (S.mulLeft_ε_inv_ru p a) (S.cross_tensorUnit le_rfl (B.unit p))

/-- The exchange between units is the crossing. -/
theorem leftExchange_inner (a : A) (X : B.Cell p q g) :
    (S.leftExchange g le_rfl (𝟙_ A) a X (B.unit q)).hom ≫
        B.mulHom g le_rfl (B.mulRight le_rfl g (S.ε p).inv X ≫ (B.lu g X).hom)
          (B.ru le_rfl ((S.obj q).obj a)).hom =
      B.mulHom le_rfl g ((S.obj p).map (λ_ a).hom) (B.ru g X).hom ≫ (S.cross g a X).hom := by
  rw [S.leftExchange_hom]
  exact (leftMiddle_inner (W := CollagePoints B) (m := cellArrow X)
    (G := cellArrow ((S.obj q).obj a)) (S.εArrow p)
    (S.μArrow p (𝟙_ A) a) ((S.obj p).map (λ_ a).hom) (S.cross g a X).hom
    (S.mulRight_ε_inv_lu p a)).trans (Category.assoc _ _ _).symm

/-- The exchange past a unit cell on the right, with the crossing object a unit. -/
theorem rightExchange_outer (X : B.Cell p q g) (a : A) :
    (S.rightExchange g le_rfl X (B.unit q) (𝟙_ A) a).hom ≫
        B.mulHom g le_rfl (B.mulLeft g le_rfl X (S.ε q).inv ≫ (B.ru g X).hom)
          (B.lu le_rfl ((S.obj q).obj a)).hom =
      B.mulHom g le_rfl (B.ru g X).hom ((S.obj q).map (λ_ a).hom) := by
  rw [S.rightExchange_hom]
  exact rightMiddle_outer (W := CollagePoints B) (m := cellArrow X) (S.εArrow q) (S.εArrow q)
    (S.μArrow q (𝟙_ A) a) ((S.obj q).map (λ_ a).hom) (S.cross le_rfl (𝟙_ A) (B.unit q)).inv
    (S.mulRight_ε_inv_lu q a) (S.cross_tensorUnit_inv le_rfl (B.unit q))

/-- The exchange between units on the right is the inverse crossing. -/
theorem rightExchange_inner (X : B.Cell p q g) (a : A) :
    (S.rightExchange le_rfl g (B.unit p) X a (𝟙_ A)).hom ≫
        B.mulHom le_rfl g (B.lu le_rfl ((S.obj p).obj a)).hom
          (B.mulLeft g le_rfl X (S.ε q).inv ≫ (B.ru g X).hom) =
      B.mulHom g le_rfl (B.lu g X).hom ((S.obj q).map (ρ_ a).hom) ≫ (S.cross g a X).inv := by
  rw [S.rightExchange_hom]
  exact (rightMiddle_inner (W := CollagePoints B) (n := cellArrow X)
    (y := cellArrow ((S.obj p).obj a)) (S.εArrow q)
    (S.μArrow q a (𝟙_ A)) ((S.obj q).map (ρ_ a).hom) (S.cross g a X).inv
    (S.mulLeft_ε_inv_ru q a)).trans (Category.assoc _ _ _).symm

end CentralSystem

end BraidedDualizability.BrTensModel

end

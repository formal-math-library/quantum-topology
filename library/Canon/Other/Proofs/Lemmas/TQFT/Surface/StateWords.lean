import Canon.Other.Proofs.Lemmas.Category.Frobenius.NormalForm.Evaluation
import Canon.Other.Proofs.Lemmas.Category.Frobenius.NormalForm.WordValue
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleObject
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleRelabel

/-!
# Bordisms of circles are words of Frobenius operations

Every morphism of oriented bordisms between powers of the circle is the value of a word of units,
counits, products, coproducts and exchanges at the circle.

## Main results

* `TQFT.isValue_of_isDiffeoHom`: diffeomorphisms are values of exchanges.
* `TQFT.isValue_circle`: every morphism between powers of the circle is a value.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

noncomputable section

namespace Canon.TQFT

open FrobeniusWord

attribute [local instance] circleMonObj circleComonObj

/-- A power of the circle has as many components as factors. -/
theorem componentCount_tensorPow : ∀ n : ℕ, componentCount (tensorPow Bord.circle
    n).manifold.carrier = n
  | 0 => componentCount_empty
  | n + 1 => by
    rw [tensorPow_succ, componentCount_tensor, componentCount_tensorPow n,
      show componentCount Bord.circle.manifold.carrier = 1 from componentCount_circle, add_comm]

/-- Every object is a power of the circle up to diffeomorphism. -/
theorem exists_isDiffeoHom_tensorPow (X : Bord 1) :
    ∃ d : tensorPow Bord.circle (componentCount X.manifold.carrier) ⟶ X, IsDiffeoHom d := by
  obtain ⟨φ, hφ⟩ := exists_diffeomorph_of_componentCount_eq
    (X := (tensorPow Bord.circle (componentCount X.manifold.carrier)).manifold) (X' := X.manifold)
    (componentCount_tensorPow _)
  exact ⟨_, φ, hφ, rfl⟩

/-- Powers of the circle joined by a diffeomorphism have equal exponents. -/
theorem eq_of_isDiffeoHom_tensorPow {a b : ℕ}
    {f : tensorPow Bord.circle a ⟶ tensorPow Bord.circle b} (hf : IsDiffeoHom f) : a = b := by
  simpa [componentCount_tensorPow] using componentCount_eq_of_isDiffeoHom hf

/-- The concatenation of powers and its inverse are cylinders of diffeomorphisms. -/
theorem isDiffeoHom_concat : ∀ a b : ℕ, IsDiffeoHom (tensorPowConcatIso Bord.circle a b).hom ∧
    IsDiffeoHom (tensorPowConcatIso Bord.circle a b).inv
  | 0, _ => ⟨IsDiffeoHom.leftUnitor_hom _, IsDiffeoHom.leftUnitor_inv _⟩
  | a + 1, b => ⟨(IsDiffeoHom.associator_hom _ _ _).comp
      ((isDiffeoHom_concat a b).1.whiskerLeft _),
    ((isDiffeoHom_concat a b).2.whiskerLeft _).comp (IsDiffeoHom.associator_inv _ _ _)⟩

/-- An exchange of the front circle with a circle behind it. -/
theorem front_exchange {A B R Z : Bord 1} (g : B ⟶ A ⊗ R) (z : R ⊗ A ⟶ Z) :
    (β_ A B).hom ≫ g ▷ A ≫ (α_ A R A).hom ≫ A ◁ z =
      A ◁ g ≫ tensorCrossing A A R ≫ A ◁ ((β_ A R).hom ≫ z) := by
  rw [← BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_tensor_right_hom]
  simp [tensorCrossing]

/-- An isomorphism behind the front circle cancels with its inverse. -/
theorem front_cancel {W A B R Z : Bord 1} (u : W ⟶ A ⊗ B) (k : R ⟶ B) [IsIso k]
    (z : B ⊗ A ⟶ Z) :
    (u ≫ A ◁ inv k) ▷ A ≫ (α_ A R A).hom ≫ A ◁ (k ▷ A ≫ z) =
      u ▷ A ≫ (α_ A B A).hom ≫ A ◁ z := by
  rw [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight_assoc]
  simp

/-- A diffeomorphism between powers of the circle is the value of exchanges. -/
theorem isValue_of_isDiffeoHom :
    ∀ {a b : ℕ} {f : tensorPow Bord.circle a ⟶ tensorPow Bord.circle b}, IsDiffeoHom f → IsValue f
  | 0, _, f, hf => by
    obtain rfl := eq_of_isDiffeoHom_tensorPow hf
    exact ⟨.id 0, (hf.eq_of_componentCount_le_one (IsDiffeoHom.id _)
      ((componentCount_tensorPow 0).le.trans zero_le_one)).symm⟩
  | a + 1, b, f, hf => by
    obtain rfl := eq_of_isDiffeoHom_tensorPow hf
    rcases IsDiffeoHom.exists_front (A := Bord.circle) (B := tensorPow Bord.circle a)
        (Z := tensorPow Bord.circle a) hf with
      ⟨A, u, z, hu, hz, rfl⟩ | ⟨B, u, z, hu, hz, rfl⟩
    · have hc := componentCount_eq_of_isDiffeoHom hu
      rw [componentCount_tensor,
        show componentCount Bord.circle.manifold.carrier = 1 from componentCount_circle] at hc
      obtain ⟨v, hv⟩ := exists_isDiffeoHom_of_empty (X := A) (by omega)
      obtain rfl : u = (ρ_ Bord.circle).inv ≫ Bord.circle ◁ v :=
        hu.eq_of_componentCount_le_one ((IsDiffeoHom.rightUnitor_inv _).comp (hv.whiskerLeft _))
          (by rw [componentCount_tensor,
            show componentCount Bord.circle.manifold.carrier = 1 from componentCount_circle]; omega)
      have := (isValue_of_isDiffeoHom
        (f := (λ_ (tensorPow Bord.circle a)).inv ≫ v ▷ tensorPow Bord.circle a ≫ z)
        ((IsDiffeoHom.leftUnitor_inv _).comp ((hv.whiskerRight _).comp hz))).lift
      convert this using 1
      simp [FrobeniusWord.lift]
    · have hc := componentCount_eq_of_isDiffeoHom hu
      rw [componentCount_tensor, componentCount_tensorPow,
        show componentCount Bord.circle.manifold.carrier = 1 from componentCount_circle] at hc
      obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨componentCount B.manifold.carrier, by omega⟩
      obtain ⟨k, hk⟩ : ∃ k : tensorPow Bord.circle c ⟶ B, IsDiffeoHom k := by
        have := exists_isDiffeoHom_tensorPow B
        rwa [show componentCount B.manifold.carrier = c by omega] at this
      have := hk.isIso
      have h₁ := isValue_of_isDiffeoHom (a := c + 1) (b := c + 1)
        (f := u ≫ Bord.circle ◁ inv k) (hu.comp (hk.inv.whiskerLeft _))
      have h₂ := isValue_of_isDiffeoHom (a := c + 1) (b := c + 1)
        (f := (β_ Bord.circle (tensorPow Bord.circle c)).hom ≫ k ▷ Bord.circle ≫ z)
        ((IsDiffeoHom.braiding_hom _ _).comp ((hk.whiskerRight _).comp hz))
      have key := (h₁.lift.comp (IsValue.swapAt (A := Bord.circle) (0 : Fin (c + 1)))).comp h₂.lift
      refine (congrArg IsValue ?_).mpr key
      rw [swapAt_zero, Category.assoc]
      refine Eq.trans ?_ (front_exchange (u ≫ Bord.circle ◁ inv k) (k ▷ Bord.circle ≫ z))
      rw [front_cancel]

/-- A morphism all of whose readings on powers of the circle are values. -/
def IsWordHom {X Y : Bord 1} (φ : X ⟶ Y) : Prop :=
  ∀ ⦃a b : ℕ⦄ (d : tensorPow Bord.circle a ⟶ X) (e : Y ⟶ tensorPow Bord.circle b),
    IsDiffeoHom d → IsDiffeoHom e → IsValue (d ≫ φ ≫ e)

/-- One reading that is a value gives all. -/
theorem isWordHom_of_isValue {X Y : Bord 1} {φ : X ⟶ Y} {a b : ℕ} {d : tensorPow Bord.circle a ⟶ X}
    {e : Y ⟶ tensorPow Bord.circle b} (hd : IsDiffeoHom d) (he : IsDiffeoHom e)
    (h : IsValue (d ≫ φ ≫ e)) : IsWordHom φ := fun a' b' d' e' hd' he' ↦ by
  have := hd.isIso
  have := he.isIso
  convert ((isValue_of_isDiffeoHom (hd'.comp hd.inv)).comp h).comp
    (isValue_of_isDiffeoHom (he.inv.comp he')) using 1
  simp

/-- Word morphisms compose. -/
theorem IsWordHom.comp {X Y Z : Bord 1} {φ : X ⟶ Y} {ψ : Y ⟶ Z} (hφ : IsWordHom φ)
    (hψ : IsWordHom ψ) : IsWordHom (φ ≫ ψ) := fun a b d e hd he ↦ by
  obtain ⟨k, hk⟩ := exists_isDiffeoHom_tensorPow Y
  have := hk.isIso
  convert (hφ d (inv k) hd hk.inv).comp (hψ k e hk he) using 1
  simp

/-- Word morphisms beside one another. -/
theorem IsWordHom.tensor {X Y X' Y' : Bord 1} {φ : X ⟶ Y} {ψ : X' ⟶ Y'} (hφ : IsWordHom φ)
    (hψ : IsWordHom ψ) : IsWordHom (φ ⊗ₘ ψ) := by
  obtain ⟨d₁, hd₁⟩ := exists_isDiffeoHom_tensorPow X
  obtain ⟨d₂, hd₂⟩ := exists_isDiffeoHom_tensorPow X'
  obtain ⟨e₁, he₁⟩ := exists_isDiffeoHom_tensorPow Y
  obtain ⟨e₂, he₂⟩ := exists_isDiffeoHom_tensorPow Y'
  have := he₁.isIso
  have := he₂.isIso
  refine isWordHom_of_isValue ((isDiffeoHom_concat _ _).2.comp (hd₁.tensorHom hd₂))
    ((he₁.inv.tensorHom he₂.inv).comp (isDiffeoHom_concat _ _).1) ?_
  have h₁ := hφ d₁ (inv e₁) hd₁ he₁.inv
  have h₂ := hψ d₂ (inv e₂) hd₂ he₂.inv
  convert (h₁.whiskerRight (componentCount X'.manifold.carrier)).comp
    (h₂.whiskerLeft (componentCount Y.manifold.carrier)) using 1
  simp [tensorHom_def, whisker_exchange_assoc]

/-- Every morphism between powers of the circle is the value of a word. -/
theorem isValue_circle {a b : ℕ} (φ : tensorPow Bord.circle a ⟶ tensorPow Bord.circle b) :
    IsValue φ := by
  suffices h : ∀ {X Y : Bord 1} (φ : X ⟶ Y), IsWordHom φ by
    simpa using h φ (𝟙 _) (𝟙 _) (IsDiffeoHom.id _) (IsDiffeoHom.id _)
  intro X Y φ
  have hone : IsDiffeoHom (ρ_ Bord.circle).hom := IsDiffeoHom.rightUnitor_hom _
  have htwo : IsDiffeoHom (Bord.circle ◁ (ρ_ Bord.circle).hom) := hone.whiskerLeft _
  have hone' : IsDiffeoHom (ρ_ Bord.circle).inv := IsDiffeoHom.rightUnitor_inv _
  have htwo' : IsDiffeoHom (Bord.circle ◁ (ρ_ Bord.circle).inv) := hone'.whiskerLeft _
  refine hom_induction_models isModelHom_of_oneCriticalPoint
    (motive := fun {X Y} φ ↦ IsWordHom φ) (fun _ _ h h' ↦ h.comp h')
    (fun _ _ h h' ↦ h.tensor h')
    (fun σ hσ a b d e hd he ↦ isValue_of_isDiffeoHom
      (hd.comp (IsDiffeoHom.comp ⟨σ, hσ, rfl⟩ he))) ?_ ?_ ?_ ?_ φ
  · refine isWordHom_of_isValue (a := 2) (b := 1) htwo hone' ⟨.mul 0, ?_⟩
    show mulHead Bord.circle 0 =
      (Bord.circle ◁ (ρ_ Bord.circle).hom) ≫ pantsMulHom ≫ (ρ_ Bord.circle).inv
    simp only [mulHead, tensorPow_zero, whiskerRight_id, rightUnitor_tensor_hom, Category.assoc]
    erw [Iso.inv_hom_id_assoc]
    rfl
  · refine isWordHom_of_isValue (a := 1) (b := 2) hone htwo' ⟨.comul 0, ?_⟩
    show comulHead Bord.circle 0 =
      (ρ_ Bord.circle).hom ≫ pantsComulHom ≫ (Bord.circle ◁ (ρ_ Bord.circle).inv)
    simp [comulHead]
    rfl
  · refine isWordHom_of_isValue (a := 1) (b := 0) hone (IsDiffeoHom.id _) ⟨.counit 0, ?_⟩
    show counitHead Bord.circle 0 = (ρ_ Bord.circle).hom ≫ discToHom ≫ 𝟙 _
    simp [counitHead, unitors_equal]
    rfl
  · refine isWordHom_of_isValue (a := 0) (b := 1) (IsDiffeoHom.id _) hone' ⟨.unit 0, ?_⟩
    show FrobeniusWord.cons Bord.circle 0 0 = 𝟙 _ ≫ discFromHom ≫ (ρ_ Bord.circle).inv
    simp only [FrobeniusWord.cons, genusState, tensorPow_zero, whiskerRight_id, unitors_inv_equal,
      Category.id_comp]
    erw [Iso.inv_hom_id_assoc]
    rfl

end Canon.TQFT

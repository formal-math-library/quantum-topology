import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.ClosedPastingCrosscaps
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Unoriented.Generated
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Unoriented.Orientation.SignedShuffles

/-!
# The unoriented circle cells are crosscap cells

In the presented unoriented bicategory the births, deaths and saddles of circles are the operations
of the circle as a commutative Frobenius object, the symmetry cells give its involution and the
crosscap is a state of the circle. So, read on powers of the circle, the circle cells, shuffles and
involutions of factors are composites of Frobenius words, the involution and the crosscap.

## Main results

* `Bord2.Unoriented.exists_chart_of_isCircleCell`: the circle cells are crosscap cells in charts.
* `Bord2.Unoriented.isCrosscapCell_of_isShuffle`, `Bord2.Unoriented.isCrosscapCell_twistProduct`.
-/

namespace Canon.Bord2.Unoriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free SymmetricMonoidalBicategory

attribute [local instance] circleMonObj circleComonObj

/-- The circle cells are crosscap cells in pasted charts. -/
theorem exists_chart_of_isCircleCell {f g : (unit : presentation.Free) ⟶ unit} {η : f ⟶ g}
    (h : IsCircleCell η) :
    ∃ (a b : ℕ) (φ : f ≅ endoPow circle a) (ψ : g ≅ endoPow circle b),
      IsPastingIso twists φ ∧ IsPastingIso twists ψ ∧
        IsCrosscapCell circleTwist crosscap (φ.inv ≫ η ≫ ψ.hom) := by
  have : IsCommMonObj circle := isCommMonObj_circle
  have : IsCommComonObj circle := isCommComonObj_circle
  cases h with
  | cup =>
    refine ⟨0, 1, Iso.refl _, (λ_ circle).symm, .refl _,
      (isPastingIso_cohIso (.idComp circle)).symm, IsWordCell.isCrosscapCell ?_⟩
    convert isWordCell_one (C := circle) using 1
    exact Category.id_comp _
  | cap =>
    refine ⟨1, 0, (λ_ circle).symm, Iso.refl _,
      (isPastingIso_cohIso (.idComp circle)).symm, .refl _, IsWordCell.isCrosscapCell ?_⟩
    convert isWordCell_counit (C := circle) using 1
    exact congrArg _ (Category.comp_id _)
  | merge =>
    refine ⟨2, 1, whiskerLeftIso coevHom (α_ evHom coevHom evHom) ≪≫
        (α_ coevHom evHom circle).symm ≪≫ whiskerRightIso (λ_ circle).symm circle,
      whiskerLeftIso coevHom (λ_ evHom) ≪≫ (λ_ circle).symm,
      isPastingIso_doubleChart, isPastingIso_singleChart, IsWordCell.isCrosscapCell ?_⟩
    convert isWordCell_mul (C := circle) using 1
    exact chart_mul coevHom evHom _
  | split =>
    refine ⟨1, 2, whiskerLeftIso coevHom (λ_ evHom) ≪≫ (λ_ circle).symm,
      whiskerLeftIso coevHom (α_ evHom coevHom evHom) ≪≫
        (α_ coevHom evHom circle).symm ≪≫ whiskerRightIso (λ_ circle).symm circle,
      isPastingIso_singleChart, isPastingIso_doubleChart, IsWordCell.isCrosscapCell ?_⟩
    convert isWordCell_comul (C := circle) using 1
    exact chart_comul coevHom evHom _
  | crosscap =>
    exact ⟨0, 1, Iso.refl _, (λ_ circle).symm, .refl _,
      (isPastingIso_cohIso (.idComp circle)).symm,
      Eq.subst (motive := fun x => IsCrosscapCell circleTwist crosscap x)
        (Category.id_comp _).symm isCrosscapCell_state⟩

/-- A shuffle of circles is a crosscap cell. -/
theorem isCrosscapCell_of_isShuffle {n : ℕ} {σ : endoPow circle n ≅ endoPow circle n}
    (h : IsShuffle circle σ) : IsCrosscapCell circleTwist crosscap σ.hom :=
  IsWordCell.isCrosscapCell h.isValue.1

/-- Involutions of factors are crosscap cells. -/
theorem isCrosscapCell_twistProduct {n : ℕ} {τ : endoPow circle n ⟶ endoPow circle n}
    (h : IsTwistProduct τ) : IsCrosscapCell circleTwist crosscap τ := by
  have behind : ∀ {n : ℕ} {τ : endoPow circle n ⟶ endoPow circle n},
      (endoPowAdd circle n 1).inv ≫ τ ▷ endoPow circle 1 ≫ (endoPowAdd circle n 1).hom =
        τ ▷ circle := fun {n τ} => by
    change ((α_ (endoPow circle n) (𝟙 unit) circle).symm ≪≫
      whiskerRightIso (ρ_ (endoPow circle n)) circle).inv ≫ τ ▷ (𝟙 unit ≫ circle) ≫
        ((α_ (endoPow circle n) (𝟙 unit) circle).symm ≪≫
          whiskerRightIso (ρ_ (endoPow circle n)) circle).hom = τ ▷ circle
    simp
  have front : ∀ {n : ℕ}, (endoPowAdd circle n 1).inv ≫
      endoPow circle n ◁ ((λ_ circle).hom ≫ circleTwist ≫ (λ_ circle).inv) ≫
        (endoPowAdd circle n 1).hom = endoPow circle n ◁ circleTwist := fun {n} => by
    change ((α_ (endoPow circle n) (𝟙 unit) circle).symm ≪≫
      whiskerRightIso (ρ_ (endoPow circle n)) circle).inv ≫
        endoPow circle n ◁ ((λ_ circle).hom ≫ circleTwist ≫ (λ_ circle).inv) ≫
          ((α_ (endoPow circle n) (𝟙 unit) circle).symm ≪≫
            whiskerRightIso (ρ_ (endoPow circle n)) circle).hom = endoPow circle n ◁ circleTwist
    simp
  induction h with
  | zero =>
    exact isCrosscapCell_of_isShuffle (.refl 0)
  | keep _ ih => exact behind ▸ ih.whiskerRight 1
  | @twist n τ _ ih =>
    exact (behind ▸ ih.whiskerRight 1).comp (front ▸ isCrosscapCell_map.whiskerLeft n)

end Canon.Bord2.Unoriented

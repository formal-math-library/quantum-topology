import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.ClosedPastingWords
import Canon.Other.Proofs.Lemmas.TQFT.Extended.CircleAlgebra
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.FlipCells

/-!
# The circle cells are values of words

In the presented oriented bicategory the births, deaths and saddles of circles are the operations
of the circle as a commutative Frobenius object, so, read on powers of the circle, they are values
of words of Frobenius operations. Shuffles of circles are words of exchanges.

## Main definitions

* `Bord2.Oriented.presentedData`: the generators as cell data of the presented bicategory.

## Main results

* `Bord2.Oriented.isCoherent_presentedData`.
* `Bord2.Oriented.exists_chart_cup`, `exists_chart_cap`, `exists_chart_saddle`,
  `exists_chart_saddle'`.
* `Bord2.Oriented.isWordCell_of_isShuffle`.
-/

namespace Canon.Bord2.Oriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free SymmetricMonoidalBicategory

/-- The generators as cell data in the presented bicategory. -/
abbrev presentedData : CellData presentation.Free where
  plus := posPt
  minus := negPt
  ev := evHom
  coev := coevHom
  saddle := ⟨genCell .saddle, genCell .saddle'⟩
  cup := genCell .circleBirth
  cap := genCell .circleDeath
  cuspPlus := ⟨genCell .cuspPlusDeath, genCell .cuspPlusBirth⟩
  cuspMinus := ⟨genCell .cuspMinusDeath, genCell .cuspMinusBirth⟩

/-- The generators satisfy the relations. -/
theorem isCoherent_presentedData : presentedData.IsCoherent where
  cupSaddle := presented_eq (.morse .cupSaddle)
  cupSaddleEv := presented_eq (.morse .cupSaddleEv)
  saddleCap := presented_eq (.morse .saddleCap)
  saddleCapEv := presented_eq (.morse .saddleCapEv)
  swallowtail := presented_eq .swallowtail
  swallowtailRev := presented_eq .swallowtailRev
  swallowtailEv := presented_eq .swallowtailEv
  swallowtailEvRev := presented_eq .swallowtailEvRev
  cuspFlipPlus := presented_eq (.cuspFlip .flip)
  cuspFlipPlusRev := presented_eq (.cuspFlip .flipRev)
  cuspFlipMinus := presented_eq (.cuspFlip .flipTurned)
  cuspFlipMinusRev := presented_eq (.cuspFlip .flipTurnedRev)
  cuspPlus_hom_inv := presented_eq .cuspInversionPlus
  cuspPlus_inv_hom := presented_eq .cuspInversionPlus'
  cuspMinus_hom_inv := presented_eq .cuspInversionMinus
  cuspMinus_inv_hom := presented_eq .cuspInversionMinus'

/-- The circle of the presented bicategory. -/
abbrev presentedCircle : (unit : presentation.Free) ⟶ unit :=
  coevHom ≫ evHom

/-- The product of the presented circle. -/
noncomputable abbrev presentedMonObj : MonObj presentedCircle :=
  presentedData.circleMonObj isCoherent_presentedData

/-- The coproduct of the presented circle. -/
noncomputable abbrev presentedComonObj : ComonObj presentedCircle :=
  presentedData.circleComonObj isCoherent_presentedData

attribute [local instance] presentedMonObj presentedComonObj

/-- The birth of a circle is a word cell. -/
theorem exists_chart_cup :
    ∃ (a b : ℕ) (φ : 𝟙 (unit : presentation.Free) ≅ endoPow presentedCircle a)
      (ψ : presentedCircle ≅ endoPow presentedCircle b),
      IsPastingIso cusps φ ∧ IsPastingIso cusps ψ ∧
        IsWordCell (φ.inv ≫ genCell Cell.circleBirth ≫ ψ.hom) :=
  ⟨0, 1, Iso.refl _, (λ_ presentedCircle).symm, .refl _,
    (isPastingIso_cohIso (.idComp presentedCircle)).symm, by
    convert isWordCell_one (C := presentedCircle) using 1
    exact Category.id_comp _⟩

/-- The death of a circle is a word cell. -/
theorem exists_chart_cap :
    ∃ (a b : ℕ) (φ : presentedCircle ≅ endoPow presentedCircle a)
      (ψ : 𝟙 (unit : presentation.Free) ≅ endoPow presentedCircle b),
      IsPastingIso cusps φ ∧ IsPastingIso cusps ψ ∧
        IsWordCell (φ.inv ≫ genCell Cell.circleDeath ≫ ψ.hom) :=
  ⟨1, 0, (λ_ presentedCircle).symm, Iso.refl _,
    (isPastingIso_cohIso (.idComp presentedCircle)).symm, .refl _, by
    convert isWordCell_counit (C := presentedCircle) using 1
    exact congrArg _ (Category.comp_id _)⟩

/-- A saddle between two circles is a word cell. -/
theorem exists_chart_saddle :
    ∃ (a b : ℕ) (φ : coevHom ≫ (evHom ≫ coevHom) ≫ evHom ≅ endoPow presentedCircle a)
      (ψ : coevHom ≫ 𝟙 pair ≫ evHom ≅ endoPow presentedCircle b),
      IsPastingIso cusps φ ∧ IsPastingIso cusps ψ ∧
        IsWordCell (φ.inv ≫ coevHom ◁ (presentedData.saddle.hom ▷ evHom) ≫ ψ.hom) := by
  have : IsCommMonObj presentedCircle :=
    presentedData.isCommMonObj_circle isCoherent_presentedData
  refine ⟨2, 1, whiskerLeftIso coevHom (α_ evHom coevHom evHom) ≪≫
      (α_ coevHom evHom presentedCircle).symm ≪≫
        whiskerRightIso (λ_ presentedCircle).symm presentedCircle,
    whiskerLeftIso coevHom (λ_ evHom) ≪≫ (λ_ presentedCircle).symm,
    isPastingIso_doubleChart, isPastingIso_singleChart, ?_⟩
  convert isWordCell_mul (C := presentedCircle) using 1
  exact chart_mul coevHom evHom presentedData.saddle.hom

/-- A saddle from one circle to two is a word cell. -/
theorem exists_chart_saddle' :
    ∃ (a b : ℕ) (φ : coevHom ≫ 𝟙 pair ≫ evHom ≅ endoPow presentedCircle a)
      (ψ : coevHom ≫ (evHom ≫ coevHom) ≫ evHom ≅ endoPow presentedCircle b),
      IsPastingIso cusps φ ∧ IsPastingIso cusps ψ ∧
        IsWordCell (φ.inv ≫ coevHom ◁ (presentedData.saddle.inv ▷ evHom) ≫ ψ.hom) := by
  have : IsCommComonObj presentedCircle :=
    presentedData.isCommComonObj_circle isCoherent_presentedData
  refine ⟨1, 2, whiskerLeftIso coevHom (λ_ evHom) ≪≫ (λ_ presentedCircle).symm,
    whiskerLeftIso coevHom (α_ evHom coevHom evHom) ≪≫
      (α_ coevHom evHom presentedCircle).symm ≪≫
        whiskerRightIso (λ_ presentedCircle).symm presentedCircle,
    isPastingIso_singleChart, isPastingIso_doubleChart, ?_⟩
  convert isWordCell_comul (C := presentedCircle) using 1
  exact chart_comul coevHom evHom presentedData.saddle.inv

/-- A shuffle of circles is a word cell. -/
theorem isWordCell_of_isShuffle {a b : ℕ}
    {θ : endoPow presentedCircle a ⟶ endoPow presentedCircle b}
    (h : ∃ (e : a = b) (σ : endoPow presentedCircle a ≅ endoPow presentedCircle a),
      IsShuffle presentedCircle σ ∧ θ = σ.hom ≫ eqToHom (congrArg (endoPow presentedCircle) e)) :
    IsWordCell θ := by
  obtain ⟨rfl, σ, hσ, rfl⟩ := h
  simpa [IsWordCell] using hσ.isValue.1

end Canon.Bord2.Oriented

import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.CircleWords
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Generated

/-!
# 2-morphisms between powers of the circle are values of words

Given coherence, that the pastings of coherence cells and cusps between powers of the circle are
shuffles, every 2-morphism between powers of the presented circle is, read backwards, the value of
a word of Frobenius operations at the circle.

## Main results

* `Bord2.Oriented.isWordCell_of_coherence`.
* `Bord2.Oriented.exists_word_eval`: a 2-morphism out of the identity as the value of a word.
-/

namespace Canon.Bord2.Oriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free SymmetricMonoidalBicategory

attribute [local instance] presentedMonObj presentedComonObj

/-- If the pastings between powers of the circle are shuffles, all 2-morphisms between them are
word cells. -/
theorem isWordCell_of_coherence
    (hcoh : ∀ {a b : ℕ} (θ : endoPow presentedCircle a ⟶ endoPow presentedCircle b),
      IsPastingOf cusps θ →
        ∃ (e : a = b) (σ : endoPow presentedCircle a ≅ endoPow presentedCircle a),
        IsShuffle presentedCircle σ ∧
          θ = σ.hom ≫ eqToHom (congrArg (endoPow presentedCircle) e))
    {a b : ℕ} (η : endoPow presentedCircle a ⟶ endoPow presentedCircle b) : IsWordCell η := by
  have h := (isClosedPasting_circleCells η).isWordCell
    (C := presentedCircle) exists_isPastingIso_endoPow
    (fun θ hθ => isWordCell_of_isShuffle (hcoh θ hθ))
    (fun η hη => by
      cases hη with
      | cup => exact exists_chart_cup
      | cap => exact exists_chart_cap
      | merge => exact exists_chart_saddle
      | split => exact exists_chart_saddle')
    (IsPastingIso.refl (endoPow presentedCircle a))
    (IsPastingIso.refl (endoPow presentedCircle b))
  simpa using h

/-- If the pastings between powers of the circle are shuffles, every 2-morphism from the identity
to a power of the circle is the value of a word. -/
theorem exists_word_eval
    (hcoh : ∀ {a b : ℕ} (θ : endoPow presentedCircle a ⟶ endoPow presentedCircle b),
      IsPastingOf cusps θ →
        ∃ (e : a = b) (σ : endoPow presentedCircle a ≅ endoPow presentedCircle a),
        IsShuffle presentedCircle σ ∧
          θ = σ.hom ≫ eqToHom (congrArg (endoPow presentedCircle) e))
    {n : ℕ} (η : endoPow presentedCircle 0 ⟶ endoPow presentedCircle n) :
    ∃ w : FrobeniusWord 0 n,
      w.eval presentedCircle = η ≫ (powReverse presentedCircle n).hom := by
  obtain ⟨w, hw⟩ := isWordCell_of_coherence hcoh η
  exact ⟨w, hw.trans (Category.id_comp _)⟩

end Canon.Bord2.Oriented

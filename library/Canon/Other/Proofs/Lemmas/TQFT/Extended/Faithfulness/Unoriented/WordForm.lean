import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Unoriented.CircleWords
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Unoriented.Orientation.CuspCoherence

/-!
# 2-morphisms between powers of the unoriented circle as crosscap words

As the pastings of oriented cusps between powers of the circle are shuffles, every 2-morphism
between powers of the circle of the unoriented presentation is, read backwards, a
composite of Frobenius words, the involution and the crosscap.

## Main results

* `Bord2.Unoriented.isCrosscapCell_endoPow`.
* `Bord2.Unoriented.exists_crosscap_eval`: the same for a 2-morphism out of the identity.
-/

namespace Canon.Bord2.Unoriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free SymmetricMonoidalBicategory
open FrobeniusWord (IsCrosscapHom)

attribute [local instance] circleMonObj circleComonObj

/-- All 2-morphisms between powers of the circle are crosscap cells. -/
theorem isCrosscapCell_endoPow
    {a b : ℕ} (η : endoPow circle a ⟶ endoPow circle b) :
    IsCrosscapCell circleTwist crosscap η := by
  have h := (isClosedPasting_circleCells η).induction_powers
    (W := fun x => IsCrosscapCell circleTwist crosscap x) IsCrosscapCell.comp
    IsCrosscapCell.whiskerLeft IsCrosscapCell.whiskerRight exists_isPastingIso_endoPow
    (fun θ hθ => by
      obtain ⟨rfl, σ, τ, hσ, hτ, rfl⟩ := exists_isShuffle_twists hθ
      simpa using (isCrosscapCell_of_isShuffle hσ).comp (isCrosscapCell_twistProduct hτ))
    (fun η hη => exists_chart_of_isCircleCell hη)
    (IsPastingIso.refl (endoPow circle a)) (IsPastingIso.refl (endoPow circle b))
  simpa using h

/-- Every 2-morphism from the identity to a power of the circle is, read backwards, a composite of
words, the involution and the crosscap. -/
theorem exists_crosscap_eval
    {n : ℕ} (η : endoPow circle 0 ⟶ endoPow circle n) :
    IsCrosscapHom circleTwist crosscap (a := 0) (b := n) (η ≫ (powReverse circle n).hom) :=
  Eq.subst (motive := fun x => IsCrosscapHom circleTwist crosscap x) (Category.id_comp _)
    (isCrosscapCell_endoPow η)

end Canon.Bord2.Unoriented

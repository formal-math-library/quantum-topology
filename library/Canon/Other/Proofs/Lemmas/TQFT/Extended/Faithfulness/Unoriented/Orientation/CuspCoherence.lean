import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Coherence
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Unoriented.Orientation.SignedShuffles
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Unoriented.Orientation.Swallowtail

/-!
# The oriented cusps read in the unoriented bicategory are coherent

## Main results

* `Bord2.Unoriented.exists_isShuffle_orientedReading`: their paragraphs between powers of the
  circle are shuffles.
* `Bord2.Unoriented.exists_isShuffle_twists`: pastings of cusps and symmetry cells between powers
  of the circle are signed shuffles.
-/

namespace Canon.Bord2.Unoriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalBicategory
  SymmetricMonoidalComputad SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free

/-- A paragraph of oriented cusps between powers of the circle has a shuffle as its value in the
unoriented bicategory. -/
theorem exists_isShuffle_orientedReading {n k : ℕ}
    (π : orientedCusps.Paragraph (powSentence straightCircle n) (powSentence straightCircle k)) :
    ∃ (_ : n = k) (σ : endoPow circle n ≅ endoPow circle n),
      IsShuffle circle σ ∧ HEq (orientedReading.eval₂ π) σ.hom :=
  Oriented.exists_isShuffle_eval₂ (J := orientedReading) (φ' := plusCuspIso) (φ := minusCuspIso)
    (Oriented.zigzagCoevIso_hom_of_swallowtail _ _ orientedReading_swallowtail)
    rfl rfl rfl rfl π

/-- Pastings of cusps and symmetry cells between powers of the circle are shuffles followed by
involutions of some factors. -/
theorem exists_isShuffle_twists {n k : ℕ} {η : endoPow circle n ⟶ endoPow circle k}
    (h : IsPastingOf twists η) :
    ∃ (e : n = k) (σ : endoPow circle n ≅ endoPow circle n)
      (τ : endoPow circle n ⟶ endoPow circle n), IsShuffle circle σ ∧ IsTwistProduct τ ∧
        η = (σ.hom ≫ τ) ≫ eqToHom (congrArg (endoPow circle) e) :=
  exists_isShuffle_twistProduct exists_isShuffle_orientedReading h

end Canon.Bord2.Unoriented

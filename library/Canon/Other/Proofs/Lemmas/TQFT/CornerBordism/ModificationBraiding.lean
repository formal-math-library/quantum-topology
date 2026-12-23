import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Coherence
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SquareMate
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SquareRepresented

/-!
# The hexagonators and the syllepsis of disjoint union are modifications

Both sides of each equation are represented by the same map of disjoint unions of bordisms, and
the 2-morphisms between their vertical sides lie over the projections.

## Main statements

* `Canon.BordismBicategory.hexagonatorForward_natural`,
  `Canon.BordismBicategory.hexagonatorReverse_natural`,
  `Canon.BordismBicategory.syllepsis_natural`.
-/

open CategoryTheory Bicategory
open scoped Manifold ContDiff

noncomputable section

namespace Canon.BordismBicategory

open SymmetricMonoidalBicategoryData

variable {d : ℕ} {a a' b b' c c' : BordismBicategory d}

/-- The syllepsis of disjoint union is natural in bordisms. -/
theorem syllepsis_natural (f : a ⟶ a') (g : b ⟶ b') :
    BicatSquare.IsCompatible (BicatSquare.id (tensorHom f g))
      (BicatSquare.paste (braidingNat f g) (braidingNat g f))
      (syllepsis a b) (syllepsis a' b') := by
  refine IsSquareOf.isCompatible (isSquareOf_id _)
    ((isSquareOf_braidingNat f g).paste (isSquareOf_braidingNat g f)) ?_
    (isCanonical_syllepsis a b).isOver (isCanonical_syllepsis a' b').isOver
  rintro (w | w) <;> rfl

/-- The first hexagonator of disjoint union is natural in bordisms. -/
theorem hexagonatorForward_natural (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (associatorNat f g h)
        (BicatSquare.paste (braidingNat f (tensorHom g h)) (associatorNat g h f)))
      (BicatSquare.paste (BicatSquare.tensor (braidingNat f g) (BicatSquare.id h))
        (BicatSquare.paste (associatorNat g f h)
          (BicatSquare.tensor (BicatSquare.id g) (braidingNat f h))))
      (hexagonatorForward a b c) (hexagonatorForward a' b' c') := by
  refine IsSquareOf.isCompatible
    ((isSquareOf_associatorNat f g h).paste
      ((isSquareOf_braidingNat f (tensorHom g h)).paste (isSquareOf_associatorNat g h f)))
    (((isSquareOf_braidingNat f g).tensor (isSquareOf_id h)).paste
      ((isSquareOf_associatorNat g f h).paste
        ((isSquareOf_id g).tensor (isSquareOf_braidingNat f h)))) ?_
    (isCanonical_hexagonatorForward a b c).isOver (isCanonical_hexagonatorForward a' b' c').isOver
  rintro ((w | w) | w) <;> rfl

/-- The second hexagonator of disjoint union is natural in bordisms. -/
theorem hexagonatorReverse_natural (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (associatorInvNat f g h)
        (BicatSquare.paste (braidingNat (tensorHom f g) h) (associatorInvNat h f g)))
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id f) (braidingNat g h))
        (BicatSquare.paste (associatorInvNat f h g)
          (BicatSquare.tensor (braidingNat f h) (BicatSquare.id g))))
      (hexagonatorReverse a b c) (hexagonatorReverse a' b' c') := by
  have hm : ∀ {p p' q q' r r' : BordismBicategory d} (u : p ⟶ p') (v : q ⟶ q') (w : r ⟶ r'),
      associatorInvNat u v w = Bordism.Iso.squareIso (Bordism.Iso.invertSquare
        (Bordism.Iso.sumAssoc u v w (isOrientationPreserving_associatorDiffeomorph p q r)
          (isOrientationPreserving_associatorDiffeomorph p' q' r'))) :=
    fun u v w ↦ mate_squareIso _
  rw [hm, hm, hm]
  refine IsSquareOf.isCompatible
    ((isSquareOf_squareIso _).paste ((isSquareOf_squareIso _).paste (isSquareOf_squareIso _)))
    (((isSquareOf_id f).tensor (isSquareOf_squareIso _)).paste
      ((isSquareOf_squareIso _).paste ((isSquareOf_squareIso _).tensor (isSquareOf_id g)))) ?_
    (isCanonical_hexagonatorReverse a b c).isOver (isCanonical_hexagonatorReverse a' b' c').isOver
  rintro (w | w | w) <;> rfl

end Canon.BordismBicategory

end

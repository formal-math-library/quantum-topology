import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Coherence
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SquareRepresented

/-!
# The associativity and unit cells of disjoint union are modifications

For the disjoint union of bordisms, the pentagonator and the three unit cells are natural: on
each side of each equation stands a square represented by the same map of bordisms, over cylinders
which the cell identifies. These are four fields of
`Canon.SymmetricMonoidalBicategoryData.IsModification`.
-/

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Manifold ContDiff

noncomputable section

namespace Canon.BordismBicategory

open Canon.Manifold SymmetricMonoidalBicategoryData

variable {d : ℕ}

/-- The pentagonator is a modification. -/
theorem pentagonator_natural {a a' b b' c c' e e' : BordismBicategory d} (f : a ⟶ a')
    (g : b ⟶ b') (h : c ⟶ c') (k : e ⟶ e') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (associatorNat f g h) (BicatSquare.id k))
        (BicatSquare.paste (associatorNat f (tensorHom g h) k)
          (BicatSquare.tensor (BicatSquare.id f) (associatorNat g h k))))
      (BicatSquare.paste (associatorNat (tensorHom f g) h k) (associatorNat f g (tensorHom h k)))
      (pentagonator a b c e) (pentagonator a' b' c' e') := by
  refine IsSquareOf.isCompatible
    (((isSquareOf_associatorNat f g h).tensor (isSquareOf_id k)).paste
      ((isSquareOf_associatorNat f (tensorHom g h) k).paste
        ((isSquareOf_id f).tensor (isSquareOf_associatorNat g h k))))
    ((isSquareOf_associatorNat (tensorHom f g) h k).paste
      (isSquareOf_associatorNat f g (tensorHom h k)))
    ?_ (isCanonical_pentagonator a b c e).isOver
    (isCanonical_pentagonator a' b' c' e').isOver
  rintro (((x | x) | x) | x) <;> rfl

/-- The middle unit cell is a modification. -/
theorem middleUnit_natural {a a' b b' : BordismBicategory d} (f : a ⟶ a') (g : b ⟶ b') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (rightUnitorNat f) (BicatSquare.id g))
        (BicatSquare.paste (associatorNat f (𝟙 unit) g)
          (BicatSquare.tensor (BicatSquare.id f) (leftUnitorNat g))))
      (BicatSquare.id (tensorHom f g)) (middleUnit a b) (middleUnit a' b') := by
  refine IsSquareOf.isCompatible
    (((isSquareOf_rightUnitorNat f).tensor (isSquareOf_id g)).paste
      ((isSquareOf_associatorNat f (𝟙 unit) g).paste
        ((isSquareOf_id f).tensor (isSquareOf_leftUnitorNat g))))
    (isSquareOf_id (tensorHom f g)) ?_ (isCanonical_middleUnit a b).isOver
    (isCanonical_middleUnit a' b').isOver
  rintro (x | x) <;> rfl

/-- The left unit cell is a modification. -/
theorem leftUnit_natural {a a' b b' : BordismBicategory d} (f : a ⟶ a') (g : b ⟶ b') :
    BicatSquare.IsCompatible
      (BicatSquare.tensor (leftUnitorNat f) (BicatSquare.id g))
      (BicatSquare.paste (associatorNat (𝟙 unit) f g) (leftUnitorNat (tensorHom f g)))
      (leftUnit a b) (leftUnit a' b') := by
  refine IsSquareOf.isCompatible ((isSquareOf_leftUnitorNat f).tensor (isSquareOf_id g))
    ((isSquareOf_associatorNat (𝟙 unit) f g).paste (isSquareOf_leftUnitorNat (tensorHom f g)))
    ?_ (isCanonical_leftUnit a b).isOver (isCanonical_leftUnit a' b').isOver
  rintro ((x | x) | x)
  · exact isEmptyElim (α := (Bord.emptyCylinder d).carrier) x
  · rfl
  · rfl

/-- The right unit cell is a modification. -/
theorem rightUnit_natural {a a' b b' : BordismBicategory d} (f : a ⟶ a') (g : b ⟶ b') :
    BicatSquare.IsCompatible
      (BicatSquare.tensor (BicatSquare.id f) (rightUnitorNat g))
      (BicatSquare.paste (rightUnitorNat (tensorHom f g)) (associatorNat f g (𝟙 unit)))
      (rightUnit a b) (rightUnit a' b') := by
  refine IsSquareOf.isCompatible ((isSquareOf_id f).tensor (isSquareOf_rightUnitorNat g))
    ((isSquareOf_rightUnitorNat (tensorHom f g)).paste (isSquareOf_associatorNat f g (𝟙 unit)))
    ?_ (isCanonical_rightUnit a b).isOver (isCanonical_rightUnit a' b').isOver
  rintro (x | x) <;> rfl

end Canon.BordismBicategory

end

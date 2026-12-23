import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SignatureTransformation

/-!
# The coherence cells with signatures are modifications

For the disjoint union with signatures, each equation of a modification is between structural
2-morphisms, so it is the one for bordisms with corners.
-/

open CategoryTheory Bicategory CategoryTheory.Prod

noncomputable section

namespace Canon.SignatureBordismBicategory

open SymmetricMonoidalBicategoryData SignatureBordism

/-- The pentagonator is a modification. -/
theorem pentagonator_natural {a a' b b' c c' e e' : SignatureBordismBicategory} (f : a ⟶ a')
    (g : b ⟶ b') (h : c ⟶ c') (k : e ⟶ e') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (associatorNat f g h) (BicatSquare.id k))
        (BicatSquare.paste (associatorNat f (tensorHom g h) k)
          (BicatSquare.tensor (BicatSquare.id f) (associatorNat g h k))))
      (BicatSquare.paste (associatorNat (tensorHom f g) h k) (associatorNat f g (tensorHom h k)))
      (pentagonator a b c e) (pentagonator a' b' c' e') := by
  refine IsStructural.eq ?_
  have e' := BordismBicategory.pentagonator_natural
    (a := a.underlying) (a' := a'.underlying) (b := b.underlying) (b' := b'.underlying)
      (c := c.underlying) (c' := c'.underlying) (e := e.underlying) (e' := e'.underlying)
      f.bordism g.bordism h.bordism k.bordism
  simp only [BicatSquare.IsCompatible] at e'
  exact e'

/-- The middle unit cell is a modification. -/
theorem middleUnit_natural {a a' b b' : SignatureBordismBicategory} (f : a ⟶ a') (g : b ⟶ b') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (rightUnitorNat f) (BicatSquare.id g))
        (BicatSquare.paste (associatorNat f (𝟙 unit) g)
          (BicatSquare.tensor (BicatSquare.id f) (leftUnitorNat g))))
      (BicatSquare.id (tensorHom f g)) (middleUnit a b) (middleUnit a' b') := by
  refine IsStructural.eq ?_
  have e' := BordismBicategory.middleUnit_natural
    (a := a.underlying) (a' := a'.underlying) (b := b.underlying) (b' := b'.underlying)
      f.bordism g.bordism
  simp only [BicatSquare.IsCompatible] at e'
  exact e'

/-- The left unit cell is a modification. -/
theorem leftUnit_natural {a a' b b' : SignatureBordismBicategory} (f : a ⟶ a') (g : b ⟶ b') :
    BicatSquare.IsCompatible
      (BicatSquare.tensor (leftUnitorNat f) (BicatSquare.id g))
      (BicatSquare.paste (associatorNat (𝟙 unit) f g) (leftUnitorNat (tensorHom f g)))
      (leftUnit a b) (leftUnit a' b') := by
  refine IsStructural.eq ?_
  have e' := BordismBicategory.leftUnit_natural
    (a := a.underlying) (a' := a'.underlying) (b := b.underlying) (b' := b'.underlying)
      f.bordism g.bordism
  simp only [BicatSquare.IsCompatible] at e'
  exact e'

/-- The right unit cell is a modification. -/
theorem rightUnit_natural {a a' b b' : SignatureBordismBicategory} (f : a ⟶ a') (g : b ⟶ b') :
    BicatSquare.IsCompatible
      (BicatSquare.tensor (BicatSquare.id f) (rightUnitorNat g))
      (BicatSquare.paste (rightUnitorNat (tensorHom f g)) (associatorNat f g (𝟙 unit)))
      (rightUnit a b) (rightUnit a' b') := by
  refine IsStructural.eq ?_
  have e' := BordismBicategory.rightUnit_natural
    (a := a.underlying) (a' := a'.underlying) (b := b.underlying) (b' := b'.underlying)
      f.bordism g.bordism
  simp only [BicatSquare.IsCompatible] at e'
  exact e'

variable {a a' b b' c c' : SignatureBordismBicategory}

/-- The first hexagonator of disjoint union is natural in surfaces. -/
theorem hexagonatorForward_natural (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (associatorNat f g h)
        (BicatSquare.paste (braidingNat f (tensorHom g h)) (associatorNat g h f)))
      (BicatSquare.paste (BicatSquare.tensor (braidingNat f g) (BicatSquare.id h))
        (BicatSquare.paste (associatorNat g f h)
          (BicatSquare.tensor (BicatSquare.id g) (braidingNat f h))))
      (hexagonatorForward a b c) (hexagonatorForward a' b' c') := by
  refine IsStructural.eq ?_
  have e' := BordismBicategory.hexagonatorForward_natural
    (a := a.underlying) (a' := a'.underlying) (b := b.underlying) (b' := b'.underlying)
      (c := c.underlying) (c' := c'.underlying) f.bordism g.bordism h.bordism
  simp only [BicatSquare.IsCompatible] at e'
  exact e'

/-- The second hexagonator of disjoint union is natural in surfaces. -/
theorem hexagonatorReverse_natural (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (associatorInvNat f g h)
        (BicatSquare.paste (braidingNat (tensorHom f g) h) (associatorInvNat h f g)))
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id f) (braidingNat g h))
        (BicatSquare.paste (associatorInvNat f h g)
          (BicatSquare.tensor (braidingNat f h) (BicatSquare.id g))))
      (hexagonatorReverse a b c) (hexagonatorReverse a' b' c') := by
  refine IsStructural.eq ?_
  have e' := BordismBicategory.hexagonatorReverse_natural
    (a := a.underlying) (a' := a'.underlying) (b := b.underlying) (b' := b'.underlying)
      (c := c.underlying) (c' := c'.underlying) f.bordism g.bordism h.bordism
  simp only [BicatSquare.IsCompatible, BicatSquare.mate, associatorInvNat] at e'
  exact e'

/-- The syllepsis of disjoint union is natural in surfaces. -/
theorem syllepsis_natural (f : a ⟶ a') (g : b ⟶ b') :
    BicatSquare.IsCompatible (BicatSquare.id (tensorHom f g))
      (BicatSquare.paste (braidingNat f g) (braidingNat g f))
      (syllepsis a b) (syllepsis a' b') := by
  refine IsStructural.eq ?_
  have e' := BordismBicategory.syllepsis_natural
    (a := a.underlying) (a' := a'.underlying) (b := b.underlying) (b' := b'.underlying)
      f.bordism g.bordism
  simp only [BicatSquare.IsCompatible] at e'
  exact e'

end Canon.SignatureBordismBicategory

end

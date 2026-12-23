import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory
import Canon.Other.Proofs.Lemmas.TQFT.Extended.SquareMate
import Canon.Other.Proofs.Lemmas.TQFT.Extended.SquareTensor
import Canon.Other.Proofs.TQFT.Extended.StructureSquares

/-!
# The coherence cells of disjoint union form modifications

Each side of the equation of a modification is a square along a frame, the two frames move points
in the same way, and the coherence cells are graph cells between their sides.
-/

open Set CategoryTheory Bicategory CategoryTheory.Prod

noncomputable section

namespace Canon.BordismPoints

open MooreBordism TwoCell SymmetricMonoidalBicategoryData SignedSubmanifold

universe u

variable {ε : Type u} [InvolutiveNeg ε] {a a' b b' c c' d d' : BordismPoints ε}

/-- The frame of the inverse associator square. -/
abbrev associatorInvFrame (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    SquareFrame (associatorArcs a b c).inv (associatorArcs a' b' c').inv
      (sumHom f (sumHom g h)) (sumHom (sumHom f g) h) :=
  .ofArcs (Relabelling.associator f g h).symm _ _ (fun _ _ => rfl) fun _ _ => rfl

/-- The mate of the associator square is along the inverse frame. -/
theorem isSquareAlong_associatorInv (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    IsSquareAlong (associatorInvFrame f g h) (associatorSquare f g h).mate :=
  IsSquareAlong.mate (F := associatorFrame f g h) (s := associatorSquare f g h)
    (isSquareAlong_squareIso _) fun _ _ => rfl

/-- The pentagonator is a modification. -/
theorem pentagonatorCell_natural (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') (k : d ⟶ d') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (sumSquare (associatorSquare f g h) (BicatSquare.id k))
        (BicatSquare.paste (associatorSquare f (sumHom g h) k)
          (sumSquare (BicatSquare.id f) (associatorSquare g h k))))
      (BicatSquare.paste (associatorSquare (sumHom f g) h k)
        (associatorSquare f g (sumHom h k)))
      (graphIso (endMap_pentagon a b c d)) (graphIso (endMap_pentagon a' b' c' d')) :=
  IsSquareAlong.isCompatible_of_isGraphCell
    ((((isSquareAlong_squareIso (associatorFrame f g h)).sum (IsSquareAlong.id k))).paste
      ((isSquareAlong_squareIso (associatorFrame f (sumHom g h) k)).paste
        ((IsSquareAlong.id f).sum (isSquareAlong_squareIso (associatorFrame g h k)))))
    ((isSquareAlong_squareIso (associatorFrame (sumHom f g) h k)).paste
      (isSquareAlong_squareIso (associatorFrame f g (sumHom h k)))) <| by
    show EqOn ((pointTags.prodId.unionMap _root_.id (Prod.map _root_.id pointTags.assocMap)) ∘
        (Prod.map _root_.id pointTags.assocMap) ∘
        (pointTags.prodId.unionMap (Prod.map _root_.id pointTags.assocMap) _root_.id))
      ((Prod.map _root_.id pointTags.assocMap) ∘
        (Prod.map _root_.id pointTags.assocMap)) _
    rw [← Tagging.prodId_assocMap]
    rintro p (⟨q, ⟨r, ⟨x, -, rfl⟩ | ⟨x, -, rfl⟩, rfl⟩ | ⟨x, -, rfl⟩, rfl⟩ | ⟨x, -, rfl⟩) <;>
      simp [Tagging.assocMap, Tagging.desc_left, Tagging.desc_right, Tagging.unionMap_left,
        Tagging.unionMap_right]

/-- The middle unit cell is a modification. -/
theorem middleUnitCell_natural (f : a ⟶ a') (g : b ⟶ b') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (sumSquare (rightUnitorSquare f) (BicatSquare.id g))
        (BicatSquare.paste (associatorSquare f (𝟙 (BordismPoints.empty (ε := ε))) g)
          (sumSquare (BicatSquare.id f) (leftUnitorSquare g))))
      (BicatSquare.id (sumHom f g)) (graphIso (endMap_middleUnit a b))
      (graphIso (endMap_middleUnit a' b')) :=
  IsSquareAlong.isCompatible_of_isGraphCell
    (((isSquareAlong_squareIso (rightUnitorFrame f)).sum (IsSquareAlong.id g)).paste
      ((isSquareAlong_squareIso (associatorFrame f (𝟙 (BordismPoints.empty (ε := ε))) g)).paste
        ((IsSquareAlong.id f).sum (isSquareAlong_squareIso (leftUnitorFrame g)))))
    (IsSquareAlong.id (sumHom f g)) <| by
    show EqOn (pointTags.prodId.unionMap _root_.id
        (Prod.map _root_.id (pointTags.desc _root_.id _root_.id)) ∘
        (Prod.map _root_.id pointTags.assocMap) ∘
        (pointTags.prodId.unionMap pointTags.prodId.left.toFun _root_.id))
      _root_.id _
    rw [← Tagging.prodId_assocMap, ← Tagging.prodId_desc_id]
    rintro p (⟨x, -, rfl⟩ | ⟨x, -, rfl⟩) <;>
      simp [Tagging.assocMap, Tagging.desc_left, Tagging.desc_right, Tagging.unionMap_left,
        Tagging.unionMap_right]

/-- The left unit cell is a modification. -/
theorem leftUnitCell_natural (f : a ⟶ a') (g : b ⟶ b') :
    BicatSquare.IsCompatible
      (sumSquare (leftUnitorSquare f) (BicatSquare.id g))
      (BicatSquare.paste (associatorSquare (𝟙 (BordismPoints.empty (ε := ε))) f g)
        (leftUnitorSquare (sumHom f g)))
      (graphIso (endMap_leftUnit a b)) (graphIso (endMap_leftUnit a' b')) :=
  IsSquareAlong.isCompatible_of_isGraphCell
    ((isSquareAlong_squareIso (leftUnitorFrame f)).sum (IsSquareAlong.id g))
    ((isSquareAlong_squareIso (associatorFrame (𝟙 (BordismPoints.empty (ε := ε))) f g)).paste
      (isSquareAlong_squareIso (leftUnitorFrame (sumHom f g)))) <| by
    show EqOn (pointTags.prodId.unionMap
        (Prod.map _root_.id (pointTags.desc _root_.id _root_.id)) _root_.id)
      ((Prod.map _root_.id (pointTags.desc _root_.id _root_.id)) ∘
        (Prod.map _root_.id pointTags.assocMap)) _
    rw [← Tagging.prodId_assocMap, ← Tagging.prodId_desc_id]
    rintro p (⟨q, ⟨x, ⟨-, hx⟩, rfl⟩ | ⟨x, -, rfl⟩, rfl⟩ | ⟨x, -, rfl⟩)
    · exact hx.elim
    all_goals simp [Tagging.assocMap, Tagging.desc_left, Tagging.desc_right, Tagging.unionMap_left,
      Tagging.unionMap_right]

/-- The right unit cell is a modification. -/
theorem rightUnitCell_natural (f : a ⟶ a') (g : b ⟶ b') :
    BicatSquare.IsCompatible
      (sumSquare (BicatSquare.id f) (rightUnitorSquare g))
      (BicatSquare.paste (rightUnitorSquare (sumHom f g))
        (associatorSquare f g (𝟙 (BordismPoints.empty (ε := ε)))))
      (graphIso (endMap_rightUnit a b)) (graphIso (endMap_rightUnit a' b')) :=
  IsSquareAlong.isCompatible_of_isGraphCell
    ((IsSquareAlong.id f).sum (isSquareAlong_squareIso (rightUnitorFrame g)))
    ((isSquareAlong_squareIso (rightUnitorFrame (sumHom f g))).paste
      (isSquareAlong_squareIso (associatorFrame f g (𝟙 (BordismPoints.empty (ε := ε)))))) <| by
    show EqOn ((pointTags.prodId.unionMap _root_.id pointTags.prodId.left.toFun))
      ((Prod.map _root_.id pointTags.assocMap) ∘
        pointTags.prodId.left.toFun) _
    rw [← Tagging.prodId_assocMap]
    rintro p (⟨x, -, rfl⟩ | ⟨x, -, rfl⟩) <;>
      simp [Tagging.assocMap, Tagging.desc_left, Tagging.desc_right, Tagging.unionMap_left,
        Tagging.unionMap_right]

/-- The forward hexagonator is a modification. -/
theorem hexagonatorForwardCell_natural (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (associatorSquare f g h)
        (BicatSquare.paste (braidingSquare f (sumHom g h)) (associatorSquare g h f)))
      (BicatSquare.paste (sumSquare (braidingSquare f g) (BicatSquare.id h))
        (BicatSquare.paste (associatorSquare g f h)
          (sumSquare (BicatSquare.id g) (braidingSquare f h))))
      (graphIso (endMap_hexagonForward a b c)) (graphIso (endMap_hexagonForward a' b' c')) :=
  IsSquareAlong.isCompatible_of_isGraphCell
    ((isSquareAlong_squareIso (associatorFrame f g h)).paste
      ((isSquareAlong_squareIso (braidingFrame f (sumHom g h))).paste
        (isSquareAlong_squareIso (associatorFrame g h f))))
    (((isSquareAlong_squareIso (braidingFrame f g)).sum (IsSquareAlong.id h)).paste
      ((isSquareAlong_squareIso (associatorFrame g f h)).paste
        ((IsSquareAlong.id g).sum (isSquareAlong_squareIso (braidingFrame f h))))) <| by
    show EqOn ((Prod.map _root_.id pointTags.assocMap) ∘
        (Prod.map _root_.id pointTags.braidMap) ∘
        (Prod.map _root_.id pointTags.assocMap))
      ((pointTags.prodId.unionMap _root_.id (Prod.map _root_.id pointTags.braidMap)) ∘
        (Prod.map _root_.id pointTags.assocMap) ∘
        (pointTags.prodId.unionMap (Prod.map _root_.id pointTags.braidMap) _root_.id)) _
    rw [← Tagging.prodId_assocMap, ← Tagging.prodId_braidMap]
    rintro p (⟨q, ⟨x, -, rfl⟩ | ⟨x, -, rfl⟩, rfl⟩ | ⟨x, -, rfl⟩) <;>
      simp [Tagging.assocMap, Tagging.braidMap, Tagging.desc_left, Tagging.desc_right,
        Tagging.unionMap_left, Tagging.unionMap_right]

/-- The reverse hexagonator is a modification. -/
theorem hexagonatorReverseCell_natural (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (associatorSquare f g h).mate
        (BicatSquare.paste (braidingSquare (sumHom f g) h) (associatorSquare h f g).mate))
      (BicatSquare.paste (sumSquare (BicatSquare.id f) (braidingSquare g h))
        (BicatSquare.paste (associatorSquare f h g).mate
          (sumSquare (braidingSquare f h) (BicatSquare.id g))))
      (graphIso (endMap_hexagonReverse a b c)) (graphIso (endMap_hexagonReverse a' b' c')) :=
  IsSquareAlong.isCompatible_of_isGraphCell
    ((isSquareAlong_associatorInv f g h).paste
      ((isSquareAlong_squareIso (braidingFrame (sumHom f g) h)).paste
        (isSquareAlong_associatorInv h f g)))
    (((IsSquareAlong.id f).sum (isSquareAlong_squareIso (braidingFrame g h))).paste
      ((isSquareAlong_associatorInv f h g).paste
        ((isSquareAlong_squareIso (braidingFrame f h)).sum (IsSquareAlong.id g)))) <| by
    show EqOn ((Prod.map _root_.id pointTags.assocInvMap) ∘
        (Prod.map _root_.id pointTags.braidMap) ∘
        (Prod.map _root_.id pointTags.assocInvMap))
      ((pointTags.prodId.unionMap (Prod.map _root_.id pointTags.braidMap) _root_.id) ∘
        (Prod.map _root_.id pointTags.assocInvMap) ∘
        (pointTags.prodId.unionMap _root_.id (Prod.map _root_.id pointTags.braidMap))) _
    rw [← Tagging.prodId_assocInvMap, ← Tagging.prodId_braidMap]
    rintro p (⟨x, -, rfl⟩ | ⟨q, ⟨x, -, rfl⟩ | ⟨x, -, rfl⟩, rfl⟩) <;>
      simp [Tagging.assocInvMap, Tagging.braidMap, Tagging.desc_left, Tagging.desc_right,
        Tagging.unionMap_left, Tagging.unionMap_right]

/-- The syllepsis is a modification. -/
theorem syllepsisCell_natural (f : a ⟶ a') (g : b ⟶ b') :
    BicatSquare.IsCompatible (BicatSquare.id (sumHom f g))
      (BicatSquare.paste (braidingSquare f g) (braidingSquare g f))
      (graphIso (endMap_syllepsis a b)) (graphIso (endMap_syllepsis a' b')) :=
  IsSquareAlong.isCompatible_of_isGraphCell (IsSquareAlong.id (sumHom f g))
    ((isSquareAlong_squareIso (braidingFrame f g)).paste
      (isSquareAlong_squareIso (braidingFrame g f))) <| by
    show EqOn _root_.id
      ((Prod.map _root_.id pointTags.braidMap) ∘
        (Prod.map _root_.id pointTags.braidMap)) _
    rw [← Tagging.prodId_braidMap]
    exact fun p hp => (pointTags.prodId.leftInvOn_braidMap _ _ hp).symm

end Canon.BordismPoints

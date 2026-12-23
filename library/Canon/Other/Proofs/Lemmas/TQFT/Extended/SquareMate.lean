import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Mate
import Canon.Other.Proofs.Lemmas.TQFT.Extended.SquarePaste

/-!
# Squares along relabellings and graph cells

The sides of a square along a frame are marked bordisms, so squares with the same map are
compatible along graph cells between their sides, and the mate of a square along a frame is along
any frame with the inverse map.
-/

open Set CategoryTheory Bicategory

noncomputable section

namespace Canon.BordismPoints

open MooreBordism

universe u

variable {ε : Type u} [InvolutiveNeg ε] {X X' Y Y' : BordismPoints ε}

namespace SquareFrame

variable {u : X ⟶ Y} {v : X' ⟶ Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}

/-- The left side of a frame as a marking. -/
@[reducible]
def leftMarking (F : SquareFrame u v f g) : Marking u := ⟨F.left, F.left_source⟩

/-- The right side of a frame as a marking. -/
@[reducible]
def rightMarking (F : SquareFrame u v f g) : Marking v := ⟨F.right, F.right_source⟩

end SquareFrame

namespace IsSquareAlong

/-- Squares with the same map are compatible along graph cells between their sides. -/
theorem isCompatible_of_isGraphCell {u u' : X ⟶ Y} {v v' : X' ⟶ Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}
    {F : SquareFrame u v f g} {F' : SquareFrame u' v' f g} {s : BicatSquare u v f g}
    {t : BicatSquare u' v' f g} {p : u ≅ u'} {p' : v ≅ v'} [TwoCell.IsGraphCell p.hom]
    [TwoCell.IsGraphCell p'.hom] (hs : IsSquareAlong F s) (ht : IsSquareAlong F' t)
    (hm : EqOn F.map.toFun F'.map.toFun f.toSubmanifold.carrier) :
    BicatSquare.IsCompatible s t p p' :=
  isCompatible hs ht (TwoCell.IsGraphCell.corresponds p.hom F.leftMarking F'.leftMarking).2
    (TwoCell.IsGraphCell.corresponds p'.hom F.rightMarking F'.rightMarking).2 hm fun _ ha =>
      (F.map_source ha).trans
        ((TwoCell.IsGraphCell.corresponds p.hom F.leftMarking F'.leftMarking).1 ha)

variable {e : X ≌ Y} {e' : X' ≌ Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}

/-- The mate of a square along a frame is along any frame with the inverse map. -/
theorem mate [TwoCell.IsGraphCell e.unit.hom] [TwoCell.IsGraphCell e'.unit.hom]
    {F : SquareFrame e.hom e'.hom f g} {F' : SquareFrame e.inv e'.inv g f}
    {s : BicatSquare e.hom e'.hom f g} (hs : IsSquareAlong F s)
    (hm : EqOn F'.map.toFun F.map.invFun g.toSubmanifold.carrier) :
    IsSquareAlong F' s.mate := by
  have ht := isSquareAlong_squareIso F'
  have : TwoCell.IsGraphCell e.unit.symm.hom := TwoCell.isGraphCell_inv e.unit
  have : TwoCell.IsGraphCell e'.unit.symm.hom := TwoCell.isGraphCell_inv e'.unit
  have h := isCompatible_of_isGraphCell (p := e.unit.symm) (p' := e'.unit.symm) (hs.paste ht)
    (IsSquareAlong.id f) fun a ha => by
      show F'.map.toFun (F.map.toFun a) = a
      rw [hm (F.map.isSignedMap_toFun.1 ha), F.map.left_inv ha]
  rwa [← BicatSquare.eq_mate_of_isCompatible h]

end IsSquareAlong

end Canon.BordismPoints

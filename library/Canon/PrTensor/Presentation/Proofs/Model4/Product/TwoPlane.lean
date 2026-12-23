import Canon.PrTensor.Presentation.Proofs.Model.TwoColour
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.TrivialPlane

/-!
# The planes of the colours of two points

A colour of two points is empty, one point or both. Its plane is the trivial plane, one of two
factors or the target of a product. Its rows and its columns are the collages of that colour for
the rows and for the columns.

## Main definitions

* `BraidedDualizability.BrTensModel.twoPlane`: the plane of a colour of two points.
-/

noncomputable section

open CategoryTheory

namespace BraidedDualizability.BrTensModel

open Canon TensModel TensModel.UnitVect

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] (A B C : Plane k P Q)

/-- The plane of a colour of two points. -/
def twoPlane : Option TwoPart → Plane k P Q
  | none => trivialPlane k P Q
  | some .fst => A
  | some .snd => B
  | some .both => C

/-- The rows of the plane of a colour are the collages of that colour for the rows. -/
theorem twoPlane_row (c : Option TwoPart) (p q : Q) (g : p ≤ q) :
    (twoPlane A B C c).row p q g = twoCollage (A.row p q g) (B.row p q g) (C.row p q g) c := by
  obtain _ | _ | _ | _ := c <;> rfl

/-- The columns of the plane of a colour are the collages of that colour for the columns. -/
theorem twoPlane_col (c : Option TwoPart) (i j : P) (h : i ≤ j) :
    (twoPlane A B C c).col i j h = twoCollage (A.col i j h) (B.col i j h) (C.col i j h) c := by
  obtain _ | _ | _ | _ := c <;> rfl

/-- The plane of a colour restricts to that of the restricted planes. -/
theorem twoPlane_restrict {P' Q' : Type} [Preorder P'] [Preorder Q'] (f : P' →o P) (e : Q' →o Q)
    (c : Option TwoPart) :
    (twoPlane A B C c).restrict f e =
      twoPlane (A.restrict f e) (B.restrict f e) (C.restrict f e) c := by
  obtain _ | _ | _ | _ := c <;> rfl

end BraidedDualizability.BrTensModel

end

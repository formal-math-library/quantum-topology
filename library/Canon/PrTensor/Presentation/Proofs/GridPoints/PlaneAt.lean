import Canon.Lemmas.ComparisonTheorems.TCPresentation.Multilinear.Unary
import Canon.PrTensor.Presentation.Proofs.GridPoints.GridPush
import Canon.PrTensor.Presentation.Proofs.GridPoints.GridSpine

/-!
# The points of the planes of a grid

A point of a grid has a point of the plane of every subset.  For a grid with one colour, a point of
the grid is determined by its point of the plane of this colour.

## Main definitions and results

* `BraidedDualizability.BrTensModel.GridPoint.planeAt`: the point of the plane of a subset.
* `BraidedDualizability.BrTensModel.GridPoint.isEquivalence_planeAt`: grids with one colour.
-/

universe u

noncomputable section

open CategoryTheory

namespace BraidedDualizability.BrTensModel.GridPoint

open TensModel
open ComparisonTheorems.TCPresentation.Points (ColourTensor singleColour)

variable {k : Type u} [Field k] {n n' : ℕ} {P Q P' Q' : Type} [Preorder P] [Preorder Q]
  [Preorder P'] [Preorder Q'] (L : GridData k n P Q)

/-- The points of the plane of a subset that the points of a grid have. -/
@[simps]
def planeAt (S : Fin n → Bool) : GridPoint L ⥤ PlanePoint (L.plane S) where
  obj x := x.point S
  map f := f.app S

/-- A point of a grid with one colour is determined by its point of the plane of this colour, and
all points of this plane occur. -/
theorem isEquivalence_planeAt (L : GridData k 1 P Q) {S : Fin 1 → Bool} (hS : S 0 = true) :
    (planeAt L S).IsEquivalence := by
  obtain rfl : S = singleColour 0 := funext fun t => by
    obtain rfl := Subsingleton.elim t 0
    exact hS.trans (decide_eq_true rfl).symm
  have : (ColourTensor.Family.atoms L.pointTensor).IsEquivalence := { }
  have := ComparisonTheorems.TCPresentation.isEquivalence_eval
    (C := fun t => PlanePoint (L.plane (singleColour t))) (a := 0) fun t => Subsingleton.elim t 0
  exact inferInstanceAs (toFamily L ⋙ ColourTensor.Family.atoms L.pointTensor ⋙
    Pi.eval (fun t => PlanePoint (L.plane (singleColour t))) 0).IsEquivalence

end BraidedDualizability.BrTensModel.GridPoint

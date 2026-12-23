import Canon.PrTensor.Presentation.Proofs.Model4.Colour.OfPlane
import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridCondition

/-!
# The condition cutting out the model

The grids of the model are Morita grids with canonical unit data. Restriction preserves both, on
one colour such a grid is that of its plane and on no colour there is at most one.

## Main definitions

* `BraidedDualizability.BrTensModel.moritaGridCondition`: Morita grids with canonical units.
* `BraidedDualizability.BrTensModel.moritaGridCondition.ofPlane`: the grid of a Morita plane.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k]

variable (k) in
/-- The condition of being a grid of the Morita 4-category with canonical unit data. -/
def moritaGridCondition : GridCondition k where
  holds L := L.IsMorita ∧ L.HasCanonicalUnits
  pullback φ f e h := ⟨h.1.pullback φ f e, h.2.pullback φ f e⟩

namespace moritaGridCondition

variable {P Q P' Q' : Type} [Preorder P] [Preorder Q] [Preorder P'] [Preorder Q']

/-- The grid on one point of a plane of the Morita 4-category. -/
def ofPlane (A : Plane k P Q) (hA : A.IsMorita) : (moritaGridCondition k).Obj 1 P Q :=
  ⟨GridData.ofPlane A, GridData.isMorita_ofPlane hA, GridData.hasCanonicalUnits_ofPlane A⟩

/-- Every grid on one point is that of its plane. -/
theorem eq_ofPlane (x : (moritaGridCondition k).Obj 1 P Q) :
    x = ofPlane (x.1.plane (fullColour 1)) (x.2.1.plane _) :=
  Subtype.ext x.2.2.eq_ofPlane

/-- Grids on one point with the same plane at it are equal. -/
theorem ext_plane {x y : (moritaGridCondition k).Obj 1 P Q}
    (h : x.1.plane (fullColour 1) = y.1.plane (fullColour 1)) : x = y :=
  Subtype.ext (x.2.2.ext_plane y.2.2 h)

/-- The grid of a plane restricts to that of the restricted plane. -/
theorem pullback_ofPlane (A : Plane k P Q) (hA : A.IsMorita) (f : P' →o P) (e : Q' →o Q) :
    (ofPlane A hA).pullback (ColourMap.id 1) f e = ofPlane (A.restrict f e) (hA.restrict f e) :=
  Subtype.ext (GridData.pullback_id_ofPlane A f e)

/-- Over no point there is at most one grid. -/
instance : Subsingleton ((moritaGridCondition k).Obj 0 P Q) :=
  ⟨fun x y ↦ Subtype.ext (x.2.2.eq_of_isMorita x.2.1 y.2.2 y.2.1)⟩

end moritaGridCondition

end BraidedDualizability.BrTensModel

end

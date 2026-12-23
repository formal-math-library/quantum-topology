import Canon.PrTensor.Presentation.Proofs.Model4.Colour.CanonicalUnits
import Canon.PrTensor.Presentation.Proofs.Model4.Product.Unit

/-!
# The unit among grids on one colour

A grid with canonical units read at an empty colour is the grid of the plane of vector spaces. So
the image of a grid on no colour in the grids on one colour is that of vector spaces.

## Main results

* `BraidedDualizability.BrTensModel.GridData.HasCanonicalUnits.plane_pullback_of_isColourEmpty`:
  its plane;
* `BraidedDualizability.BrTensModel.GridData.HasCanonicalUnits.pullback_eq_of_plane_vect`: the
  grid itself.
-/

noncomputable section

open Canon

namespace BraidedDualizability.BrTensModel.GridData.HasCanonicalUnits

open TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ} {P Q Q' : Type} [Preorder P] [Preorder Q] [Preorder Q']
  {L : GridData k m P Q}

/-- At an empty colour a grid with canonical units has on one point the plane of vector spaces. -/
theorem plane_pullback_of_isColourEmpty (hL : L.HasCanonicalUnits) {φ : ColourMap 1 m}
    (hφ : IsColourEmpty (φ.toFun (fullColour 1))) (f : Fin 1 →o P) (e : Q' →o Q) :
    (L.pullback φ f e).plane (fullColour 1) = objPlane (PrTensor.BrTensCat.vect k) Q' := by
  change (L.plane (φ.toFun (fullColour 1))).restrict f e = _
  rw [hL.plane_empty hφ, trivialPlane_restrict, trivialPlane_eq_objPlane]

/-- Read at an empty colour a grid with canonical units is every such grid on one colour whose
plane is that of vector spaces. -/
theorem pullback_eq_of_plane_vect (hL : L.HasCanonicalUnits) {φ : ColourMap 1 m}
    (hφ : IsColourEmpty (φ.toFun (fullColour 1))) (f : Fin 1 →o P) (e : Q' →o Q)
    {L' : GridData k 1 (Fin 1) Q'} (hL' : L'.HasCanonicalUnits)
    (h : L'.plane (fullColour 1) = objPlane (PrTensor.BrTensCat.vect k) Q') :
    L.pullback φ f e = L' :=
  (hL.pullback φ f e).ext_plane hL' ((hL.plane_pullback_of_isColourEmpty hφ f e).trans h.symm)

end BraidedDualizability.BrTensModel.GridData.HasCanonicalUnits

end

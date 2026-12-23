import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.ObjectExhaustion
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.UnitHom
import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.GridEquivalence
import Canon.PrTensor.Presentation.Proofs.Model4.Product.UnitGrid

/-!
# The grids of braided tensor categories

The grid on one colour of a braided tensor category is that of its plane. The grids on one point
restrict to each other, every grid with canonical units on one point is compared with one of them
by an equivalence of planes, and read at no colour a grid with canonical units is that of vector
spaces.

## Main results

* `BraidedDualizability.BrTensModel.GridData.HasCanonicalUnits.exists_gridHom_objPlane`: every
  grid on one point is compared with that of a braided tensor category;
* `BraidedDualizability.BrTensModel.GridData.HasCanonicalUnits.pullback_eq_ofPlane_vect`: the
  unit.
-/

noncomputable section

open Canon

namespace BraidedDualizability.BrTensModel.GridData

open TensModel

universe u

variable {k : Type u} [Field k]

/-- Read at no colour a grid with canonical units on one point is that of vector spaces. -/
theorem HasCanonicalUnits.pullback_eq_ofPlane_vect {m : ℕ} {P Q Q' : Type} [Preorder P]
    [Preorder Q] [Preorder Q'] {L : GridData k m P Q} (hL : L.HasCanonicalUnits)
    {φ : ColourMap 1 m} (hφ : IsColourEmpty (φ.toFun (fullColour 1))) (f : Fin 1 →o P)
    (e : Q' →o Q) :
    L.pullback φ f e = ofPlane (objPlane (PrTensor.BrTensCat.vect k) Q') :=
  hL.pullback_eq_of_plane_vect hφ f e (hasCanonicalUnits_ofPlane _) rfl

/-- A grid on one colour and one point with canonical units maps to that of a braided tensor
category by a morphism which is an equivalence on every box. -/
theorem HasCanonicalUnits.exists_gridHom_objPlane {L : GridData k 1 (Fin 1) (Fin 1)}
    (hL : L.HasCanonicalUnits) :
    ∃ (X : PrTensor.BrTensCat k) (F : GridHom L (ofPlane (objPlane X (Fin 1)))),
      ∀ S p q g i j h, (((F.hom S).row p q g).app i j h).IsEquivalence := by
  obtain ⟨A, rfl⟩ : ∃ A : Plane k (Fin 1) (Fin 1), L = ofPlane A :=
    ⟨_, hL.ext_plane (hasCanonicalUnits_ofPlane _) rfl⟩
  obtain ⟨X, F, hF⟩ := exists_planeHom_objPlane A
  exact ⟨X, GridHom.ofPlaneHom F, GridHom.isEquivalence_box_of_fullColour
    (hasCanonicalUnits_ofPlane _) (hasCanonicalUnits_ofPlane _) _ hF⟩

end BraidedDualizability.BrTensModel.GridData

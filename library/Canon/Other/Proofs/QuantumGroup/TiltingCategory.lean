import Canon.Other.Proofs.HopfAlgebra.ModuleCategory
import Canon.Other.Proofs.QuantumGroup.Tilting

/-!
# The category of tilting modules

Tilting modules of the specialised Lusztig form, as a property of objects of the category of its
finite-dimensional modules; the category of tilting modules is the full subcategory.
-/

noncomputable section

open CategoryTheory

namespace Canon.LusztigSpecialisation

variable {I : Type*} (D : CartanDatum I) {k : Type*} [Field k] [CharZero k] (ζ : kˣ)

/-- The finite-dimensional tilting modules of type 1, as a property of objects of the category of
finite-dimensional modules. Its full subcategory is the category of tilting modules.



-/
def tiltingModules : ObjectProperty (FinDimModule k (LusztigSpecialisation D ζ)) :=
  fun X => IsTypeOne D ζ X ∧ IsTilting D ζ X

end Canon.LusztigSpecialisation

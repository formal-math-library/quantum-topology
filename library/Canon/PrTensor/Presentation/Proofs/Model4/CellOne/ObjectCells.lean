import Canon.PrTensor.Presentation.Proofs.Model.CellCollage
import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.BraidedCode
import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.ObjectPlane

/-!
# The planes of braided tensor categories

The constant plane of the code of a braided tensor category is its vertex in the model; its only
row is the collage of the underlying tensor category.

## Main definitions

* `BraidedDualizability.BrTensModel.objPlane`: the plane of a braided tensor category.

## Main results

* `BraidedDualizability.BrTensModel.isMorita_objPlane`: it is Morita.
-/

noncomputable section

open CategoryTheory MonoidalCategory Canon.Bridge.PrTensorCells

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] (X : PrTensor.BrTensCat k) (Q Q' : Type) [Preorder Q]
  [Preorder Q']

/-- The plane on one point and `Q` of a braided tensor category: the constant plane of its code. -/
def objPlane : Plane k (Fin 1) Q :=
  braidedPlane (TensorCat.code (tens X.toTensCat)) Q

/-- The plane of a braided tensor category is Morita. -/
theorem isMorita_objPlane : (objPlane X Q).IsMorita :=
  isMorita_braidedPlane _ Q

/-- The planes of a braided tensor category restrict to each other. -/
theorem objPlane_restrict (e : Q' →o Q) :
    (objPlane X Q).restrict OrderHom.id e = objPlane X Q' :=
  rfl

/-- On one point every monotone map restricts the plane of a braided tensor category to itself. -/
theorem objPlane_restrict_of_subsingleton (f : Fin 1 →o Fin 1) (e : Q' →o Q) :
    (objPlane X Q).restrict f e = objPlane X Q' :=
  (congrArg (fun f ↦ (objPlane X Q).restrict f e)
    (OrderHom.ext f OrderHom.id (funext fun _ ↦ Subsingleton.elim _ _))).trans
    (objPlane_restrict X Q Q' e)

end BraidedDualizability.BrTensModel

end

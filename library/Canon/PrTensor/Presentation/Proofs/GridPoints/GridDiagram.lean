import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.UnitValues
import Canon.PrTensor.Presentation.Proofs.GridPoints.GridStringPoint
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridHomInverse

/-!
# The diagrams of grids in the bicategory of families of presentable categories

Over a simplicial set with a map to the nerve of the category of places, a grid gives the diagram of
the families of categories of its restrictions.  A morphism of grids gives a transformation of these
diagrams, and an icon gives a modification.

## Main definitions and results

* `BraidedDualizability.BrTensModel.familyDiagram`: the diagram of a grid.
* `BraidedDualizability.BrTensModel.familyTrans`: the transformation of a morphism, as a functor.
* `BraidedDualizability.BrTensModel.isUnitArrow_familyTrans`: that of an equivalence on every box.
-/

universe w

noncomputable section

open CategoryTheory Bicategory PrTensor

namespace BraidedDualizability.BrTensModel

open ComparisonTheorems.TCPresentation (Diagrams valueTrans valuesAt)
open PrTensor.AlgebraPoints (IsUnitArrow)

variable {k : Type w} [Field k] {m a b : ℕ} {K : SSet.{w + 2}}
  (P : K ⟶ nerve (GridPlace.{w + 2} m a b))

/-- The diagram of the families of categories of a grid at places. -/
def familyDiagram (L : GridData k m (Fin (a + 1)) (Fin (b + 1))) : Diagrams K (PrOp2.{w} k) :=
  valuesAt (gridFamilies k m a b) P L

variable {L M : GridData k m (Fin (a + 1)) (Fin (b + 1))}

variable (L M) in
/-- The transformation of diagrams of a morphism of grids, as a functor. -/
def familyTrans : GridHom L M ⥤ (familyDiagram P L ⟶ familyDiagram P M) :=
  valueTrans (gridFamilies k m a b) P L M

/-- The transformation of a morphism of grids keeps the indices. -/
theorem keepsIndices_familyTrans (F : GridHom L M) : KeepsIndices ((familyTrans P L M).obj F) :=
  keepsIndices_valueTrans _ P fun _ _ => rfl

/-- The transformation of a morphism of grids that is an equivalence on every box consists of
equivalences over identities. -/
theorem isUnitArrow_familyTrans (F : GridHom L M)
    [∀ S p q g i j h, (((F.hom S).row p q g).app i j h).IsEquivalence] (s) :
    IsUnitArrow (PrOp2.proj k) (((familyTrans P L M).obj F).app s) :=
  isUnitArrow_valueTrans _ P ⟨F.inverse, ⟨F.compInverse⟩, ⟨F.inverseComp⟩⟩ (fun _ _ => rfl) s

end BraidedDualizability.BrTensModel

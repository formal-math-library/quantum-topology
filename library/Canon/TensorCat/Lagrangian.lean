/-
Lagrangian subcategories of braided linear monoidal categories.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Tannakian.Symmetric
import Canon.TensorCat.Centralizer
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.ObjectProperty.Retract

/-!
# Lagrangian subcategories

A subcategory of a braided category is given by the class of its objects, a
`CategoryTheory.ObjectProperty`.

* `TensorCat.IsLagrangianSubcategory k E`: `E` is a Tannakian fusion subcategory that is equal
  to its centralizer.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

/-- A class `E` of objects of a braided `k`-linear monoidal category is a Lagrangian subcategory
when

* it is a fusion subcategory: it contains the unit object, is closed under tensor products,
  direct sums of two objects and direct summands (retracts);
* it is Tannakian: with the braiding of the ambient category it is equivalent, as a `k`-linear
  braided category, to the representations of a finite group with the flip of tensor factors;
* it is equal to its centralizer.

Convention: the ambient category is any braided `k`-linear monoidal category, where the source takes a braided fusion category, so that the notion applies to a Drinfeld centre without first proving that the centre is fusion.

See more: egno-tensor-categories p.330
See more: standard textbooks -/
structure IsLagrangianSubcategory (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    (E : ObjectProperty C) : Prop where
  /-- `E` contains the unit object and is closed under tensor products. -/
  isMonoidal : E.IsMonoidal
  /-- `E` is closed under direct summands. -/
  isStableUnderRetracts : E.IsStableUnderRetracts
  /-- `E` is closed under direct sums of two objects. -/
  prop_biprod {X Y : C} (b : BinaryBicone X Y) : b.IsBilimit → E X → E Y → E b.pt
  /-- `E` is Tannakian. -/
  isTannakian : haveI := isMonoidal; IsTannakian k E.FullSubcategory
  /-- `E` is its own centralizer. -/
  centralizer_eq : centralizer E = E

end TensorCat

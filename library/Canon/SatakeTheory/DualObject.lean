import Canon.InfinityCat.Dualisable

/-!
# Duals in a symmetric monoidal infinity-category

An object is dualisable if it has a dual, and two duals of one object are equivalent.  The dual of a
line bundle is its inverse for the tensor product.

## Main definition

* `SatakeTheory.IsDualObject p x y`: the object `y` is a dual of `x`.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat

namespace SatakeTheory

/-- Let `p : C^⊗ ⟶ N(Fin_*)` be a symmetric monoidal infinity-category.  The object `y` of `C` is a
*dual* of the object `x` if there are an evaluation `y ⊗ x ⟶ 1` and a coevaluation `1 ⟶ x ⊗ y` whose
two triangle composites, on `x` and on `y`, are homotopic to the identities.

See more: lurie-ha p.619
See more: lurie-ha p.620
Convention: the evaluation is asked to exist and is no part of the data; left and right duals agree by symmetry; stated for any map p to N(Fin_*), the source's case being a symmetric monoidal one. -/
def IsDualObject {X : SSet.{u}} (p : X ⟶ NFin.{u}) (x y : (underlying p : SSet.{u}) _⦋0⦌) : Prop :=
  IsDualPair (homotopyIndex p) (Truncated.HomotopyCategory.mk x.1)
    (Truncated.HomotopyCategory.mk y.1)

end SatakeTheory

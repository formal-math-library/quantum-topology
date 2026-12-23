/-
Sets of 1-morphisms with adjoints in the set.
-/
import Canon.HigherCat.Adjoints

/-!
# Sets of 1-morphisms closed under adjoints

The fully dualizable part of a higher category is the largest subcategory in which every morphism
has a left and a right adjoint, adjoints in the subcategory.  Here the condition is stated for a set
of 1-morphisms.

## Main definition

* `Published2.HigherCat.IsAdjointClosed Y A`: every member of the set `A` of 1-morphisms of `Y` has
  a left adjoint and a right adjoint in `A`.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Published2.HigherCat

open _root_.HigherCat

/-- The set `A` of 1-morphisms of a bisimplicial space `Y` is **closed under adjoints** when every
member of `A` has a left adjoint and a right adjoint which belong to `A`.  The first direction of
`Y` composes 1-morphisms and the second one 2-morphisms, and adjoints are those of the homotopy
2-category.

See more: lurie-classification-tft-cobordism-hypothesis p.93
Convention: a condition on a set of 1-morphisms; a subcategory is such a set with the composites. -/
def IsAdjointClosed (Y : SimplicialObject (SimplicialObject SSet.{u}))
    (A : Set (((Y _⦋1⦌) _⦋0⦌) _⦋0⦌)) : Prop :=
  ∀ f ∈ A, (∃ l ∈ A, AdmitsAdjoints.IsAdjointPair Y l f) ∧
    ∃ r ∈ A, AdmitsAdjoints.IsAdjointPair Y f r

end Published2.HigherCat

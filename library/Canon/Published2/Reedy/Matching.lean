/-
Matching objects and matching maps of diagrams on a Reedy category.
-/
import Canon.AlgebraicTopology.Reedy.Latching

/-!
# Matching maps

A diagram `X` on a Reedy category has a matching object at every object `i`: the limit of `X` over
the maps out of `i` that lower the degree.  For a simplicial object it consists of the boundaries of
simplices, that is of the families that look like the faces of a simplex.

## Main definitions

* `Published2.Reedy.matchingObject r X i`: the matching object `M_i X`.
* `Published2.Reedy.matchingMap r X i`: the matching map `X_i ⟶ M_i X`.
-/

open CategoryTheory Limits HomotopicalAlgebra

noncomputable section

namespace Published2.Reedy

variable {C : Type*} [Category C] {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative]
  [W₂.IsMultiplicative] {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
  (r : ReedyStructure W₁ W₂ α) {D : Type*} [Category D] (X : C ⥤ D) (i : C)
  [HasLimit (r.matchingForget i ⋙ X)]

/-- The **matching object** `M_i X` of a diagram `X` on a Reedy category at the object `i`: the
limit of `X` over the matching category of `i`.  The objects of the matching category are the
degree-lowering maps `i ⟶ j` other than the identity of `i`, and `X` takes the value `X_j` there.

See more: lurie-htt p.854
See more: dugger-hocolim-primer p.57
Convention: a Reedy category is a category with Mathlib's `ReedyStructure W₁ W₂ α`; `W₁` is the class of its maps that lower the degree. -/
def matchingObject : D :=
  limit (r.matchingForget i ⋙ X)

/-- The **matching map** `X_i ⟶ M_i X` of a diagram `X` on a Reedy category at the object `i`: its
component at a degree-lowering map `i ⟶ j` is the action `X_i ⟶ X_j` of this map.

See more: lurie-htt p.854
See more: dugger-hocolim-primer p.57
Convention: a Reedy category is a category with Mathlib's `ReedyStructure W₁ W₂ α`; `W₁` is the class of its maps that lower the degree. -/
def matchingMap : X.obj i ⟶ matchingObject r X i :=
  r.matchingMap X i

end Published2.Reedy

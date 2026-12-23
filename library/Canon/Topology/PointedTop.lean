/-
The category of based topological spaces, as spaces with a chosen point.
-/
import Canon.Topology.Homotopy.Basic

/-!
# Based topological spaces

A based space is a topological space with a chosen point, and a based map is a continuous map
which sends the chosen point to the chosen point.  The category that they form is equivalent to
the category `PointedTopCat` of spaces under the one-point space; the equivalence is in
`Canon.Topology.PointedTop.Equivalence`.

## Main definitions

* `PointedTop`: based spaces, with their category.
-/

universe u

open CategoryTheory

noncomputable section

/-- A based topological space: a topological space `carrier` with a point `base` of it, the base
point.  A morphism of based spaces is a continuous map which sends the base point to the base
point, and morphisms compose as maps do.

See more: standard textbooks -/
structure PointedTop where
  /-- The underlying set. -/
  carrier : Type u
  [str : TopologicalSpace carrier]
  /-- The base point. -/
  base : carrier

namespace PointedTop

instance : CoeSort PointedTop.{u} (Type u) := ⟨carrier⟩

instance instTopologicalSpaceCarrier (X : PointedTop.{u}) : TopologicalSpace X := X.str

instance : Category PointedTop.{u} where
  Hom X Y := {f : C(X, Y) // f X.base = Y.base}
  id X := ⟨ContinuousMap.id X, rfl⟩
  comp f g := ⟨g.1.comp f.1, by rw [ContinuousMap.comp_apply, f.2, g.2]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

end PointedTop

end

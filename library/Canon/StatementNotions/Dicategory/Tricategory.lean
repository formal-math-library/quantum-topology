/-
The tricategory of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.UnitSystem
import Canon.StatementNotions.Dicategory.Tricategory.Associator
import Canon.StatementNotions.Dicategory.Tricategory.TwoUnitors

/-!
# The tricategory of a dicategory object

A dicategory object has an associated tricategory. Its objects are the 0-cells, its 1-morphisms and
2-morphisms are the 1-cells and the 2-cells, and its 3-morphisms are the morphisms of 2-cells over
identities.

## Main definitions

* `FieldTheoryResults.Dicategory.tricategory`: the tricategory.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults

namespace StatementNotions.HomBicategory

variable {K : ConcreteTwoCategory.{u, v}} (C : Dicategory K)

/-- The **tricategory of a dicategory object** `C`. Its objects are the 0-cells. The 1-cells and the
2-cells with given ends, and the morphisms of 2-cells over identities, are its 1-, 2- and
3-morphisms, composed as in `C`.

See more: bdh-conformal-nets-iv p.5 -/
def _root_.FieldTheoryResults.Dicategory.tricategory : AlgebraicTricategory.{v, u, u, u} where
  Obj := ZeroCell C
  Hom := HomBicategory C
  comp := composition C
  id := identity C
  associator := associator C
  leftUnitor := leftUnitor C
  rightUnitor := rightUnitor C
  pentagonator := (pentagonator C).app
  pentagonator_naturality := (pentagonator C).naturality
  middleUnit D F := ((twoUnitors C).middle D F).symm
  middleUnit_naturality f g := Commutes.symm ((twoUnitors C).middle_naturality f g)
  leftUnit D F := ((twoUnitors C).left D F).symm
  leftUnit_naturality f g := Commutes.symm ((twoUnitors C).left_naturality f g)
  rightUnit D F := ((twoUnitors C).right D F).symm
  rightUnit_naturality f g := Commutes.symm ((twoUnitors C).right_naturality f g)
  associahedron := associahedron C
  unitPrisms := unitPrisms

end StatementNotions.HomBicategory

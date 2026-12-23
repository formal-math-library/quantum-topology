/-
Objects of the ends of coloured tangles.
-/
import Canon.RibbonDiagram.Basic
import Canon.Published3.Tangle.ElementaryTangle

/-!
# Objects of the ends of coloured tangles

When the strands of a tangle are coloured by objects of a monoidal category with duals, every end of
the tangle stands for an object, and a row of ends for the tensor product of these objects.

## Main definitions

* `Published3.TangleEnd.toObject`: the object of an end.
* `Published3.endsObject`: the object of a row of ends.
-/

universe u v w

namespace Published3

open CategoryTheory MonoidalCategory

variable {I : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The object of an end, when the strands of colour `i` stand for the object `F i`: the object of
its colour if the strand runs upwards at this end, and the dual of this object if it runs downwards.

See more: bbc-spin-modular-categories p.12
Convention: the dual is Mathlib's right dual. -/
def TangleEnd.toObject (F : I → C) (a : TangleEnd I) : C :=
  RibbonDiagramB.signedObj (F a.1, a.2)

/-- The object of a row of ends: the tensor product of the objects of the ends, from left to right.
The empty row gives the unit object.

See more: geer-patureau-virelizier-traces-ideals p.11
Convention: the factors are bracketed to the right, and the unit object is the last factor. -/
def endsObject (F : I → C) : List (TangleEnd I) → C
  | [] => 𝟙_ C
  | a :: s => a.toObject F ⊗ endsObject F s

end Published3

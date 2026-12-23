/-
Isotopy of coloured ribbon graphs in the cube, constant at the free ends.
-/
import Canon.RibbonGraph.Deformation

/-!
# Isotopy of coloured ribbon graphs

An isotopy of ribbon graphs moves a coloured ribbon graph in the cube through coloured ribbon
graphs.  It is constant on the two faces that contain the free ends, and it preserves the splitting
into ribbons and coupons, the directions and the colours.

## Main definitions

* `Published2.RibbonIsotopy.IsSmoothIsotopy D D'`: one smooth isotopy leads from `D` to `D'`.
* `Published2.RibbonIsotopy.IsIsotopic D D'`: the ribbon graphs `D` and `D'` are isotopic.
-/

open CategoryTheory RibbonGraphB

namespace Published2.RibbonIsotopy

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C}

/-- A **smooth isotopy** leads from the coloured ribbon graph `D` to the coloured ribbon graph `D'`,
both in the cube and with the ends `A` on its bottom and `B` on its top: the core curves and the
framings of the ribbons and the squares of the coupons of `D` move smoothly during the time
`[0, 1]`, they form a coloured ribbon graph with the same ends at every time, and at the time `1`
they are those of `D'`.

See more: bbc-spin-modular-categories p.11
Convention: ribbons and coupons are numbered and parametrised, and the isotopy keeps the numbering; a ribbon may slide along the base of a coupon, but not past another one. -/
def IsSmoothIsotopy (D D' : Diagram A B) : Prop :=
  D.IsDeformationStep D'

/-- Two coloured ribbon graphs in the cube with the same ends are **isotopic**: finitely many smooth
isotopies, run forwards or backwards, lead from the one to the other, where ribbon graphs with the
same figure, which differ by the numbering and the parametrisation of ribbons, count as the same.

See more: bbc-spin-modular-categories p.11
See more: bbc-spin-modular-categories p.12 -/
def IsIsotopic (D D' : Diagram A B) : Prop :=
  Relation.EqvGen (fun E E' : Diagram A B ↦ E.figure = E'.figure ∨ IsSmoothIsotopy E E') D D'

end Published2.RibbonIsotopy

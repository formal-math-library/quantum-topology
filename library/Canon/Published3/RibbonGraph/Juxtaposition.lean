/-
The juxtaposition of coloured ribbon graphs over the square, after Cooke, Excision of skein
categories and factorisation homology, Remark 1.7.
-/
import Canon.RibbonGraph.Monoidal

/-!
# Juxtaposition of ribbon graphs

The category of coloured ribbon graphs over the square has a tensor product: two objects, which
are sets of framed, coloured and directed points of the square, are placed side by side in the two
halves of the square, the first one to the left, and so are two ribbon graphs.

The second coordinate `y` of the square runs to the right, for a viewer who stands on the side of
the positive first coordinate and sees the heights grow upwards.

## Main definitions

* `Published3.SquareRibbon.juxtapose A B`: the juxtaposition of two objects.
* `Published3.SquareRibbon.IsJuxtaposition F G H`: the ribbon graph `H` is the juxtaposition of
  the ribbon graphs `F` and `G`.
-/

open CategoryTheory

universe v u

namespace Published3.SquareRibbon

/-- The **juxtaposition** of two objects of the category of coloured ribbon graphs over the
square, which is their tensor product `A ⊗ B`.  The objects are finite sets of framed, coloured and
directed points of the square.  The points of `A` are moved into the left half `y < 1 / 2` by
`(x, y) ↦ (x, y / 2)` and those of `B` into the right half `y > 1 / 2` by
`(x, y) ↦ (x, (1 + y) / 2)`; colours and directions are kept, and the framing vectors are moved by
the derivatives of these maps.

See more: cooke-excision-skein-categories p.5
Convention: the surface `C × [0, 1]` is the square, `C = [0, 1]` being the first coordinate; of the two copies, retracted in the second coordinate `y`, the first goes to the half `y < 1 / 2`. -/
def juxtapose {C : Type u} (A B : RibbonGraphB.Boundary C) : RibbonGraphB.Boundary C :=
  A.tensor B

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The coloured ribbon graph `H` is a **juxtaposition** of the coloured ribbon graphs `F` and `G`
over the square, that is, their tensor product `F ⊗ G`: it is the union of `F`, squeezed into the
left half `y < 1 / 2` of the cube by `(x, y, t) ↦ (x, y / 2, t)`, and of `G`, squeezed into the
right half by `(x, y, t) ↦ (x, (1 + y) / 2, t)`.  The heights `t` are kept, and so are all colours,
directions and coupons.

See more: cooke-excision-skein-categories p.5
Convention: the surface is the square and the first factor goes to the half `y < 1 / 2`; the union is a relation between three graphs, since its ribbons and coupons may be numbered and parametrised in several ways. -/
def IsJuxtaposition {A B A' B' : RibbonGraphB.Boundary C} (F : RibbonGraphB.Diagram A B)
    (G : RibbonGraphB.Diagram A' B')
    (H : RibbonGraphB.Diagram (juxtapose A A') (juxtapose B B')) : Prop :=
  F.IsTensor G H

end Published3.SquareRibbon

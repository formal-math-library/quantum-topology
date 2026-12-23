/-
Coloured ribbon graphs without coupons as framed tangles.
-/
import Canon.RibbonGraph.Diagram
import Canon.Tangle.Category

/-!
# Ribbon graphs without coupons as framed tangles

A ribbon graph without coupons is a framed tangle: its components are the cores of the ribbons,
with the normals of the ribbons as framing. Ribbon diagrams are drawn in the cube `[0, 1]³` and are
looked at from the side of large first coordinate, framed tangles in a box `[0, w] × [-1, 1] × [0,
h]` that is looked at from the side of small second coordinate.

## Main definitions

* `Published2.RibbonTangle.IsTangleOf D T`: the framed tangle `T` is the ribbon diagram `D`.
* `Published2.RibbonTangle.IsTangleClass D f`: the morphism `f` of the category of framed tangles is
  the class of the ribbon diagram `D`.
-/

open CategoryTheory MonoidalCategory RibbonGraphB

universe v u

namespace Published2.RibbonTangle

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The coloured ribbon diagram `D` has no coupons and is, its colours forgotten, the **framed
tangle** `T`. The cube of `D` is turned and stretched so that it becomes the box of `T` and the
viewer sees the same picture. Then the components of `T` are the cores of the ribbons of `D`, with
their directions, and the framing vectors of `T` are normals of the ribbons on their front sides.

See more: costantino-le-stated-skein p.47
See more: bbc-spin-modular-categories p.12
Convention: the length of a framing vector and its part along the ribbon do not matter; the ribbons of `D` that have a free end must end on the central lines of the faces of the cube and face the viewer there, as the ends of framed tangles do. -/
def IsTangleOf (D : Diagram A B) {a c : ℕ} (T : FramedTangleB a c) : Prop :=
  let F := D.figure.map fun p => (T.width * p.2.1, 1 - 2 * p.1, T.height * p.2.2)
  F.2 = ∅ ∧ T.orientedCarrier = (fun z => (z.1, z.2.1)) '' F.1 ∧
    T.framing ⊆ (fun z => (z.1, z.2.2.1)) '' F.1

/-- The morphism `f` of the category of framed tangles, from the word of signs `v` to the word `w`,
is the **isotopy class of the ribbon diagram** `D` without coupons: the class of a framed tangle
that is `D` with its colours forgotten. Then `v` and `w` list the directions of the ribbons at the
bottom and at the top of `D`, from left to right.

See more: costantino-le-stated-skein p.47
Convention: signs are those of framed tangles, with `true` for a ribbon that runs downwards. -/
def IsTangleClass (D : Diagram A B) {v w : List Bool} (f : TangleB.FramedHom v w) : Prop :=
  ∃ (a c : ℕ) (T : FramedTangleB a c), f.IsClassOf T ∧ IsTangleOf D T

end Published2.RibbonTangle

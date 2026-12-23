/-
The value of a coloured ribbon graph in a ribbon category.
-/
import Canon.Published2.RibbonIsotopy
import Canon.RibbonDiagram.Figure
import Canon.TensorCat.RibbonStructure

/-!
# The Reshetikhin–Turaev value of a coloured ribbon graph

Let `C` be a ribbon category.  The functor of Reshetikhin and Turaev sends a `C`-coloured ribbon
graph in the cube to a morphism of `C`.  It is found by moving the ribbon graph until it is composed
of elementary pieces (strands, crossings, twists, cups, caps and coupons) whose values are known.

## Main definition

* `Published2.RibbonValue.IsValue r D f`: the morphism `f` is the value of the ribbon graph `D`.
-/

open CategoryTheory MonoidalCategory RibbonGraphB

namespace Published2.RibbonValue

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- The morphism `f` is the **value** `F(D)` of the `C`-coloured ribbon graph `D` in the cube under
the functor `F` of Reshetikhin and Turaev, for the ribbon category `C` with the ribbon structure
`r`. The free ends of `D` on the bottom and on the top of the cube are given by the sequences `X`
and `Y` of signed colours.

The ribbon graph `D` is isotopic to the drawing of an expression `T` in elementary ribbon graphs,
and `f` is the morphism that `T` stands for: composites stand for composites, ribbon graphs side by
side for tensor products, crossings for braidings, full twists for twists, cups and caps for the
duality morphisms, and a coupon for its colour.

See more: bbc-spin-modular-categories p.12
Convention: `D` may have coupons and annuli; the sequences `X` and `Y` are bracketed, and a dual is Mathlib's right dual. -/
def IsValue (r : TensorCat.RibbonStructure C) {X Y : FreeMonoidalCategory (C × Bool)}
    (D : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y))
    (f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y) : Prop :=
  ∃ (T : RibbonDiagramB C X Y)
    (E : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)),
    E.figure = T.figure ∧ RibbonIsotopy.IsIsotopic D E ∧ T.eval r.twist = f

end Published2.RibbonValue

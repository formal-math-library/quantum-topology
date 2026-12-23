/-
The closed graph made of two ribbon graphs in a handlebody, as a surgery presentation.
-/
import Canon.RibbonDiagram.Basic

/-!
# Pairing of two ribbon graphs in a handlebody

Discs `D_1, …, D_g` cut a handlebody `H` of genus `g` into a ball. A coloured ribbon graph in `H`
that crosses the discs transversally becomes a graph in the ball, where each strand that crosses a
disc has an end on both sides of it. Such a graph in `H` and one in the mirror image of `H`, with
the same ends on the boundary surface, form a closed graph in the double of `H`, a connected sum of
`g` copies of `S¹ × S²`. Surgery on an unlink in `S³` with `g` components of framing zero gives it,
and the `i`-th component runs round the strands of both graphs at `D_i`.

## Main definitions

* `Published2.HandlebodyPairing.encircled V X`: parallel strands with a loop round them.
* `Published2.HandlebodyPairing.passage V X Y`: the strands of both graphs at one disc, with the
  surgery circle round them.
* `Published2.HandlebodyPairing.pairing P l T T'`: the surgery presentation of the closed graph.
-/

namespace Published2.HandlebodyPairing

open CategoryTheory MonoidalCategory RibbonDiagramB FreeMonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Parallel strands with the colours of the row `X` and a loop with the colour `V` round all of
them, framed in the plane: a cup on the right of the strands makes the two sides of the loop, the
left side passes once round the strands, and a cap closes the loop.

See more: bcgp-non-semisimple-tqft p.45 -/
def encircled (V : C) (X : FreeMonoidalCategory (C × Bool)) : RibbonDiagramB C X X :=
  ((struct (ρ_ X).inv).comp ((RibbonDiagramB.id X).tensor (cup V))).comp
    (((struct (α_ X _ _).inv).comp
      ((((crossing X _).comp (crossing _ X)).tensor (RibbonDiagramB.id _)).comp
        (struct (α_ X _ _).hom))).comp
          (((RibbonDiagramB.id X).tensor (nestedCap (of (V, false)))).comp (struct (ρ_ X).hom)))

/-- The strands of two graphs at a disc of the handlebody. The row `X` followed by its dual row are
the ends of the strands of the first graph on the two sides of the disc; they are joined by nested
maxima. The row `Y` followed by its dual row are those of the second graph, joined by nested minima.
A loop with the colour `V` runs round all strands once, at the disc.

See more: bcgp-non-semisimple-tqft p.45 -/
def passage (V : C) (X Y : FreeMonoidalCategory (C × Bool)) :
    RibbonDiagramB C (X.tensor (dualRow X)) (Y.tensor (dualRow Y)) :=
  -- the minima of the second graph, on the right of the strands of the first one
  (((struct (ρ_ _).inv).comp
    ((RibbonDiagramB.id (X.tensor (dualRow X))).tensor (nestedCup Y))).comp
  -- the loop round the dual row of `X` and the row `Y` next to it
  (((struct ((α_ X (dualRow X) (Y ⊗ dualRow Y)).hom ≫ X ◁ (α_ (dualRow X) Y (dualRow Y)).inv)).comp
    ((RibbonDiagramB.id X).tensor
      ((encircled V ((dualRow X).tensor Y)).tensor (RibbonDiagramB.id (dualRow Y))))).comp
  (struct (X ◁ (α_ (dualRow X) Y (dualRow Y)).hom ≫
    (α_ X (dualRow X) (Y ⊗ dualRow Y)).inv)))).comp
  -- the maxima of the first graph
  (((((RibbonDiagramB.twist X).tensor (RibbonDiagramB.id (dualRow X))).comp
    ((crossing X (dualRow X)).comp (nestedCap X))).tensor
      (RibbonDiagramB.id (Y.tensor (dualRow Y)))).comp (struct (λ_ _).hom))

/-- The ends of a graph in a handlebody that is cut open along discs: for each disc the strands that
cross it and the dual row, and then the ends `P` on the boundary surface. -/
def ends (P : FreeMonoidalCategory (C × Bool)) :
    List (FreeMonoidalCategory (C × Bool)) → FreeMonoidalCategory (C × Bool)
  | [] => P
  | X :: l => (X.tensor (dualRow X)).tensor (ends P l)

/-- The passages at all discs next to each other, and parallel strands at the ends `P` on the
boundary surface. A disc is given by the colour of its circle and the strands of both graphs. -/
def passages (P : FreeMonoidalCategory (C × Bool)) :
    (l : List (C × FreeMonoidalCategory (C × Bool) × FreeMonoidalCategory (C × Bool))) →
      RibbonDiagramB C (ends P (l.map fun D => D.2.1)) (ends P (l.map fun D => D.2.2))
  | [] => RibbonDiagramB.id P
  | (V, X, Y) :: l => (passage V X Y).tensor (passages P l)

/-- The surgery presentation of the closed graph that is made of a graph `T` in a handlebody and a
graph `T'` in its mirror image: the diagram `T`, then at each disc the strands of both graphs with a
circle round them, and then the diagram `T'`. The list `l` has an entry `(V, X, Y)` for each disc,
with the colour `V` of the circle and the strands `X` of `T` and `Y` of `T'` that cross the disc.
The row `P` has the common ends of the graphs on the boundary surface.

Convention: a graph in a handlebody is given by the diagram in a ball that is left after cutting along discs; the circles have framing zero and one colour each, and an invariant of the surgered manifold is a sum over these colours.

See more: bcgp-non-semisimple-tqft p.45 -/
def pairing (P : FreeMonoidalCategory (C × Bool))
    (l : List (C × FreeMonoidalCategory (C × Bool) × FreeMonoidalCategory (C × Bool)))
    (T : RibbonDiagramB C unit (ends P (l.map fun D => D.2.1)))
    (T' : RibbonDiagramB C (ends P (l.map fun D => D.2.2)) unit) : RibbonDiagramB C unit unit :=
  T.comp ((passages P l).comp T')

end Published2.HandlebodyPairing

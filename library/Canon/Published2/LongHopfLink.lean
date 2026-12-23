/-
The long Hopf link as a diagram of a coloured ribbon graph.
-/
import Canon.RibbonDiagram.BraidClosure

/-!
# The long Hopf link

The long (or open) Hopf link has two components: a vertical strand, and a circle that goes once
around it.  Its value in a ribbon category, a scalar when the strand is coloured by a simple object,
enters the definition of modified dimensions.

## Main definition

* `Published2.LongHopfLink.diagram V W`: the long Hopf link with the strand coloured `V` and the
  circle coloured `W`.
-/

universe v u

open CategoryTheory

namespace Published2.LongHopfLink

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The **long Hopf link** `H(V, W)` as a diagram in elementary ribbon graphs: a strand coloured `V`
that runs upwards, and a circle coloured `W` around it.  A strand coloured `W` on the right of the
first strand crosses it twice, by positive crossings, and its two ends are joined by an arc that
runs on the right.

See more: costantino-geer-patureau-surgery-non-semisimple p.24
Convention: the strand and the circle are directed so that their linking number is `1`; both have the framing of the plane. -/
def diagram (V W : C) : RibbonDiagramB C (FreeMonoidalCategory.of (V, true))
    (FreeMonoidalCategory.of (V, true)) :=
  RibbonDiagramB.closeLast W
    ((RibbonDiagramB.crossing (FreeMonoidalCategory.of (V, true))
        (FreeMonoidalCategory.of (W, true))).comp
      (RibbonDiagramB.crossing (FreeMonoidalCategory.of (W, true))
        (FreeMonoidalCategory.of (V, true))))

end Published2.LongHopfLink

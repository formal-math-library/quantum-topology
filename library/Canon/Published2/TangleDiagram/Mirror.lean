/-
The mirror image of a tangle diagram.
-/
import Canon.Tangle.PlanarDiagram

/-!
# The mirror image of a tangle diagram

## Main definition

* `Published2.TangleDiagram.mirror T`: the tangle diagram `T` with all crossings reversed.
-/

namespace Published2.TangleDiagram

/-- The mirror image of a tangle diagram `T`: every crossing of `T` is reversed, that is, the strand
that was in front is then behind.

See more: tuzun-sikora-jones-unknot p.4
Convention: the tangle may have any number of ends on the bottom and on the top line; the source has two on each. -/
def mirror {a b : ℕ} (T : TangleB.PD a b) : TangleB.PD a b :=
  { T with oddOver := fun c => !T.oddOver c }

end Published2.TangleDiagram

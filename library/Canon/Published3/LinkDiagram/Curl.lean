/-
Crossings of a link diagram that are curls.
-/
import Canon.Diagram.Basic

/-!
# Curls

A strand of a link diagram with a small loop in it has a curl, or kink.  The crossing of the loop
can be removed by the first Reidemeister move.

## Main definition

* `Published3.LinkDiagram.IsCurl D c`: the crossing `c` of the diagram `D` is a curl.
-/

namespace Published3.LinkDiagram

open Diagram

/-- The crossing `c` of the link diagram `D` is a **curl**, or kink: an arc of the diagram leaves
`c` and comes back to `c` next to where it left, so that it forms a loop without further crossings.

See more: cdm-vassiliev-book p.21
See more: cdm-vassiliev-book p.21
See more: cdm-vassiliev-book p.33
See more: przytycki-skein-modules-handbook p.29
Convention: the code does not record where its pieces lie, so another piece of the diagram may be drawn inside the loop. -/
def IsCurl (D : PD) (c : D.Crossing) : Prop :=
  ∃ i, D.edge (c, i) = (c, i + 1)

instance (D : PD) : DecidablePred (IsCurl D) := fun c =>
  inferInstanceAs (Decidable (∃ i, D.edge (c, i) = (c, i + 1)))

end Published3.LinkDiagram

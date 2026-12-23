import Canon.Jacobi.MixedDiagram
import Canon.Published2.JacobiDiagram.Strut

/-!
# Relabelling the legs of a Jacobi diagram, and labelled struts

The legs of a Jacobi diagram carry labels, the variables. A map of labels changes the labels of all
legs. The simplest labelled diagrams are the disjoint unions of struts.

## Main definitions

* `Published2.LegLabels.relabel u D`: every label `y` on a leg of `D` is replaced by `u y`.
* `Published2.LegLabels.struts n x y`: the disjoint union of `n` struts from `x` to `y`.
-/

namespace Published2.LegLabels

open Jacobi

variable {I C Y Y' V L : Type*}

/-- The **relabelling** `D / (y → u y)` of the legs of a Jacobi diagram `D` along a map `u` of
labels: the graph and its ends on the skeleton stay, and a leg with the label `y` gets the label
`u y`.

See more: bgrt-aarhus-integral-rational p.12
Convention: on a diagram with any skeleton, and for all labels at once; different labels may become equal. -/
def relabel (u : Y → Y') (D : MixedDiagram I C Y V L) : MixedDiagram I C Y' V L where
  toOpenDiagram := D.toOpenDiagram
  place l := Sum.map id u (D.place l)
  alongInterval := D.alongInterval
  alongCircle := D.alongCircle
  nodup_alongInterval := D.nodup_alongInterval
  nodup_alongCircle := D.nodup_alongCircle
  mem_alongInterval_iff i l := by
    rw [D.mem_alongInterval_iff]
    rcases D.place l with s | y <;> simp
  mem_alongCircle_iff c l := by
    rw [D.mem_alongCircle_iff]
    rcases D.place l with s | y <;> simp

/-- The **disjoint union of `n` struts** from `x` to `y`: `n` edges, each with one leg labelled `x`
and one leg labelled `y`, and no skeleton.

See more: bgrt-aarhus-integral-rational p.13
Convention: the legs of the strut `i` are `(i, 0)`, with the label `x`, and `(i, 1)`, with the label `y`. -/
def struts (n : ℕ) (x y : Y) : MixedDiagram Empty Empty Y Empty (Fin n × Fin 2) where
  toDiagram := JacobiDiagram.struts (Fin n)
  linked_leg v := v.elim
  place l := Sum.inr (if l.2 = 0 then x else y)
  alongInterval := Empty.elim
  alongCircle := Empty.elim
  nodup_alongInterval i := i.elim
  nodup_alongCircle c := c.elim
  mem_alongInterval_iff i := i.elim
  mem_alongCircle_iff c := c.elim

end Published2.LegLabels

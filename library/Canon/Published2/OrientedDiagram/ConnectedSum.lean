/-
The connected sum of two oriented link diagrams along an arc of each.
-/
import Canon.Lemmas.Diagram.ConnectSum

/-!
# The connected sum of oriented link diagrams

Two oriented link diagrams are placed side by side, a small piece is removed from an arc of each,
and the loose ends are joined by two arcs without crossings, so that the directions fit together.

## Main definitions

* `Published2.OrientedDiagram.connectedSum X Y a b`: the connected sum of the oriented diagrams `X`
  and `Y` along the arcs that leave a crossing at `a` and at `b`.
-/

namespace Published2.OrientedDiagram

open Diagram

/-- The **connected sum** `X # Y`, or knot sum, of two oriented link diagrams at a point of each.
The points lie on the arc on which the strand leaves a crossing of `X` at the dart `a`, and on that
on which it leaves a crossing of `Y` at `b`. The diagram consists of both, side by side, with these
two arcs replaced by an arc from `a` to the end of the other arc and an arc from `b` to the end of
the first; the directions are kept.

See more: boden-karimi-classical-results-alternating p.16
See more: purcell-hyperbolic-knot-theory p.17
See more: purcell-hyperbolic-knot-theory p.18
Convention: a diagram is given by its code, so the crossings of `X` are numbered first; the points are on arcs between crossings, since a sum with a circle without crossings only removes that circle. -/
def connectedSum (X Y : Σ D : PD, D.Orientation) (a : {a : X.1.Dart // X.2.out a = true})
    (b : {b : Y.1.Dart // Y.2.out b = true}) : Σ D : PD, D.Orientation :=
  ⟨X.1.connectSum a Y.1 b, X.2.connectSum Y.2 (a.2.trans b.2.symm)⟩

end Published2.OrientedDiagram

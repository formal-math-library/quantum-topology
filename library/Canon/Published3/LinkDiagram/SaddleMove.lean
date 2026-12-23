/-
Saddle moves between oriented link diagrams.
-/
import Canon.Diagram.Reidemeister
import Canon.Diagram.Resolve

/-!
# Saddle moves of link diagrams

A surface in `ℝ³ × [0, 1]` is seen as a movie of link diagrams.  When the surface passes a saddle
point, two arcs of the diagram that run along one region are cut and their four ends are joined in
the other way, as if a band had been laid across the region and the arcs had been led along its
edges.  Two components may merge in this way, or one component may split into two.

A small disc that contains the two arcs and nothing else of the diagram can be filled with a single
crossing instead.  The two diagrams of the move are then the two smoothings of this crossing, and
this is how the move is recorded for the codes `Diagram.PD`.

## Main definition

* `Published3.LinkDiagram.IsSaddleMove X Y`: the oriented diagrams `X` and `Y` differ by a saddle
  move.
-/

open Diagram

namespace Published3.LinkDiagram

/-- The oriented link diagrams `X` and `Y` differ by a **saddle move**, also called a fusion move or
a band move.  They are the same outside a small disc that contains no crossing.  In the disc each of
them consists of two arcs, and the arcs of `Y` join the four end points in the other way than those
of `X`.  All strands keep their directions outside the disc.

The disc is recorded by a crossing `c` of a third code `Q`, which is put in place of the arcs: the
diagram `X` is `Q` with `c` replaced by its `0`-smoothing, and `Y` is `Q` with `c` replaced by its
`1`-smoothing, both up to a relabelling. The function `dir` directs the strands outside the disc; it
tells for every dart whether the strand leaves its crossing there, in `X` and in `Y` alike.

See more: khovanov-rozansky-matrix-factorizations-i p.98
See more: standard textbooks
Convention: diagrams are given by their codes, up to isotopy of the sphere; a code does not place its components without crossings, so the directions of these are not compared, as in `Diagram.PD.Presents`. -/
def IsSaddleMove (X Y : Σ D : PD, D.Orientation) : Prop :=
  ∃ (Q : PD) (c : Q.Crossing) (dir : Q.Dart → Bool),
    PD.IsoCarrying (Q.resolve c false) X.1 (fun d => dir (Q.resolveDart c false d)) X.2.out ∧
      PD.IsoCarrying (Q.resolve c true) Y.1 (fun d => dir (Q.resolveDart c true d)) Y.2.out

end Published3.LinkDiagram

/-
Smoothing one crossing of a virtual tangle diagram.
-/
import Canon.BarNatan.PlanarSmoothing
import Canon.Diagram.Reidemeister
import Canon.Published3.VirtualTangle.Diagram

/-!
# Smoothing a crossing of a virtual tangle diagram

A crossing of a tangle diagram has two smoothings: the crossing is cut out, and the four strands
that ended there are joined in pairs in one of the two ways in which they do not cross.  The
Kauffman bracket and Khovanov's cube of resolutions are built from them.

## Main definitions

* `Published3.VirtualTangleDiagram.IsSmoothing D c b D'`: the diagram `D'` is the diagram `D` with
  the crossing `c` smoothed.
-/

namespace Published3.VirtualTangleDiagram

variable {k : ℕ} (D : VirtualTangleDiagram k) (c : Fin D.numCrossings) (b : Bool)

/-- The dart `i` of the crossing `c`, among the ends of the arcs of `D`. -/
def dart (i : Fin 4) : BarNatan.ArcEnd (Fin D.numCrossings) (fun _ => 4) k :=
  .inr ⟨c, i⟩

/-- The dart that the smoothing `b` of the crossing `c` joins to the dart `i`. -/
def smoothed (i : Fin 4) : BarNatan.ArcEnd (Fin D.numCrossings) (fun _ => 4) k :=
  D.dart c ((BarNatan.crossingSmoothing (D.oddOver c) b).pair i)

/-- The arcs of `D` after the first arc of the smoothing of `c`, the one at the dart `0`, has been
put in: the two arcs of `D` that ended at its ends have become one arc. -/
def firstJoin : BarNatan.ArcEnd (Fin D.numCrossings) (fun _ => 4) k →
    BarNatan.ArcEnd (Fin D.numCrossings) (fun _ => 4) k :=
  Diagram.detach D.arcs.pair (D.dart c 0) (D.smoothed c b 0)

/-- The arcs of `D` after both arcs of the smoothing of `c` have been put in. -/
def secondJoin : BarNatan.ArcEnd (Fin D.numCrossings) (fun _ => 4) k →
    BarNatan.ArcEnd (Fin D.numCrossings) (fun _ => 4) k :=
  Diagram.detach (D.firstJoin c b) (D.dart c 2) (D.smoothed c b 2)

/-- The number of closed curves without crossings that appear when `c` is smoothed: an arc of the
smoothing closes up when its two ends are already the ends of one arc. -/
def newCircles : ℕ :=
  (if D.arcs.pair (D.dart c 0) = D.smoothed c b 0 then 1 else 0) +
    if D.firstJoin c b (D.dart c 2) = D.smoothed c b 2 then 1 else 0

/-- The diagram `D'` is obtained from `D` by **smoothing the crossing** `c`: the crossing is
replaced by the two arcs of its `0`-smoothing, also called `A`-smoothing, for `b = false`, and by
those of its `1`-smoothing, or `B`-smoothing, for `b = true`.  The other crossings stay as they
are, up to their numbers.  Each of the two arcs joins two arcs of `D` to one arc, or it closes an
arc of `D` up to a circle, and these circles are counted among the closed curves of `D'`.

See more: bar-natan-khovanov-2002 p.3
See more: ohtsuki-problems-invariants p.8
Convention: the diagram may be virtual; the crossings of `D'` may be numbered in any way, and their darts have the numbers that they have in `D`. -/
def IsSmoothing (D' : VirtualTangleDiagram k) : Prop :=
  D'.arcs.loops = D.arcs.loops + D.newCircles c b ∧
    ∃ e : Fin D'.numCrossings ≃ {i // i ≠ c},
      (∀ x, Sum.map id (fun y => ⟨e y.1, y.2⟩) (D'.arcs.pair x) =
        D.secondJoin c b (Sum.map id (fun y => ⟨e y.1, y.2⟩) x)) ∧
      ∀ i, D'.oddOver i = D.oddOver (e i)

end Published3.VirtualTangleDiagram

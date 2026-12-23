/-
Turning a virtual tangle diagram over.
-/
import Canon.Published3.VirtualTangle.Diagram

/-!
# Turning a tangle diagram over

A tangle with four ends can be turned in space by a half turn about the horizontal axis of its disc,
as in a flype or in a mutation.  Its diagram is then seen from behind: the picture is reflected in
the axis, and at every crossing the strand in front comes to lie behind.

## Main definition

* `Published3.VirtualTangleDiagram.turnOver D`: the diagram `D` turned over.
-/

open BarNatan

namespace Published3.VirtualTangleDiagram

/-- The marked points of a tangle diagram with `n` crossings and `k` ends, counted backwards on
every circle: the last point of a circle comes first. -/
def backwards {n k : ℕ} (x : ArcEnd (Fin n) (fun _ => 4) k) : ArcEnd (Fin n) (fun _ => 4) k :=
  Sum.map Fin.rev (Sigma.map id fun _ => Fin.rev) x

/-- Counting backwards twice is counting forwards. -/
theorem backwards_backwards {n k : ℕ} (x : ArcEnd (Fin n) (fun _ => 4) k) :
    backwards (backwards x) = x := by
  rcases x with q | ⟨c, p⟩ <;> simp [backwards, Sigma.map]

/-- The arcs of a tangle diagram with the marked points counted backwards on every circle. -/
def reverseArcs {n k : ℕ} (A : ArcDiagram (Fin n) (fun _ => 4) k) :
    ArcDiagram (Fin n) (fun _ => 4) k where
  pair x := backwards (A.pair (backwards x))
  pair_pair x := by rw [backwards_backwards, A.pair_pair, backwards_backwards]
  pair_ne x h := A.pair_ne (backwards x) (by rw [← backwards_backwards (A.pair _), h])
  loops := A.loops

/-- The tangle diagram `D` **turned over**: the disc is turned in space by a half turn about its
axis through the base point, the place on the boundary where the numbering of the ends starts.  If
`D` has four ends, at the corners of a square, and the base point is the middle of the left or of
the right side, this is the half turn about the horizontal axis.

After the turn the disc is seen from behind, so the points on every circle follow each other in the
opposite order.  The ends `i` and `k - 1 - i` change places, and so do the darts `0` and `3` and the
darts `1` and `2` of every crossing.  The over strand comes to lie behind, so the strand that now
runs through the darts `1` and `3` is over exactly when the strand through `1` and `3` was over
before.

See more: wehrli-mutation-invariance-khovanov p.2
See more: purcell-hyperbolic-knot-theory p.22
Convention: any number of ends; for the four ends of the source, counted from the positive `x`-axis, this is the rotation about the `x`-axis. -/
def turnOver {k : ℕ} (D : VirtualTangleDiagram k) : VirtualTangleDiagram k where
  numCrossings := D.numCrossings
  arcs := reverseArcs D.arcs
  oddOver := D.oddOver

end Published3.VirtualTangleDiagram

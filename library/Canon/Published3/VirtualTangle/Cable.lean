/-
Parallels of virtual tangle diagrams.
-/
import Canon.Khovanov.ColouredTangle.CableArcs
import Canon.Khovanov.ColouredTangle.GridArcs
import Canon.Published3.VirtualTangle.Wire

/-!
# Parallels of virtual tangle diagrams

In the `N`-parallel of a tangle diagram every strand is replaced by `N` parallel copies of itself,
drawn side by side, and every crossing by a square grid of `N * N` crossings with the same strand on
top.

## Main definitions

* `Published3.VirtualTangleDiagram.crossingGrid`: the grid that replaces a crossing.
* `Published3.VirtualTangleDiagram.cable`: the `N`-parallel of a diagram.
-/

namespace Published3

namespace VirtualTangleDiagram

open BarNatan

variable {k : ℕ}

/-- Two bands of `N` parallel strands that cross in a square grid of `N * N` crossings.  The
crossing in the column `a` and the row `b` has the number `a * N + b`. -/
def crossingGrid (N : ℕ) (oddOver : Bool) : VirtualTangleDiagram (4 * N) where
  numCrossings := N * N
  arcs := (gridArcs N).reindex (toLex.symm.trans finProdFinEquiv)
  oddOver _ := oddOver

/-- **The `N`-parallel**, or `N`-cable, of a virtual tangle diagram.  Every strand is replaced by
`N` parallel copies of itself, drawn side by side in the plane of the diagram: every arc becomes a
band of `N` parallel arcs and every crossing a square grid of `N * N` crossings, with the same
strand on top. The end number `q` becomes the ends `q * N`, …, `q * N + N - 1`, counterclockwise
like the ends of the diagram.

See more: futer-kalfagianni-purcell-slopes p.4
See more: bpw-quantum-link-homology p.83
See more: cdm-vassiliev-book p.273 -/
def cable (D : VirtualTangleDiagram k) (N : ℕ) : VirtualTangleDiagram (k * N) :=
  wire (D.arcs.cable N fun _ => rfl) fun c => crossingGrid N (D.oddOver c)

end VirtualTangleDiagram

end Published3

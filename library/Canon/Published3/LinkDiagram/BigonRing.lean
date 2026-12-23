/-
Link diagrams in which all regions of one colour are bigons.
-/
import Canon.Diagram.CheckerboardColouring
import Canon.Diagram.Reduced

/-!
# Rings of bigons

The standard diagram of a `(2, q)` torus link is a closed chain of twisted bigons, with one region
inside of the chain and one outside.  In a checkerboard colouring the bigons have one colour and the
other two regions have the other colour.  Among the prime alternating diagrams these are the ones
whose link is not hyperbolic.

## Main definitions

* `Published3.LinkDiagram.IsBigonRing D`: the diagram `D` is a ring of bigons.
-/

namespace Published3.LinkDiagram

open Diagram

/-- The link diagram `D` is a **ring of bigons**: it is connected and has crossings, and in a
checkerboard colouring of its regions every black region is a bigon, which has exactly two corners
at the crossings.  If `D` is alternating, it is the standard diagram of a `(2, q)` torus link, a
closed chain of bigons and two further regions.

See more: purcell-hyperbolic-knot-theory p.269
Convention: either colour may be called black; the regions are read off the code as the walks `Diagram.PD.nextCorner` from corner to corner; the diagram need not be alternating. -/
def IsBigonRing (D : PD) : Prop :=
  D.IsConnected ∧ 0 < D.numCrossings ∧ ∃ χ : D.Dart → Bool, D.IsCheckerboardColouring χ ∧
    ∀ d, χ d = true → D.nextCorner d ≠ d ∧ D.nextCorner (D.nextCorner d) = d

end Published3.LinkDiagram

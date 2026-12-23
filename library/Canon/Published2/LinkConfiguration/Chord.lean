/-
The Jacobi diagrams with one chord.
-/
import Canon.Lemmas.Jacobi.StrandChordDiagrams

/-!
# The diagrams with one chord on a link

The Jacobi diagrams of degree one on a link have one chord, which joins two different components or
has both ends on the same component.

## Main definitions

* `Published2.LinkConfiguration.chord i j`: the chord between the components `i` and `j`.
-/

open Jacobi

namespace Published2.LinkConfiguration

/-- The Jacobi diagram of degree one that consists of a **chord between the components `i` and
`j`** of a link.  For `i = j` it is the diagram `θ_i`: both ends of the chord are on the component
`i`, and they are next to each other.

See more: poirier-configuration-space-integral p.4 -/
def chord {S : Type} [DecidableEq S] (i j : S) : TangleDiagram S :=
  SmallDiagram.strandChord i j

end Published2.LinkConfiguration

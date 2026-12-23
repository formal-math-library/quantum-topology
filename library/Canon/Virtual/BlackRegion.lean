/-
The black regions and corners of a checkerboard coloured virtual link diagram.
-/
import Canon.Virtual.LinkDiagram
import Mathlib.GroupTheory.Perm.Support

/-!
# Black regions and black corners

The regions on the surface of a virtual link diagram are bounded by the walks of
`Virtual.LinkDiagram.nextCorner`; a colouring picks the black ones, and at each classical
crossing two black corners.

## Main definitions

* `Virtual.LinkDiagram.BlackRegion`: the black regions.
* `Virtual.LinkDiagram.BlackCorner`: the black corners at the classical crossings.
-/

namespace Virtual.LinkDiagram

variable {D : LinkDiagram} {χ : D.code.Dart → Bool}

/-- The black sides of arcs. -/
abbrev BlackDart (D : LinkDiagram) (χ : D.code.Dart → Bool) : Type :=
  {d : D.code.Dart // χ d = true}

/-- The walk around the black regions. -/
def blackWalk (hχ : D.IsCheckerboardColouring χ) : Equiv.Perm (D.BlackDart χ) :=
  D.nextCorner.subtypePerm fun d => iff_of_eq (congrArg (· = true) (hχ.1 d))

/-- The black regions: the boundary circles passing a crossing, as cycles of the walk, and one
disc for each component that meets no crossing.

See more: standard textbooks
Convention: only boundary circles that pass no double point at all are recorded through the loops; a curve with virtual crossings only is a cycle of the walk. -/
def BlackRegion (hχ : D.IsCheckerboardColouring χ) : Type :=
  Quotient (Equiv.Perm.SameCycle.setoid (blackWalk hχ)) ⊕ Fin D.code.loops

instance instFiniteBlackRegion (hχ : D.IsCheckerboardColouring χ) : Finite (BlackRegion hχ) :=
  inferInstanceAs (Finite (_ ⊕ Fin D.code.loops))

/-- The black corners at the classical crossings, each named by the dart that follows it
counterclockwise at its crossing; they are the half-edges of the ribbon graph.

See more: standard textbooks
Convention: the corner between `(c, i - 1)` and `(c, i)` is named by the dart `(c, i)`. -/
def BlackCorner (D : LinkDiagram) (χ : D.code.Dart → Bool) : Type :=
  {d : D.code.Dart // D.isVirtual d.1 = false ∧ χ d = true}

instance instFintypeBlackCorner (D : LinkDiagram) (χ : D.code.Dart → Bool) :
    Fintype (D.BlackCorner χ) :=
  inferInstanceAs (Fintype {_d : D.code.Dart // _})

instance instFiniteBlackCorner (D : LinkDiagram) (χ : D.code.Dart → Bool) :
    Finite (D.BlackCorner χ) :=
  Finite.of_fintype _

instance instDecidableEqBlackCorner (D : LinkDiagram) (χ : D.code.Dart → Bool) :
    DecidableEq (D.BlackCorner χ) :=
  inferInstanceAs (DecidableEq {_d : D.code.Dart // _})

end Virtual.LinkDiagram

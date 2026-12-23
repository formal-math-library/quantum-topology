/-
The homotopy class of a path, as a set of paths.
-/
import Mathlib.Topology.Homotopy.Path

/-!
# The homotopy class of a path

Two paths from `x` to `y` in a topological space are path homotopic when one can be deformed
into the other through paths from `x` to `y`; this is an equivalence relation on the paths from
`x` to `y`.  The homotopy class `[f]` of a path `f` is its equivalence class: the set of the
paths with the end points of `f` that are path homotopic to `f`.

Mathlib has the relation as `Path.Homotopic` and the set of classes as the quotient
`Path.Homotopic.Quotient x y`.  The tests of the companion file identify the class defined here
with the fibre of the quotient map over the class of `f`.

## Main definitions

* `Path.homotopyClass f`: the homotopy class of the path `f`, a set of paths.
-/

namespace Path

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- The homotopy class `[f]` of a path `f` from `x` to `y` in a topological space: the set of
all paths `g` from `x` to `y` that are path homotopic to `f`, that is, homotopic to `f` through
paths from `x` to `y`, with both end points fixed.  It is the equivalence class of `f` for the
relation of path homotopy.

See more: standard textbooks -/
def homotopyClass (f : Path x y) : Set (Path x y) :=
  {g | f.Homotopic g}

end Path

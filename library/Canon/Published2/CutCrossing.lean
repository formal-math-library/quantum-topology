/-
The signed number of crossings of a path with a two-sided hypersurface.
-/
import Canon.Published2.CollapseMap
import Canon.Published2.Winding.Basic
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Crossings of a path with a hypersurface

A path crosses a two-sided hypersurface, for example a two-sided curve on a surface, in the positive
or in the negative direction.  The crossings are counted with the help of the map to the circle that
is dual to the hypersurface.  Its principal argument is continuous off the hypersurface and jumps by
a full turn across it.

## Main definition

* `Published2.CutCrossing.crossing B hB γ`: the signed number of crossings of the path `γ` with the
  hypersurface with the bicollar `B`.
-/

open Real

namespace Published2.CutCrossing

variable {F M : Type*} [TopologicalSpace F] [TopologicalSpace M] {f : C(F, M)}

/-- The *signed number of crossings* of the path `γ` with a hypersurface of `M` that has a bicollar
`B`, their algebraic intersection number.  A crossing from the side where the collar parameter is
negative to the side where it is positive counts `1`, a crossing in the other direction `-1`.

The number is read from the map to the circle that is dual to the hypersurface and has the value
`-1` exactly on it.  Follow the argument of this map continuously along the path, from the principal
argument at the start on.  At the end it lies in the interval from `2πn - π` to `2πn + π` for one
integer `n`, the number of crossings.

Original citation: Guillemin, Pollack, Differential Topology.
See more: Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, Section 1.6.3
Convention: an end point on the hypersurface counts as lying on its negative side; the dual map is assumed to be continuous, as it is for a compact hypersurface in a Hausdorff space. -/
noncomputable def crossing (B : f.Bicollar) (hB : Continuous (CollapseMap.dual B)) {x y : M}
    (γ : Path x y) : ℤ :=
  toIocDiv two_pi_pos (-π)
    (Complex.arg (CollapseMap.dual B x) + Winding.angleChange (γ.map hB))

end Published2.CutCrossing

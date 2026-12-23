/-
The disc over an arc in a thickened surface, and its boundary link.
-/
import Mathlib.Topology.Path

/-!
# The disc over an arc and its boundary link

An arc `α` in a surface `Σ` has a disc `D_α = α × [-1, 1]` over it in the thickened surface
`Σ × [-1, 1]`.  The boundary of this disc, the link `Φ_α`, consists of the two copies of the arc
at the heights `-1` and `1` and of the two vertical segments over the end points of the arc.  For
an arc properly embedded in `Σ` it is a closed curve on the boundary of the thickened surface;
Lê uses it to filter the skein algebra of `Σ`.

## Main definitions

* `Skein.arcBoundaryLink`: the boundary link `Φ_α`, the boundary of the disc `D_α`
  (`Skein.arcDisc`).
-/

open Set

namespace Skein

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- The disc `D_α = α × [-1, 1]` over an arc `α` in the thickened surface `Σ × [-1, 1]`: the
points `(p, t)` with `p` on the arc and `-1 ≤ t ≤ 1`.  The arc is the range of the path `γ`. -/
def arcDisc (γ : Path x y) : Set (X × ℝ) :=
  range γ ×ˢ Icc (-1) 1

/-- The boundary link `Φ_α = ∂(α × [-1, 1])` of an arc `α` in a surface `Σ`: the boundary of the
disc `D_α = α × [-1, 1]` (`Skein.arcDisc`) over the arc in the thickened surface `Σ × [-1, 1]`.
It consists of the points `(p, t)` of the disc at the heights `t = -1` and `t = 1` and of those
over the two end points `∂α` of the arc, so that `Φ_α = (α × {-1, 1}) ∪ (∂α × [-1, 1])`: two
copies of the arc, joined by the vertical segments over its end points.

See more: le-roots-of-unity p.7
Convention: the arc `α` is given by a parametrisation, a path `γ` from `x` to `y`, so `α` is the range of `γ` and `∂α = {x, y}`; points of the thickened surface are pairs `(p, t)` of a point `p` and a height `t`; the surface may be any topological space and `γ` any path in it, embedded or not. -/
def arcBoundaryLink (γ : Path x y) : Set (X × ℝ) :=
  {q ∈ arcDisc γ | q.2 ∈ ({-1, 1} : Set ℝ) ∨ q.1 ∈ ({x, y} : Set X)}

end Skein

/-
Surgery of a surface in a 3-manifold along a disc.
-/
import Mathlib.Analysis.Complex.Basic

/-!
# Surgery of a surface along a disc

Let `S` be a surface in a 3-manifold `M` and `D` an embedded disc of `M` that meets `S` exactly in
its boundary circle.  Near `D` the surface is a straight cylinder over this circle.  Surgery along
`D` takes a band around the circle out of the surface and puts in two parallel copies of the disc.
If `D` is a compressing disc, one says that `S` is compressed along `D`.

## Main definitions

* `Published5.IsDiscChart S D e`: coordinates of `M` near `D` in which `D` is flat and `S` straight.
* `Published5.IsDiscSurgery S D S'`: `S'` is the result of surgery of `S` along `D`.
-/

open Topology

namespace Published5

variable {M : Type*} [TopologicalSpace M]

/-- The open embedding `e` of `ℂ × ℝ` gives coordinates of `M` near the disc `D`, in which `D` is
the unit disc at height `0` and `S` is the cylinder over the unit circle. -/
def IsDiscChart (S D : Set M) (e : ℂ × ℝ → M) : Prop :=
  IsOpenEmbedding e ∧ e '' {p | ‖p.1‖ ≤ 1 ∧ p.2 = 0} = D ∧ e ⁻¹' S = {p | ‖p.1‖ = 1}

/-- The set `S'` is the result of **surgery of the surface `S` along the disc `D`**: in some
coordinates near `D` in which `D` is flat and `S` is a straight cylinder, the part of `S` between
the heights `-1` and `1` is taken out and the unit discs at these two heights are put in.

See more: purcell-hyperbolic-knot-theory p.162
Convention: a relation, as the thickening of `D` is chosen; in the topological category, where no corners need smoothing; `M` is any space and `S` any subset, and `D` meets `S` exactly in its boundary circle. -/
def IsDiscSurgery (S D S' : Set M) : Prop :=
  ∃ e : ℂ × ℝ → M, IsDiscChart S D e ∧
    S' = S \ e '' {p | |p.2| < 1} ∪ e '' {p | ‖p.1‖ ≤ 1 ∧ |p.2| = 1}

end Published5

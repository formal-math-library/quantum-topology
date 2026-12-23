/-
The directions that point from a point to the interior of a set.
-/
import Mathlib.Analysis.Convex.Topology

/-!
# The cone of interior directions

A vector `v` is an interior direction of a set at a point `p` when one can go from `p` a little way
in the direction of `v`, or of any vector near `v`, without leaving the set.  The point itself may
lie on the boundary.

## Main definitions

* `Published3.interiorDirections R p`: the cone of interior directions of `R` at `p`.
-/

open Filter Topology

namespace Published3

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The *cone of interior directions* of the set `R` at the point `p`: the vectors `v` with a
neighbourhood `N` such that `p + t w` lies in `R` for every `w` in `N` and every sufficiently small
`t > 0`, the bound for `t` being the same for all `w`.

If `R` is convex and `p` lies in its closure, this means that `p + t v` lies in the interior of `R`
for some `t > 0`.

See more: standard notion (Castellani, Giuli, Nobakhtian and Pappalardo, Local cone approximations in
mathematical programming, §2 (Introduction); after Bazaraa, Goode and Nashed, 1974) -/
def interiorDirections (R : Set E) (p : E) : Set E :=
  {v | ∀ᶠ x : ℝ × E in 𝓝[>] 0 ×ˢ 𝓝 v, p + x.1 • x.2 ∈ R}

end Published3

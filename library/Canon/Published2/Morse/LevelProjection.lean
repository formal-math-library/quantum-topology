/-
The projection along the trajectories of a flow to a level surface.
-/
import Mathlib.Data.Real.Basic

/-!
# Projection along trajectories

Let a flow be given whose trajectories meet a surface in one point each, such as the flow of a
gradient-like vector field near a regular level of its function. Following the trajectories is then
a projection to the surface; on another such surface it is the identification of the two surfaces
by the flow.

## Main definitions

* `Published2.Morse.crossingTime φ S x`: the time at which the trajectory of `x` crosses `S`;
* `Published2.Morse.levelProjection φ S x`: the point at which it crosses `S`.
-/

namespace Published2.Morse

variable {M : Type*}

open Classical in
/-- The **crossing time** of the point `x` with the level surface `S`: the time `t`, positive or
negative, at which the trajectory of `x` under the flow `φ` is in `S`.

See more: jtz-naturality-mapping-class p.42
Convention: it is meant for trajectories that meet `S` in one point, as those of a gradient-like field meet a regular level; if there are several times one of them is taken, and `0` if there is none. -/
noncomputable def crossingTime (φ : ℝ → M → M) (S : Set M) (x : M) : ℝ :=
  if h : ∃ t, φ t x ∈ S then h.choose else 0

/-- The **projection along the trajectories** of the flow `φ` to the level surface `S`: it sends `x`
to the point at which the trajectory of `x` crosses `S`.

See more: jtz-naturality-mapping-class p.42 ; juhasz-tqft-via-surgery p.12
Convention: points whose trajectory does not meet `S` stay where they are. -/
noncomputable def levelProjection (φ : ℝ → M → M) (S : Set M) (x : M) : M :=
  φ (crossingTime φ S x) x

end Published2.Morse

/-
Increasing states of stated tangles.
-/
import Canon.Skein.MullerBasis

/-!
# Increasing states

A state of a tangle diagram on an oriented surface with boundary puts a sign `+` or `-` on each
of its points on the boundary.  The orientation of the surface orients every boundary edge, and
the state is increasing when, along each boundary edge in this direction, no point with the sign
`+` comes before a point with the sign `-`.  The stated diagrams without crossings and without
trivial components whose state is increasing give Lê's basis of the stated skein algebra.

## Main definitions

* `Skein.StatedTangle.IsIncreasinglyStated o T`: the states of the ends of the stated tangle `T`
  increase along every boundary edge, in the direction induced by the orientation `o`.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The state of the stated tangle `T` of the oriented surface `S`
(`Skein.StatedSurfaceTangle`) is *increasing* for the orientation that `S` induces on its
boundary, or `o⁺`-increasing: along every boundary edge, in that direction, the states of the
ends of `T` increase, the two states being ordered by `- < +`.  That is, if two ends of `T` lie
over boundary points `v` and `w` of one edge, and `v` comes before `w` in the direction that the
orientation `o` induces on the boundary, then the state of the end over `v` is at most the state
of the end over `w`.  So no end with the state `+` comes before an end with the state `-`.

The states `+` and `-` are the units `1` and `-1` of `ℤ`, compared as integers.  The heights of
the ends play no part.

See more: karuo-korinman-semi-weight p.8
See more: karuo-korinman-semi-weight p.9
See more: korinman-unicity-reduced-stated p.4; karuo-korinman-semi-weight p.8 ; karuo-korinman-semi-weight p.9
Convention: a stated diagram is given by a stated tangle over it; the boundary is oriented outward normal first (on the half-plane x₀ ≥ 0, towards decreasing x₁); on a closed boundary curve the condition says that all ends have one state; if S is not a surface, every state is increasing. -/
def StatedTangle.IsIncreasinglyStated (o : Manifold.Orientation I S)
    (T : StatedSurfaceTangle I S) : Prop :=
  ∀ l l' : ℤˣ, ∀ p ∈ T.1.2 l, ∀ q ∈ T.1.2 l', BoundaryPrecedes o p.1 q.1 → (l : ℤ) ≤ l'

end Skein

/-
Stated corner arcs at the boundary punctures of a surface.
-/
import Canon.Skein.ReducedStated

/-!
# Stated corner arcs

At a boundary puncture `p` of an oriented surface `S` a boundary edge arrives and a boundary edge
leaves, the boundary being oriented by the orientation of `S`.  The corner arc `α(p)` joins the
two and cuts off from `S` a triangle whose third vertex is the puncture.  For two states `i` and
`j` the stated corner arc `α(p)_{ij}` is this arc with the state `i` on its end on the edge that
comes after `p` and the state `j` on its end on the edge that comes before `p`.  With the states
`-` and `+` it is the bad arc of `p`.

## Main definitions

* `Published5.IsStatedCornerArc o i j T`: the stated tangle `T` is a stated corner arc with the
  states `i` and `j`.
-/

open scoped Manifold ContDiff
open Skein

noncomputable section

namespace Published5

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The stated tangle `T` of the oriented surface `S` is a *stated corner arc* `α(p)_{ij}`, for a
boundary puncture `p` of `S`: up to isotopy of stated tangles it is a single arc without crossings
that cuts off from `S` a triangle with the puncture `p` as one vertex
(`Skein.StatedTangle.IsCornerArc`), with the state `i` on its end on the boundary edge that comes
after `p` and the state `j` on its end on the boundary edge that comes before `p`, in the direction
of the boundary given by the orientation of `S`.  The states `+` and `-` are the units `1` and `-1`
of `ℤ`.

See more: costantino-le-stated-skein p.54
See more: karuo-korinman-semi-weight p.7
Convention: a corner arc is non-trivial, as in Costantino and Lê: it cuts off no half-disc; the boundary is oriented outward normal first; if both ends lie on one boundary edge, their heights increase in the direction of the edge. -/
def IsStatedCornerArc (o : Manifold.Orientation I S) (i j : ℤˣ) (T : StatedSurfaceTangle I S) :
    Prop :=
  ∃ T₀ : StatedSurfaceTangle I S, T₀.IsCornerArc o i j ∧
    (Quot.mk _ T₀ : StatedTangle.Class I (I.boundary S) ℤˣ) = Quot.mk _ T

end Published5

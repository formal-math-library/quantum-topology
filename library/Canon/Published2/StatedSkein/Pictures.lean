/-
The pictures of the defining relations of stated skein modules, as relations between stated
tangles.
-/
import Canon.Skein.Stated
import Canon.Skein.TangleMonoid

/-!
# The pictures of the stated skein relations

The stated skein module of an oriented surface `S` is defined by relations between stated tangles
that agree outside a small ball or half-ball.  Besides the skein relation at a crossing there are
three pictures: a trivial loop is removed, a trivial arc at the boundary is removed, and the
states of two consecutive ends at the boundary are exchanged.  This file names the three pictures,
and the stated tangles that consist of a trivial loop or of a trivial arc alone.

## Main definitions

* `Published2.StatedSkein.IsTrivialLoopUnion o T T'`: `T'` is `T` with a trivial loop added.
* `Published2.StatedSkein.IsTrivialArcUnion o μ ν T T'`: `T'` is `T` with a trivial arc added,
  with the state `μ` on its higher end and the state `ν` on its lower end.
* `Published2.StatedSkein.IsStateExchange o μ ν T₁ T₂ T₃`: two consecutive ends have the states
  `μ`, `ν` in `T₁` and `ν`, `μ` in `T₂`, and in `T₃` a cap takes the place of their strands.
* `Published2.StatedSkein.IsTrivialLoop o T`, `Published2.StatedSkein.IsTrivialArc o μ ν T`: the
  stated tangle `T` is a trivial loop, respectively a trivial arc.
-/

namespace Published2.StatedSkein

open Skein
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The stated tangle `T'` of the oriented surface `S` is the stated tangle `T` together with a
*trivial loop*: a closed component without crossings that bounds a disc away from `T`.  That is,
some oriented coordinate ball of the thickened surface `S × ℝ` misses `T`, the bands of `T'` are
those of `T` and the image in this ball of the standard flat annulus, and `T'` has the ends of
`T` with the same states.  These are the two sides of the trivial loop relation: in the stated
skein module the class of `T'` is `-(q² + q⁻²)` times the class of `T`.

See more: le-triangular p.7
See more: costantino-le-stated-skein p.12
Convention: the loop is a flat annulus in an oriented coordinate ball, isotopic there to the vertical band over a circle that the source draws; S is any oriented manifold with boundary, thickened by the real line. -/
def IsTrivialLoopUnion (o : Manifold.Orientation I S) (T T' : StatedSurfaceTangle I S) : Prop :=
  StatedTangle.IsTrivialLoopUnion o T T'

/-- The stated tangle `T'` of the oriented surface `S` is the stated tangle `T` together with a
*trivial arc* at the boundary, which has the state `μ` on its higher end and the state `ν` on its
lower end.  That is, in a chart of `S` at a boundary point and up to an increasing change of the
heights, `T` does not meet the standard half-ball, and `T'` is the union of `T` and the standard
returning arc in it; no end of `T` on this boundary edge lies between the heights of the two new
ends, so these are consecutive; and the higher new end comes later than the lower one in the
direction of the boundary.  These are the two sides of the trivial arc relations: in the stated
skein module the class of `T'` is `q^(-1/2)` times the class of `T` for the states `μ = +`,
`ν = -`, and it is `0` if `μ = ν`.

See more: le-triangular p.7
See more: costantino-le-stated-skein p.12
Convention: the boundary is oriented by the surface, outward normal first; the states + and - are the units 1 and -1 of ℤ; the arc is the standard one in a chart at the boundary; S is any oriented manifold with boundary, thickened by the real line. -/
def IsTrivialArcUnion (o : Manifold.Orientation I S) (μ ν : ℤˣ) (T T' : StatedSurfaceTangle I S) :
    Prop :=
  StatedTangle.IsTrivialArcUnion o μ ν T T'

/-- The stated tangles `T₁`, `T₂`, `T₃` of the oriented surface `S` are related by an *exchange of
states* at the boundary.  That is, in a chart of `S` at a boundary point and up to an increasing
change of the heights, `T₁` consists inside the standard half-ball of two strands that end on the
boundary, with the state `μ` on the higher end and the state `ν` on the lower end; `T₂` is `T₁`
with these two states exchanged; `T₃` agrees with `T₁` outside the half-ball and has a cap inside
it, which joins the two strands away from the boundary.  The two ends are consecutive in the order
of the heights on their boundary edge, and the higher one comes later in the direction of the
boundary.  For `μ = -`, `ν = +` these are the three terms of the second boundary relation: in the
stated skein module `T₁ = q² T₂ + q^(-1/2) T₃`.

See more: le-triangular p.7
See more: costantino-le-stated-skein p.12
Convention: the boundary is oriented by the surface, outward normal first; the states + and - are the units 1 and -1 of ℤ; the strands and the cap are the standard ones in a chart at the boundary; S is any oriented manifold with boundary, thickened by the real line. -/
def IsStateExchange (o : Manifold.Orientation I S) (μ ν : ℤˣ)
    (T₁ T₂ T₃ : StatedSurfaceTangle I S) : Prop :=
  StatedTangle.IsStateExchange o μ ν T₁ T₂ T₃

/-- The stated tangle `T` of the oriented surface `S` is a *trivial loop*: it has no ends, and it
consists of a single closed component, an unknotted circle that bounds a disc.  That is, `T` is
the union of the empty tangle with a trivial loop (`Published2.StatedSkein.IsTrivialLoopUnion`).

See more: le-triangular p.7
See more: costantino-le-stated-skein p.12
Convention: the loop is a flat annulus in an oriented coordinate ball of the thickened surface. -/
def IsTrivialLoop (o : Manifold.Orientation I S) (T : StatedSurfaceTangle I S) : Prop :=
  IsTrivialLoopUnion o (StatedTangle.empty I (I.boundary S) ℤˣ) T

/-- The stated tangle `T` of the oriented surface `S` is a *trivial arc* with the state `μ` on its
higher end and the state `ν` on its lower end: it consists of a single arc, which returns to the
boundary edge from which it starts and cuts off a half-disc, and the higher end comes later than
the lower one in the direction of the boundary.  That is, `T` is the union of the empty tangle
with a trivial arc (`Published2.StatedSkein.IsTrivialArcUnion`).

See more: costantino-le-stated-skein p.13
See more: le-triangular p.8
Convention: the positive order of the source, in which the heights increase along the boundary edge, the boundary being oriented by the surface, outward normal first; the states + and - are the units 1 and -1 of ℤ. -/
def IsTrivialArc (o : Manifold.Orientation I S) (μ ν : ℤˣ) (T : StatedSurfaceTangle I S) : Prop :=
  IsTrivialArcUnion o μ ν (StatedTangle.empty I (I.boundary S) ℤˣ) T

end Published2.StatedSkein

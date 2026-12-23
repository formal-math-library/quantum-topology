/-
Simple skeins of the Kauffman bracket skein algebra of a surface.
-/
import Canon.Skein.CurveClass
import Canon.Surface.SmoothLoop

/-!
# Simple skeins

An element of the Kauffman bracket skein algebra of an oriented surface is a *simple skein* when
it is the class of a framed knot of the thickened surface which stands over a simple closed
curve of the surface and carries the vertical framing.

## Main definition

* `Skein.IsSimpleSkein o R A x`: the element `x` of the skein algebra of the surface is a simple
  skein.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The element `x` of the skein algebra of the oriented surface `S`, over the commutative ring
`R` at the unit `A`, is a *simple skein*: it is the class of a framed knot of the thickened
surface which projects onto a simple closed curve of `S` and carries the vertical framing.  In
other words, there is a loop `C` in the interior of `S`, a smoothly embedded circle in the sense
of `Surface.IsSmoothLoop`, such that `x` is the class `Skein.curveClass o R A C` of the vertical
band over `C`.  The curve may bound a disc.

See more: bonahon-wong-representations-I p.25
See more: bonahon-wong-representations-I p.34
Convention: a simple closed curve is a smoothly embedded circle in the interior of the surface (`Surface.IsSmoothLoop`); the knot over it is the vertical band of `Skein.curveClass`, the curve times the heights from -1 to 1 in `S × ℝ`; the ground ring is any commutative ring `R` with a unit `A`. -/
def IsSimpleSkein [T2Space S] (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (A : Rˣ)
    (x : SkeinModule (thickenedOrientation o) R A) : Prop :=
  ∃ C : Set S, Surface.IsSmoothLoop I C ∧ (∀ p ∈ C, I.IsInteriorPoint p) ∧
    curveClass o R A C = x

end Skein

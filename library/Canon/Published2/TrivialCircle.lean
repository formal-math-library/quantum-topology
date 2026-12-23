/-
Adding a trivial framed knot to a framed link.
-/
import Canon.Skein.Module

/-!
# Unions with a trivial framed knot

One of the two relations of the Kauffman bracket skein module removes a trivial component:
`L ⊔ T₁ = -(A² + A⁻²) L`.  Here `T₁` is the trivial framed knot, an unknotted circle in a ball
that misses the framed link `L`, with the framing of a flat disc that it bounds there.

## Main definitions

* `Published2.TrivialCircle.IsTrivialCircleUnion o L L'`: the framed link `L'` is `L ⊔ T₁`.
-/

open scoped Manifold ContDiff

namespace Published2.TrivialCircle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The framed link `L'` is the disjoint union `L ⊔ T₁` of the framed link `L` and a trivial framed
knot: some oriented coordinate ball of the manifold misses `L`, and `L'` consists of `L` and a flat
annulus inside this ball.

See more: przytycki-fundamentals-kbsm p.5
Convention: the trivial framed knot `T₁` lies in a coordinate ball that misses `L` and has the framing of a flat disc that it bounds there; the ball is a coordinate cube. -/
def IsTrivialCircleUnion (o : Manifold.Orientation I M) (L L' : Skein.FramedLink I M) : Prop :=
  Skein.IsTrivialUnion o L L'

end Published2.TrivialCircle

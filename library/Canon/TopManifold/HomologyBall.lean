/-
Integral homology balls, after Friedl–Nagel–Orson–Powell, Chapter 15.
-/
import Canon.AlgebraicTopology.HomologySphere
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Integral homology balls

An integral homology `n`-ball is a compact `n`-manifold with boundary, in the topological
category, whose integral homology is that of the closed `n`-ball, that is, of a point.  The
closed unit ball of `ℝⁿ` is the model, and the `4`-manifolds of this kind are the ambient spaces
of the slice discs of Friedl–Nagel–Orson–Powell, Chapter 15.

The manifold is a second countable Hausdorff space with an atlas of charts in the closed
half-space `EuclideanHalfSpace n`, so that its boundary is Mathlib's `(𝓡∂ n).boundary X`.

## Main definitions

* `TopManifold.IsIntegralHomologyBall n X`: the space `X`, with its atlas of half-space charts,
  is an integral homology `n`-ball.
-/

namespace TopManifold

/-- The space `X`, with an atlas of charts in the closed half-space of `ℝⁿ`, is an **integral
homology `n`-ball**: a compact manifold with boundary of dimension `n`, that is, a compact second
countable Hausdorff space with such an atlas, which has the integral singular homology of a
point, `H_0(X; ℤ) ≅ ℤ` and `H_k(X; ℤ) = 0` for `k > 0`, as the closed unit ball of `ℝⁿ` has.

No transition map is asked to be smooth: this is the notion of the topological category.

See more: fnop-foundations-four-manifolds p.123
Convention: the manifold structure is an atlas of charts in Mathlib's half-space `EuclideanHalfSpace n`, given as an instance, so the dimension `n` is at least 1; no orientation is chosen. -/
structure IsIntegralHomologyBall (n : ℕ) [NeZero n] (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace n) X] : Prop where
  /-- The space is Hausdorff. -/
  t2Space : T2Space X
  /-- The space is second countable. -/
  secondCountableTopology : SecondCountableTopology X
  /-- The space is compact. -/
  compactSpace : CompactSpace X
  /-- The space has the integral homology of a point. -/
  hasHomologyOfPoint : AlgebraicTopology.HasHomologyOfPoint ℤ X

end TopManifold

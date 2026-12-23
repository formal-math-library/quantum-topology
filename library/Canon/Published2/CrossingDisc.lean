/-
Crossing discs of links, the discs inside of crossing circles.
-/
import Canon.Knot.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Crossing discs

Two strands of a link can be twisted around each other by surgery along a circle around them.  In
this way every crossing of a diagram can be changed.  Such a crossing circle is given here together
with a disc inside of it.

## Main definition

* `Published2.IsCrossingDisc L δ`: the disc `δ` is a crossing disc of the link `L` in `ℝ³`.
-/

open Metric Set
open scoped Manifold ContDiff

namespace Published2

/-- A **crossing disc** of the link `L` in `ℝ³`: a smoothly embedded closed disc that meets the link
in exactly two points.  They are inner points of the disc, and the link crosses the disc there.  The
boundary of a crossing disc is a *crossing circle*.

See more: standard notion (crossing discs of a link, the twice-punctured discs inside of crossing circles)
See more: purcell-hyperbolic-knot-theory p.146
See more: purcell-hyperbolic-knot-theory p.147
Convention: the disc is the image of the closed unit disc under a smooth map `δ` of the plane; the two strands may cross it in the same direction or in opposite directions, and no diagram of the link is chosen. -/
structure IsCrossingDisc {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (δ : ℂ → EuclideanSpace ℝ (Fin 3)) : Prop where
  contDiff : ContDiff ℝ ∞ δ
  injOn : InjOn δ (closedBall 0 1)
  injective_fderiv : ∀ z ∈ closedBall (0 : ℂ) 1, Function.Injective (fderiv ℝ δ z)
  /-- The link meets the disc in exactly two points. -/
  ncard_inter : (L.carrier ∩ δ '' closedBall 0 1).ncard = 2
  /-- The link does not meet the boundary of the disc. -/
  notMem_sphere : ∀ i t, L i t ∉ δ '' sphere 0 1
  /-- The link is transverse to the disc. -/
  transverse : ∀ i t, ∀ z ∈ closedBall (0 : ℂ) 1, L i t = δ z →
    deriv (L i) t ∉ range (fderiv ℝ δ z)

end Published2

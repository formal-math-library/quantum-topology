import Canon.Geometry.Manifold.RiemannSurface
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Maps to the circle dual to a closed curve

An oriented closed curve on an oriented surface has a dual class in the first cohomology of the
surface. Its value on a closed curve that crosses the given one transversally is the number of
crossings, counted with signs. Cohomology classes of degree one are homotopy classes of maps to the
circle, and a map in the dual class is one that has the curve as its fibre over a point and passes
this point in the right direction.

## Main definition

* `Published3.IsPoincareDualMap c u`: the map `u` to the circle is dual to the closed curve `c`.
-/

namespace Published3

open scoped Manifold ContDiff Topology ComplexConjugate
open HeegaardFloer

/-- The map `u` from the Riemann surface `S` to the circle is **dual** to the oriented closed curve
`c` of `S`: the fibre of `u` over `-1` is the curve `c`, and along every closed curve `δ` of class
`C¹` that crosses `c` transversally the map `u` passes the value `-1` there, counterclockwise if `δ`
crosses `c` from its right to its left and clockwise if it crosses from left to right.

So the degree of `u` along a closed curve `δ` transverse to `c` is the intersection number `c · δ`,
and the cohomology class of `u` is the Poincaré dual of `c`.

See more: standard textbooks
Convention: a class of degree one is given by a map to the circle; the surface has the orientation of its complex structure, and a crossing of `c` with `δ` is positive when the velocity of `c` followed by that of `δ` is a positive basis. -/
structure IsPoincareDualMap {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    (c : Circle → S) (u : C(S, Circle)) : Prop where
  /-- The fibre over `-1` is the curve. -/
  eq_neg_one_iff (x : S) : u x = -1 ↔ x ∈ Set.range c
  /-- At a crossing the imaginary part of `u` changes its sign, from positive to negative if the
  crossing is positive. -/
  im_change (δ : C(Circle, S)) (hδ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => δ (Circle.exp θ))
    (s : Circle) (t : ℝ) (h : c s = δ (Circle.exp t))
    (htr : (conj (velocity c s) * velocity δ (Circle.exp t)).im ≠ 0) :
    ∀ᶠ θ in 𝓝[≠] t, (conj (velocity c s) * velocity δ (Circle.exp t)).im * (θ - t) *
      (u (δ (Circle.exp θ)) : ℂ).im < 0

end Published3

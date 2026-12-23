import Canon.RibbonGraph.Diagram

/-!
# Horizontal cuts of ribbon graphs

A coloured ribbon graph in space is looked at from the side of large first coordinate: the second
coordinate runs from left to right and the third, the height, from below to above.  A horizontal
plane in general position cuts the ribbons in a row of points, each with a colour and a direction,
and where the row stays the same the graph is a bundle of parallel strands.

The graph is given by its figure (`RibbonGraphB.Figure`), the set of its points with their tangent
directions, framings and colours together with its coupons, as in `RibbonGraphB.Diagram.figure`.

## Main definitions

* `Published2.RibbonSlices.IsRegularLevel T h`: the plane of height `h` is in general position.
* `Published2.RibbonSlices.IsRowAt T h w`: the plane of height `h` cuts the graph in the row `w`.
* `Published2.RibbonSlices.IsVertical T a b w`: between the heights `a` and `b` the graph is the
  bundle of parallel strands over the row `w`.
-/

open CategoryTheory RibbonGraphB Set

universe v u

namespace Published2.RibbonSlices

variable {C : Type u} [Category.{v} C]

/-- The height `h` is a **regular level** of the ribbon graph with figure `T`: no coupon meets the
horizontal plane of height `h`, no ribbon is tangent to it, and in this plane no ribbon lies behind
another one.

See more: cdm-vassiliev-book p.52 -/
def IsRegularLevel (T : Figure C) (h : ℝ) : Prop :=
  (∀ z ∈ T.1, z.1.2.2 = h → z.2.1.2.2 ≠ 0) ∧ (∀ κ ∈ T.2, ∀ q, (κ.1 q).2.2 ≠ h) ∧
    ∀ z ∈ T.1, ∀ z' ∈ T.1, z.1.2.2 = h → z.1.2 = z'.1.2 → z.1 = z'.1

/-- The horizontal plane of height `h` cuts the ribbon graph with figure `T` **in the row `w`** of
signed colours: the plane is in general position, and the points in which the ribbons pass through
it, read from left to right, have the colours and directions listed in `w`.

See more: cdm-vassiliev-book p.52
See more: bcgp-non-semisimple-tqft p.7
Convention: the direction is `true` where the ribbon runs upwards; left to right is the direction of the second coordinate, in which the points must differ. -/
def IsRowAt (T : Figure C) (h : ℝ) (w : List (C × Bool)) : Prop :=
  IsRegularLevel T h ∧ ∃ L : List ((ℝ × ℝ) × C × Bool), L.map Prod.snd = w ∧
    (L.Pairwise fun a b => a.1.2 < b.1.2) ∧ ∀ p X ε, (p, X, ε) ∈ L ↔
      ∃ τ n, ((p.1, p.2, h), τ, n, X) ∈ T.1 ∧ 0 < outward ε * τ.2.2

/-- Between the heights `a` and `b` the ribbon graph with figure `T` is **vertical** over the row
`w`: it is drawn there as parallel strands, which run upwards or downwards without crossing each
other, so that every horizontal plane cuts them in the row `w`, and the ribbons are flat, with their
front side towards the viewer.

See more: garoufalidis-le-nahm-sums p.41
See more: cdm-vassiliev-book p.31
Convention: the strands may lean, but never turn back; flat means that the first coordinate direction is a normal of the ribbon on its front side. -/
def IsVertical (T : Figure C) (a b : ℝ) (w : List (C × Bool)) : Prop :=
  a ≤ b ∧ (∀ h ∈ Icc a b, IsRowAt T h w) ∧
    ∀ z ∈ T.1, z.1.2.2 ∈ Icc a b → (z.1, z.2.1, (1, 0, 0), z.2.2.2) ∈ T.1

end Published2.RibbonSlices

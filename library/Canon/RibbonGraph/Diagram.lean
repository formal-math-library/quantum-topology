/-
Coloured ribbon diagrams over the square, after Cooke, Excision of skein categories and
factorisation homology, Definition 1.3.
-/
import Canon.RibbonGraph.Graph
import Canon.RibbonGraph.Boundary
import Mathlib.Algebra.Ring.Periodic
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.Data.List.Sort

/-!
# Coloured ribbon diagrams over the square

A coloured ribbon diagram over the square `[0, 1]²` is a coloured ribbon graph embedded in the
cube `[0, 1]² × [0, 1]`. Points of the cube are triples `(x, y, t)`, where `t` is the height.
The free bases of the ribbons lie on the bottom face `t = 0` and on the top face `t = 1`, where
they form the two boundaries of the diagram.

## Main definitions

* `RibbonGraphB.IsLegAt`: a framed curve is attached to a base of an embedded square.
* `RibbonGraphB.IsVerticalEnd`: a framed curve ends vertically at a point of a face of the cube.
* `RibbonGraphB.Diagram`: coloured ribbon diagrams between two boundaries.
* `RibbonGraphB.Diagram.figure`: the figure of a diagram, its image in space with its structure,
  which forgets how the ribbons are numbered and parametrised.
* `RibbonGraphB.Figure.map`: the image of a figure under a map of space.

A ribbon is embedded as a smooth curve together with a vector field along it, the framing, which
is nowhere tangent to the curve: it is a normal to the band, on its front side. A coupon is
embedded as a smooth square.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The curve `γ` with framing `ν` is attached by its end `e` to the base `top` of the square
`κ`, at the point of that base with first coordinate `x`.

The end of the curve is that point. There the curve is tangent to the square and leaves it
across the base: its velocity, taken pointing away from the end, is a combination of the two
partial derivatives of `κ` whose coefficient along the second one points out of the unit square.
The framing vector at the end is on the front side of the square, the side from which the
partial derivatives of `κ` and that vector are seen as a right-handed basis. -/
def IsLegAt (γ ν : ℝ → ℝ × ℝ × ℝ) (κ : ℝ × ℝ → ℝ × ℝ × ℝ) (e top : Bool) (x : ℝ) : Prop :=
  γ (level e) = κ (x, level top) ∧
    (∃ a : ℝ, ∃ b > 0, -outward e • deriv γ (level e) =
      a • fderiv ℝ κ (x, level top) (1, 0) + (b * outward top) • fderiv ℝ κ (x, level top) (0, 1)) ∧
    0 < det3 (fderiv ℝ κ (x, level top) (1, 0)) (fderiv ℝ κ (x, level top) (0, 1)) (ν (level e))

/-- The curve `γ` with framing `ν` ends vertically, by its end `e`, at the point `p` of the face
`top` of the cube, with framing vector `v` there: the end of the curve is the point `p` of that
face, and for parameters in `[0, 1]` near the end the curve stays above or below `p` and the
framing is the constant horizontal vector `v`. -/
def IsVerticalEnd (γ ν : ℝ → ℝ × ℝ × ℝ) (e top : Bool) (p v : ℝ × ℝ) : Prop :=
  γ (level e) = (p.1, p.2, level top) ∧ ν (level e) = (v.1, v.2, 0) ∧
    ∀ᶠ s in 𝓝[Icc 0 1] (level e), (γ s).1 = p.1 ∧ (γ s).2.1 = p.2 ∧ ν s = ν (level e)

/-- A `C`-coloured ribbon diagram over the square `[0, 1]²`, with bottom `A` and top `B`: a
`C`-coloured ribbon graph embedded in the cube `[0, 1]² × [0, 1]`, with points `(x, y, t)` of
height `t`.

The ribbon `r` is the restriction to `[0, 1]` of the smooth curve `strand r`, from its bottom
base at `0` to its top base at `1`, with the smooth vector field `framing r`, nowhere tangent to
the curve. For an annulus both have period `1`. The coupon `c` is the restriction to the unit
square of the smooth immersion `plaque c`, from its bottom base `plaque c (x, 0)` to its top
base `plaque c (x, 1)`.

* Distinct parameters give distinct points, except the two ends of an annulus. A ribbon meets a
  coupon only where a base of it is attached to a base of the coupon; the attached bases sit
  along that base in the order of `legs`, each as in `RibbonGraphB.IsLegAt`.
* The free bases lie on the bottom and top faces, exactly at the points of `A` and `B`, each
  with the colour, framing and direction of its point; all else lies in the open cube.

See more: cooke-excision-skein-categories p.5
Convention: a ribbon is its core curve with normals to the band on its front side, continuing a coupon's front; maps are restrictions of smooth maps of the line or plane; along an upward coupon height grows from bottom to top base; near a free base a ribbon is vertical, and its point is + when it points up. -/
structure Diagram (A B : Boundary C) where
  /-- The ribbon graph that is embedded. -/
  graph : RibbonGraphB
  /-- Its colouring. -/
  colouring : graph.Colouring C
  /-- The core curves of the ribbons. -/
  strand (r : Fin graph.ribbons) (s : ℝ) : ℝ × ℝ × ℝ
  /-- The framing vectors along the ribbons. -/
  framing (r : Fin graph.ribbons) (s : ℝ) : ℝ × ℝ × ℝ
  /-- The squares of the coupons. -/
  plaque (c : Fin graph.coupons) (q : ℝ × ℝ) : ℝ × ℝ × ℝ
  boundary_covered : ∀ top, ∀ a ∈ (if top then B else A).pts, ∃ b : Fin graph.ribbons × Bool,
    graph.IsFree b ∧ strand b.1 (level b.2) = (a.1.1, a.1.2, level top)
  plaque_upward (c : Fin graph.coupons) (q : ℝ × ℝ) (hq : q ∈ unitSquare) :
    0 < (fderiv ℝ (plaque c) q (0, 1)).2.2
  strand_contDiff (r : Fin graph.ribbons) : ContDiff ℝ ∞ (strand r)
  framing_contDiff (r : Fin graph.ribbons) : ContDiff ℝ ∞ (framing r)
  plaque_contDiff (c : Fin graph.coupons) : ContDiff ℝ ∞ (plaque c)
  framing_independent (r : Fin graph.ribbons) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (strand r) s, framing r s]
  plaque_immersion (c : Fin graph.coupons) (q : ℝ × ℝ) (hq : q ∈ unitSquare) :
    Function.Injective (fderiv ℝ (plaque c) q)
  annular_periodic (r : Fin graph.ribbons) (hr : graph.annular r = true) :
    Function.Periodic (strand r) 1 ∧ Function.Periodic (framing r) 1
  strand_injective (r r' : Fin graph.ribbons) (s s' : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : strand r s = strand r' s') :
    r = r' ∧ (s = s' ∨ graph.annular r = true ∧ |s - s'| = 1)
  plaque_injective (c c' : Fin graph.coupons) (q q' : ℝ × ℝ) (hq : q ∈ unitSquare)
    (hq' : q' ∈ unitSquare) (h : plaque c q = plaque c' q') : c = c' ∧ q = q'
  strand_plaque (r : Fin graph.ribbons) (c : Fin graph.coupons) (s : ℝ) (q : ℝ × ℝ)
    (hs : s ∈ Icc (0 : ℝ) 1) (hq : q ∈ unitSquare) (h : strand r s = plaque c q) :
    ∃ e top, (r, e) ∈ graph.legs c top ∧ s = level e ∧ q.2 = level top
  legs_attached (c : Fin graph.coupons) (top : Bool) :
    ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ (fun b x => IsLegAt (strand b.1) (framing b.1) (plaque c) b.2 top x)
        (graph.legs c top) xs
  strand_mem_openCube (r : Fin graph.ribbons) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (h : ∀ e, graph.IsFree (r, e) → s ≠ level e) : strand r s ∈ openCube
  plaque_mem_openCube (c : Fin graph.coupons) (q : ℝ × ℝ) (hq : q ∈ unitSquare) :
    plaque c q ∈ openCube
  free_end (b : Fin graph.ribbons × Bool) (hb : graph.IsFree b) :
    ∃ top, ∃ a ∈ (if top then B else A).pts, colouring.ribbon b.1 = a.2.2.1 ∧
      a.2.2.2 = graph.upward b top ∧ IsVerticalEnd (strand b.1) (framing b.1) b.2 top a.1 a.2.1

/-- A figure in space: a set of coloured points with tangent and framing vectors, and a set of
coloured squares. -/
abbrev Figure (C : Type u) [Category.{v} C] : Type (max u v) :=
  Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) × Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C)

namespace Diagram

variable {A B : Boundary C}

/-- The set of points of a diagram: the points of its ribbons and of its coupons. -/
def support (D : Diagram A B) : Set (ℝ × ℝ × ℝ) :=
  (⋃ r, D.strand r '' Icc 0 1) ∪ ⋃ c, D.plaque c '' unitSquare

/-- The ribbons of a diagram as a subset of space with its structure: the set of all
`(p, τ, n, X)` such that `p` is a point of a ribbon of colour `X`, the vector `τ` is a positive
multiple of the velocity of the ribbon at `p` in its direction, and `n` is a positive multiple
of the framing vector at `p`, up to adding a multiple of the velocity. -/
def strandFigure (D : Diagram A B) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = (D.strand r s, (a * outward (D.graph.dir r)) • deriv (D.strand r) s,
      b • D.framing r s + c • deriv (D.strand r) s, D.colouring.ribbon r)}

/-- The coupons of a diagram with their colours: the set of the pairs formed by the embedded
square of a coupon and the morphism that colours it. -/
def couponFigure (D : Diagram A B) : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C) :=
  range fun c => (unitSquare.domRestrict (D.plaque c), Arrow.mk (D.colouring.coupon c))

/-- The figure of a diagram: its ribbons as a set of coloured points with tangent directions and
framing directions, and its coupons as a set of coloured squares. Two diagrams have the same
figure when they differ by a renumbering of the ribbons and coupons and by changes of
parametrisation of the ribbons that keep their directions. -/
def figure (D : Diagram A B) : Figure C :=
  (D.strandFigure, D.couponFigure)

end Diagram

/-- The image of a figure under a map `h` of space: points are moved by `h`, tangent and framing
vectors by the derivative of `h`, squares by composition with `h`, and colours are kept. -/
def Figure.map (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (T : Figure C) : Figure C :=
  ((fun z => (h z.1, fderiv ℝ h z.1 z.2.1, fderiv ℝ h z.1 z.2.2.1, z.2.2.2)) '' T.1,
    (fun w => (h ∘ w.1, w.2)) '' T.2)

end RibbonGraphB

/-
Coloured ribbon diagrams over an oriented surface, after Cooke, Excision of skein categories and
factorisation homology, Definition 1.3.
-/
import Canon.RibbonGraph.Graph
import Canon.RibbonGraph.Boundary
import Canon.RibbonGraph.Surface.Boundary
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.Data.List.Sort
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Ribbon diagrams over a surface

A coloured ribbon diagram over a surface `Σ` is a coloured ribbon graph embedded in `Σ × [0, 1]`.
Here the surface is an open subset `U` of an oriented surface `M`, which may be all of `M`: a
manifold modelled on the plane whose changes of charts preserve orientation
(`RibbonGraphB.IsOrientedAtlas`). Points of `M × ℝ` are pairs `(p, t)` of a point of the surface
and a height. A tangent vector of `M × ℝ` at `(p, t)` is written `(ξ₁, ξ₂, τ)`, where `(ξ₁, ξ₂)`
is a tangent vector of `M` at `p`, read in the chart of `M` at `p`, and `τ` is a real number.

Over the square the diagrams are `RibbonGraphB.Diagram`; they are the case of the open square of
the plane.

## Main definitions

* `RibbonGraphB.IsOrientedAtlas`: the changes of charts of a surface preserve orientation.
* `RibbonGraphB.spaceDeriv`: the differential of a map into `M × ℝ`.
* `RibbonGraphB.SurfaceDiagram`: coloured ribbon diagrams over an open subset of an oriented
  surface, between two boundaries.
* `RibbonGraphB.SurfaceDiagram.support`, `RibbonGraphB.SurfaceDiagram.figure`: the points of a
  diagram, and the coloured figure that it draws, the datum that isotopies compare.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The atlas of the surface `M`, a manifold modelled on the plane, is oriented: every change of
charts has a positive Jacobian determinant at every point where it is defined. The orientation
of `M` is then the one that its charts carry over from the plane, and `M` with this atlas is an
oriented surface.

See more: standard textbooks
Convention: an oriented surface is given by an atlas whose changes of charts all have positive Jacobian determinant; the surface is modelled on the plane, so it has no boundary. -/
class IsOrientedAtlas (M : Type*) [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] : Prop where
  det_pos : ∀ e ∈ atlas (ℝ × ℝ) M, ∀ e' ∈ atlas (ℝ × ℝ) M, ∀ x ∈ (e.symm ≫ₕ e').source,
    0 < (fderiv ℝ (e.symm ≫ₕ e') x).det

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- The differential at `x`, applied to `w`, of a map `f` from a vector space into `M × ℝ`, as a
tangent vector `(ξ₁, ξ₂, τ)` of `M × ℝ`: `(ξ₁, ξ₂)` is the differential of the component of `f`
in the surface `M`, read in the chart of `M` at that point, and `τ` is the derivative of the
height of `f`. -/
def spaceDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : F → M × ℝ) (x w : F) :
    ℝ × ℝ × ℝ :=
  ((mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y).1) x w : ℝ × ℝ).1,
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y).1) x w : ℝ × ℝ).2,
    fderiv ℝ (fun y => (f y).2) x w)

/-- The curve `γ` in `M × ℝ` with framing `ν` is attached by its end `e` to the base `top` of
the square `κ`, at the point of that base with first coordinate `x`: the conditions of
`RibbonGraphB.IsLegAt`, with the differentials of maps into `M × ℝ` in place of derivatives.

The end of the curve is that point. There the curve is tangent to the square and leaves it
across the base, and the framing vector at the end is on the front side of the square, the side
from which the partial derivatives of `κ` and that vector are seen as a right-handed basis, for
the orientation of `M` followed by the direction of growing height. -/
def IsSurfaceLegAt (γ : ℝ → M × ℝ) (ν : ℝ → ℝ × ℝ × ℝ) (κ : ℝ × ℝ → M × ℝ) (e top : Bool)
    (x : ℝ) : Prop :=
  γ (level e) = κ (x, level top) ∧
    (∃ a : ℝ, ∃ b > 0, -outward e • spaceDeriv γ (level e) 1 =
      a • spaceDeriv κ (x, level top) (1, 0) +
        (b * outward top) • spaceDeriv κ (x, level top) (0, 1)) ∧
    0 < det3 (spaceDeriv κ (x, level top) (1, 0)) (spaceDeriv κ (x, level top) (0, 1))
      (ν (level e))

/-- The curve `γ` in `M × ℝ` with framing `ν` ends vertically, by its end `e`, at the height of
the face `top`, over the base point of the tangent vector `ξ` of `M`, with framing vector `ξ`
there: the end of the curve is that point of the face, and for parameters in `[0, 1]` near the
end the curve stays over the same point of `M` and the framing is the constant horizontal
vector `ξ`. -/
def IsSurfaceVerticalEnd (γ : ℝ → M × ℝ) (ν : ℝ → ℝ × ℝ × ℝ) (e top : Bool)
    (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) : Prop :=
  γ (level e) = (ξ.proj, level top) ∧
    ν (level e) = ((ξ.snd : ℝ × ℝ).1, (ξ.snd : ℝ × ℝ).2, 0) ∧
    ∀ᶠ s in 𝓝[Icc 0 1] (level e), (γ s).1 = ξ.proj ∧ ν s = ν (level e)

/-- A `C`-coloured ribbon diagram over `U`, an open subset of the oriented surface `M`, with
bottom `A` and top `B`: a `C`-coloured ribbon graph embedded in `U × [0, 1]`, with points
`(p, t)` of height `t`.

The ribbon `r` is the smooth curve `strand r` on `[0, 1]`, from its bottom base at `0` to its
top base at `1`, with the vectors `framing r` along it, nowhere tangent to it. The coupon `c`
is the smooth immersion `plaque c` of the unit square, from its bottom base `plaque c (x, 0)`
to its top base `plaque c (x, 1)`.

* A coupon is oriented upwards: the height grows along it from bottom base to top base, `up`
  being, as for a ribbon, the direction from bottom base to top base. It may lean, but is
  never level.
* Distinct parameters give distinct points, except the ends of an annulus. A ribbon meets a
  coupon only where its base is attached to a base of the coupon, in the order of `legs`, as
  in `RibbonGraphB.IsSurfaceLegAt`.
* The free bases lie at the heights `0` and `1`, exactly over the points of `A` and `B`, with
  their colour, framing and direction; all else lies over `U` at heights in `(0, 1)`.

See more: cooke-excision-skein-categories p.5
Convention: a ribbon is its core curve with normals to the band on its front side, continuing a coupon's front; maps are restrictions of smooth maps of the line or plane; along an upward coupon height grows from bottom to top base; near a free base a ribbon is vertical, and its point is + when it points up. -/
structure SurfaceDiagram [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
    (U : Opens M) (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) where
  /-- The ribbon graph that is embedded. -/
  graph : RibbonGraphB
  /-- Its colouring. -/
  colouring : graph.Colouring C
  /-- The core curves of the ribbons. -/
  strand (r : Fin graph.ribbons) (s : ℝ) : M × ℝ
  /-- The framing vectors along the ribbons. -/
  framing (r : Fin graph.ribbons) (s : ℝ) : ℝ × ℝ × ℝ
  /-- The squares of the coupons. -/
  plaque (c : Fin graph.coupons) (q : ℝ × ℝ) : M × ℝ
  boundary_covered : ∀ top, ∀ a ∈ (if top then B else A).pts, ∃ b : Fin graph.ribbons × Bool,
    graph.IsFree b ∧ strand b.1 (level b.2) = (a.1.proj, level top)
  plaque_upward (c : Fin graph.coupons) (q : ℝ × ℝ) (hq : q ∈ unitSquare) :
    0 < (spaceDeriv (plaque c) q (0, 1)).2.2
  strand_contMDiff (r : Fin graph.ribbons) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun s => (strand r s).1) ∧
      ContDiff ℝ ∞ fun s => (strand r s).2
  framing_contMDiff (r : Fin graph.ribbons) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (fun s =>
      (⟨(strand r s).1, ((framing r s).1, (framing r s).2.1)⟩ :
        TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) ∧
      ContDiff ℝ ∞ fun s => (framing r s).2.2
  plaque_contMDiff (c : Fin graph.coupons) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun q => (plaque c q).1) ∧
      ContDiff ℝ ∞ fun q => (plaque c q).2
  framing_independent (r : Fin graph.ribbons) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![spaceDeriv (strand r) s 1, framing r s]
  plaque_immersion (c : Fin graph.coupons) (q : ℝ × ℝ) (hq : q ∈ unitSquare) :
    Function.Injective (spaceDeriv (plaque c) q)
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
      List.Forall₂ (fun b x => IsSurfaceLegAt (strand b.1) (framing b.1) (plaque c) b.2 top x)
        (graph.legs c top) xs
  strand_mem (r : Fin graph.ribbons) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (h : ∀ e, graph.IsFree (r, e) → s ≠ level e) :
    (strand r s).1 ∈ U ∧ (strand r s).2 ∈ Ioo (0 : ℝ) 1
  plaque_mem (c : Fin graph.coupons) (q : ℝ × ℝ) (hq : q ∈ unitSquare) :
    (plaque c q).1 ∈ U ∧ (plaque c q).2 ∈ Ioo (0 : ℝ) 1
  free_end (b : Fin graph.ribbons × Bool) (hb : graph.IsFree b) :
    ∃ top, ∃ a ∈ (if top then B else A).pts, colouring.ribbon b.1 = a.2.1 ∧
      a.2.2 = graph.upward b top ∧ IsSurfaceVerticalEnd (strand b.1) (framing b.1) b.2 top a.1

/-- A figure in `M × ℝ`: a set of coloured points with tangent and framing vectors, and a set of
coloured squares. It is the form of `RibbonGraphB.Figure` over a surface. -/
abbrev SurfaceFigure (M : Type*) (C : Type u) [Category.{v} C] :=
  Set ((M × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) × Set ((unitSquare → M × ℝ) × Arrow C)

namespace SurfaceDiagram

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U : Opens M}
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- The set of points of a diagram over a surface: the points of its ribbons and of its
coupons. -/
def support (S : SurfaceDiagram U A B) : Set (M × ℝ) :=
  (⋃ r, S.strand r '' Icc 0 1) ∪ ⋃ c, S.plaque c '' unitSquare

/-- The figure of a diagram over a surface, as `RibbonGraphB.Diagram.figure`: the set of all
`(p, τ, n, X)` such that `p` is a point of a ribbon of colour `X`, the vector `τ` is a positive
multiple of the velocity of the ribbon at `p` in its direction and `n` is a positive multiple of
the framing vector at `p`, up to adding a multiple of the velocity; and the set of the pairs
formed by the embedded square of a coupon and the morphism that colours it. -/
def figure (S : SurfaceDiagram U A B) : SurfaceFigure M C :=
  ({z | ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = (S.strand r s, (a * outward (S.graph.dir r)) • spaceDeriv (S.strand r) s 1,
      b • S.framing r s + c • spaceDeriv (S.strand r) s 1, S.colouring.ribbon r)},
    range fun c => (unitSquare.domRestrict (S.plaque c), Arrow.mk (S.colouring.coupon c)))

end SurfaceDiagram

end RibbonGraphB

end

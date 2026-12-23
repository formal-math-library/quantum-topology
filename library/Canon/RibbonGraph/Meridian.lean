/-
Meridians of the ribbons of a ribbon graph in an oriented 3-manifold.
-/
import Canon.RibbonGraph.InManifold
import Mathlib.Analysis.Complex.Circle

/-!
# Meridians of the edges of a ribbon graph

The edges of a ribbon graph are its ribbons and annuli, each taken as the set of the points of
its core, with its colour.  A meridian of an edge is a small closed curve around it: it bounds a
disc that the graph meets in one point, a point of that edge.  It is oriented by the
right-hand rule with respect to the direction of the edge, so that the intersection number of
the disc with the edge is `+1`.  In a manifold the disc is any embedded disc: the image of the
flat unit disc under an orientation-preserving embedding of a neighbourhood of it.

## Main definitions

* `RibbonGraphB.Diagram.IsMeridianDisc D ρ p u v`: the flat disc with centre `p` and radii `u`,
  `v` is a meridian disc of the ribbon `ρ` of the diagram `D`.
* `RibbonGraphB.InManifold.Drawing.edge P ρ`: the edge of the graph of the drawing `P` drawn by
  the ribbon `ρ` of its diagram.
* `RibbonGraphB.InManifold.IsEdge T e X`: the set `e` of points of a manifold is an edge of the
  ribbon graph `T`, of colour `X`.
* `RibbonGraphB.InManifold.IsMeridian T e μ`: the closed curve `μ` in the complement of the
  ribbon graph `T` of a manifold is a meridian of the edge `e` of `T`.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Manifold

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- The flat disc `{p + x u + y v : x² + y² ≤ 1}` of space is a meridian disc of the ribbon `ρ`
of the diagram `D`: its centre `p` is a point of the ribbon `ρ` other than its two ends, the
disc meets the diagram in that point only, and there the disc, oriented by `(u, v)`, and the
ribbon, with its direction, have intersection number `+1`: the vectors `u`, `v` and the velocity
of the ribbon in its direction form a right-handed basis.  The boundary
`θ ↦ p + cos θ u + sin θ v` of the disc then turns around the ribbon by the right-hand rule. -/
def IsMeridianDisc (D : Diagram A B) (ρ : Fin D.graph.ribbons) (p u v : ℝ × ℝ × ℝ) : Prop :=
  ∃ s ∈ Ioo (0 : ℝ) 1, p = D.strand ρ s ∧
    (∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → p + x • u + y • v ∈ D.support → x = 0 ∧ y = 0) ∧
    0 < det3 u v (outward (D.graph.dir ρ) • deriv (D.strand ρ) s)

end Diagram

namespace InManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- The edge of the graph of the drawing `P` that the ribbon `ρ` of its diagram draws: the set
of the images, under the embedding, of the points of the core of the ribbon, both ends
included. -/
def Drawing.edge (P : Drawing C o) (ρ : Fin P.diagram.graph.ribbons) : Set M :=
  P.chart '' (P.diagram.strand ρ '' Icc 0 1)

/-- The set `e` of points of `M` is an edge of the ribbon graph `T`, coloured by `X`: in a
drawing of `T` it is the image of the core of one ribbon or annulus, with both ends, and `X` is
the colour of that ribbon.  The edges do not depend on the drawing: in a Hausdorff manifold they
are the images of the cores of the ribbons of any one drawing. -/
def IsEdge (T : InManifold C o) (e : Set M) (X : C) : Prop :=
  ∃ (P : Drawing C o) (ρ : Fin P.diagram.graph.ribbons),
    P.graph = T ∧ P.edge ρ = e ∧ P.diagram.colouring.ribbon ρ = X

/-- The closed curve `μ` in the complement of the ribbon graph `T` of `M` is a meridian of the
edge `e` of `T`, oriented so that it bounds a disc whose intersection number with the directed
edge is `+1`.

The disc is embedded in `M`: there is a map `β` of space into `M`, smooth and injective on an
open set `N` that contains the flat unit disc, the points `(x, y, 0)` with `x + i y` in the
closed unit disc of the complex plane, and the differential of `β` at every point of `N` is
invertible and carries the standard orientation of space to the orientation of `M`.  The image
of the flat disc meets the graph only at the image `β 0` of its centre.  This point is a point
of the edge `e` (`RibbonGraphB.InManifold.IsEdge`), and the direction of the edge there is the
image under the differential of `β` of a vector `a` whose third coordinate is positive: the edge
crosses the disc from below to above, so that the disc, oriented by its two coordinates, and
the directed edge have intersection number `+1`.  The curve `μ` is the image of the boundary of
the disc, `μ (x + i y) = β (x, y, 0)`.

See more: bcgp-non-semisimple-tqft p.8
See more: costantino-geer-patureau-surgery-non-semisimple p.10
Convention: a meridian is a closed curve, not a homology class: the boundary of a smoothly embedded disc that meets the graph once, at a point of the edge, oriented by the right-hand rule for the direction of the edge (intersection number `+1` of disc and edge); an edge is a ribbon or annulus of the graph, given by the set of points of its core. -/
def IsMeridian (T : InManifold C o) (e : Set M) (μ : C(Circle, ↥(T.support)ᶜ)) : Prop :=
  ∃ (N : Set (ℝ × ℝ × ℝ)) (β : ℝ × ℝ × ℝ → M), IsOpen N ∧
    (∀ w ∈ Metric.closedBall (0 : ℂ) 1, (w.re, w.im, 0) ∈ N) ∧
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ β N ∧ InjOn β N ∧
    (∀ p ∈ N,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o β p) ∧
    (∀ w ∈ Metric.closedBall (0 : ℂ) 1, β (w.re, w.im, 0) ∈ T.support → w = 0) ∧
    (∃ (X : C) (a : ℝ × ℝ × ℝ) (ν : TangentSpace I (β 0)), T.IsEdge e X ∧ β 0 ∈ e ∧
      0 < a.2.2 ∧
      (⟨β 0, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I β 0 a, ν, X⟩ :
        Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ T.strands) ∧
    ∀ z : Circle, (μ z : M) = β ((z : ℂ).re, (z : ℂ).im, 0)

end InManifold

end RibbonGraphB

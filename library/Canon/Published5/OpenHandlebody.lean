/-
Embeddings of the open 4-dimensional handlebody of a framed link with dotted components.
-/
import Canon.HandleCalculus.KirbyDiagram

/-!
# Embeddings of open handlebodies

A Kirby diagram whose dotted circles are in standard position gives a handlebody: the 4-ball with
a neighbourhood of a flat disc removed for every dotted circle, which amounts to attaching
1-handles, and with a 2-handle `D² × D²` attached along every other component, according to its
framing.  Its interior is exhibited in a space or in an oriented 4-manifold by a map of the ball
and one map of each 2-handle.

## Main definitions

* `Published5.StandardDiagram`: Kirby diagrams in standard position, with the solid tori along
  which the handles are attached or removed.
* `Published5.StandardDiagram.openHandlebody`: the interior of the handlebody.
* `Published5.StandardDiagram.IsOpenHandlebodyEmbedding`: maps that exhibit it in a space.
* `Published5.StandardDiagram.handlebodyImage`: the part of the space that it fills.
* `Published5.StandardDiagram.IsHandlebodyEmbedding`: maps that exhibit it, with its smooth
  structure and orientation, in an oriented 4-manifold.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Published5

/-- A Kirby diagram in **standard position**, with the solid tori along which its handles are
attached or removed.  In the coordinates `(z, w)` of `ℝ⁴ = ℂ²` the ball contains disjoint flat discs
`{w = centre i}`, one for each dot.  The solid tori are disjoint; that of a dotted circle is the
round neighbourhood `{‖w - centre i‖ ≤ radius}` of the boundary of its disc, and that of any other
component is parametrised by `S¹ × D²` so that the parallel `S¹ × {1}` links the component as many
times as the framing says.

Original citation: Gompf, Stipsicz, 4-Manifolds and Kirby Calculus.
See more: standard notion (Horvat–Jabłonowski, On 4-dimensional 3-handle attachments, arXiv:2510.20282, §3.1)
Convention: every diagram is isotopic to one in standard position; a dotted circle may be any core curve of its round solid torus, which is isotopic to the boundary of the disc; the 2-handles, one for each component without a dot, are numbered in some order; components are oriented, which changes neither framings nor the handlebody. -/
structure StandardDiagram extends HandleCalculus.KirbyDiagram where
  /-- Disjoint solid tori around the components, with coordinates. -/
  tube : Knot.Tube link.toLink
  /-- The second coordinate of the flat disc of a dotted circle. -/
  centre : dotted → ℂ
  /-- The radius of the solid tori of the dotted circles. -/
  radius : ℝ
  /-- The removed discs are disjoint and lie in the open unit disc. -/
  isDotConfiguration : Kirby.IsDotConfiguration (Set.range centre) radius
  /-- The solid torus of a dotted circle is round. -/
  tube_dotted : ∀ i : dotted, tube i '' (Set.univ ×ˢ closedBall (0 : ℂ) 1) =
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ‖Kirby.secondCoord x - centre i‖ ≤ radius}
  /-- The solid torus of any other component is parametrised according to the framing. -/
  linkingNumber_tube : ∀ i ∉ dotted, (tube.corePair i).sphereLinkingNumber 0 1 = link.framing i
  /-- The number of 2-handles. -/
  numHandles : ℕ
  /-- The component along which a 2-handle is attached. -/
  component : Fin numHandles ↪ Fin numComponents
  /-- There is one 2-handle for each component without a dot. -/
  range_component : Set.range component = dottedᶜ

namespace StandardDiagram

variable (X : StandardDiagram)

/-- The attaching map `S¹ × D² → S³` of the 2-handle `j`. -/
def attachingMap (j : Fin X.numHandles) :
    Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Kirby.attachingMap X.tube (X.component j)

/-- The **open handlebody** of a diagram, the interior of its handlebody: the 4-ball with the
neighbourhoods of the flat discs removed and with the 2-handles attached, without its boundary.  It
is made of the interior of the hollow ball, of the open solid tori along which the 2-handles are
attached, and of the points `(a, b)` of the 2-handles with `‖b‖ < 1`.

Original citation: Gompf, Stipsicz, 4-Manifolds and Kirby Calculus.
See more: standard notion (Horvat–Jabłonowski, On 4-dimensional 3-handle attachments, arXiv:2510.20282, §3.1)
Convention: a topological space, part of the ball with the 2-handles attached. -/
def openHandlebody : Set (Kirby.Trace X.attachingMap) :=
  Kirby.Trace.hollow X.attachingMap (Set.range X.centre) X.radius \
    Kirby.Trace.hollowBoundary X.attachingMap (Set.range X.centre) X.radius

/-- The maps `g` of the ball and `η j` of the 2-handles **exhibit the interior of the handlebody**
in the space `W`: together they are a homeomorphism of the interior of the handlebody onto an open
set of `W`.

Original citation: Gompf, Stipsicz, 4-Manifolds and Kirby Calculus.
See more: standard notion (Horvat–Jabłonowski, On 4-dimensional 3-handle attachments, arXiv:2510.20282, §3.1)
Convention: the maps are total functions; only their values at points of the interior of the handlebody matter. -/
def IsOpenHandlebodyEmbedding {W : Type*} [TopologicalSpace W] (g : EuclideanSpace ℝ (Fin 4) → W)
    (η : Fin X.numHandles → ℂ × ℂ → W) : Prop :=
  ∃ φ : X.openHandlebody → W, Topology.IsOpenEmbedding φ ∧
    (∀ (x : X.openHandlebody) (p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Kirby.Trace.ball X.attachingMap p = x → g p = φ x) ∧
    ∀ (x : X.openHandlebody) (j : Fin X.numHandles)
      (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1),
      Kirby.Trace.handle X.attachingMap j q = x → η j (q.1, q.2) = φ x

/-- The part of the space `W` filled by the interior of the handlebody under the maps `g` of the
ball and `η j` of the 2-handles. -/
def handlebodyImage {W : Type*} (g : EuclideanSpace ℝ (Fin 4) → W)
    (η : Fin X.numHandles → ℂ × ℂ → W) : Set W :=
  {y | (∃ p, Kirby.Trace.ball X.attachingMap p ∈ X.openHandlebody ∧ g p = y) ∨
    ∃ j q, Kirby.Trace.handle X.attachingMap j q ∈ X.openHandlebody ∧ η j (q.1, q.2) = y}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W]

/-- The maps `g` of the ball and `η j` of the 2-handles **exhibit the interior of the handlebody**
in the oriented 4-manifold `(W, o)`: together they are a homeomorphism onto an open set, each is a
local diffeomorphism, up to the boundary spheres and solid tori along which the ball and the
2-handles are glued, and `g` preserves orientation.

Original citation: Gompf, Stipsicz, 4-Manifolds and Kirby Calculus.
See more: standard notion (Horvat–Jabłonowski, On 4-dimensional 3-handle attachments, arXiv:2510.20282, §3.1)
Convention: the ball has the orientation of `ℝ⁴`; since the handlebody is connected, it fixes the orientation of the 2-handles; `W` need not be Hausdorff, and the derivatives force its dimension to be 4. -/
structure IsHandlebodyEmbedding (o : Manifold.Orientation I W) (g : EuclideanSpace ℝ (Fin 4) → W)
    (η : Fin X.numHandles → ℂ × ℂ → W) : Prop where
  /-- The maps are a homeomorphism onto an open set. -/
  isOpenHandlebodyEmbedding : X.IsOpenHandlebodyEmbedding g η
  /-- The map of the ball is a local diffeomorphism. -/
  ball : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
    Kirby.Trace.ball X.attachingMap p ∈ X.openHandlebody →
      Kirby.IsLocalDiffeomorphWithinAt I g (closedBall 0 1) p
  /-- The maps of the 2-handles are local diffeomorphisms. -/
  handle : ∀ (j : Fin X.numHandles) (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1),
    Kirby.Trace.handle X.attachingMap j q ∈ X.openHandlebody →
      Kirby.IsLocalDiffeomorphWithinAt I (η j) (closedBall 0 1 ×ˢ closedBall 0 1) (q.1, q.2)
  /-- The map of the ball preserves orientation. -/
  preservesAt : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
    ‖(p : EuclideanSpace ℝ (Fin 4))‖ < 1 → Kirby.Trace.ball X.attachingMap p ∈ X.openHandlebody →
      (Manifold.Orientation.euclidean 4).PreservesAt o g p

end StandardDiagram

end Published5

end

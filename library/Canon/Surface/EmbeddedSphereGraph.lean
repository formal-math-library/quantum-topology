/-
Graphs embedded in the round 2-sphere, their faces and face-tracing permutations.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Graphs embedded in the sphere

A graph on the unit sphere of `ℝ³` is given by its darts: each edge has two, one leaving each of
its ends. The edges are smooth arcs, and about every vertex there is an oriented coordinate disc
in which they are radii. The cyclic order of the radii is the rotation of the graph.

## Main definitions

* `Surface.EmbeddedSphereGraph V D`: a graph with vertices `V` and darts `D` in the sphere.
* `Surface.EmbeddedSphereGraph.faces`: the components of the complement.
* `Surface.EmbeddedSphereGraph.face`: the face beside a dart.
* `Surface.EmbeddedSphereGraph.faceStep`: the permutation that traces the boundaries of the faces.
-/

noncomputable section

open Set Metric Real

namespace Surface

/-- The orientation determinant of a map of the plane into space: the triple product of the value
and the two partial derivatives. For a map into the unit sphere it is positive where the map
preserves the orientation of the sphere by the outward normal. -/
def tripleProduct (g : ℂ → EuclideanSpace ℝ (Fin 3)) (w : ℂ) : ℝ :=
  Matrix.det (Matrix.of ![⇑(g w), ⇑(fderiv ℝ g w 1), ⇑(fderiv ℝ g w Complex.I)])

/-- A **graph embedded in the 2-sphere**, with vertices `V` and darts `D`. A dart is an edge
together with one of its ends, from which the arc of the dart starts; `flip` gives the other
dart of the same edge, whose arc runs backwards. The open edges are pairwise disjoint, injective,
continuously differentiable and regular. Every vertex is the centre of an orientation-preserving
smooth coordinate disc; the discs of distinct vertices are disjoint, and in such a disc the graph
consists of the radii in the directions of the darts at the vertex, each an initial piece of the
arc of its dart. The rotation takes a dart to the next one anticlockwise.

Original citation: Mohar, Thomassen, Graphs on Surfaces.
See more: Erickson, One-Dimensional Computational Topology, Surface Maps; Erickson, One-Dimensional
Computational Topology, notes 9: Planar Graphs
Convention: tame edges (C¹, regular inside, straight near vertices in suitable coordinates), unoriented, with two darts as directions; loops, multiple edges allowed; finiteness assumed where used; sphere oriented by outward normal; values outside the discs and unit interval play no part. -/
structure EmbeddedSphereGraph (V D : Type*) where
  /-- The coordinate disc about a vertex, which is at the centre. -/
  chart : V → ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  contDiffOn_chart : ∀ v, ContDiffOn ℝ (⊤ : ℕ∞)
    (fun w => (chart v w : EuclideanSpace ℝ (Fin 3))) (ball 0 1)
  injOn_chart : ∀ v, InjOn (chart v) (ball 0 1)
  tripleProduct_pos : ∀ v, ∀ w ∈ ball (0 : ℂ) 1,
    0 < tripleProduct (fun z => (chart v z : EuclideanSpace ℝ (Fin 3))) w
  disjoint_chart : Pairwise fun v v' => Disjoint (chart v '' ball 0 1) (chart v' '' ball 0 1)
  /-- The vertex at which a dart starts. -/
  base : D → V
  /-- The direction in which a dart leaves its vertex. -/
  direction : D → Circle
  direction_injective : ∀ {d e}, base d = base e → direction d = direction e → d = e
  /-- The other dart of the same edge. -/
  flip : Equiv.Perm D
  flip_flip : ∀ d, flip (flip d) = d
  flip_ne : ∀ d, flip d ≠ d
  /-- The next dart anticlockwise at the same vertex. -/
  rotation : Equiv.Perm D
  base_rotation : ∀ d, base (rotation d) = base d
  rotation_next : ∀ d, ∃ θ ∈ Ioc 0 (2 * π), direction (rotation d) = Circle.exp θ * direction d ∧
    ∀ e, base e = base d → ∀ φ ∈ Ioo 0 θ, direction e ≠ Circle.exp φ * direction d
  /-- The edge of a dart, run from the start of the dart. -/
  arc : D → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  continuousOn_arc : ∀ d, ContinuousOn (arc d) (Icc 0 1)
  contDiffOn_arc : ∀ d,
    ContDiffOn ℝ 1 (fun t => (arc d t : EuclideanSpace ℝ (Fin 3))) (Ioo 0 1)
  deriv_arc_ne_zero : ∀ d, ∀ t ∈ Ioo (0 : ℝ) 1,
    deriv (fun t => (arc d t : EuclideanSpace ℝ (Fin 3))) t ≠ 0
  arc_zero : ∀ d, arc d 0 = chart (base d) 0
  arc_flip : ∀ d, ∀ t ∈ Icc (0 : ℝ) 1, arc (flip d) t = arc d (1 - t)
  eq_of_arc_eq : ∀ {d e s t}, s ∈ Ioo (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 → arc d s = arc e t →
    e = d ∧ t = s ∨ e = flip d ∧ t = 1 - s
  exists_radius : ∀ d, ∃ s ∈ Ioc (0 : ℝ) 1, arc d '' Ioo 0 s =
    (fun r : ℝ => chart (base d) ((r : ℂ) * (direction d : ℂ))) '' Ioo 0 1
  mem_radius : ∀ v, ∀ w ∈ ball (0 : ℂ) 1, ∀ d, ∀ t ∈ Ioo (0 : ℝ) 1, chart v w = arc d t →
    ∃ e, base e = v ∧ ∃ r ∈ Ioo (0 : ℝ) 1, w = (r : ℂ) * (direction e : ℂ)

namespace EmbeddedSphereGraph

variable {V D : Type*} (G : EmbeddedSphereGraph V D)

/-- The point set of a graph: its vertices and its open edges. -/
def carrier : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  range (fun v => G.chart v 0) ∪ ⋃ d, G.arc d '' Ioo 0 1

/-- The **faces** of an embedded graph: the connected components of its complement in the
sphere.

Original citation: Mohar, Thomassen, Graphs on Surfaces.
See more: Erickson, One-Dimensional Computational Topology (CS 598 JGE, 2023), Surface Maps, opening
paragraph; 'Surfaces, Polygonal Schemata, and Cellular Embeddings'; Di Giacomo, Liotta,
Montecchiani, Sketched representations and orthogonal planarity of bounded treewidth graphs,
arXiv:1908.05015
Convention: a face is an open component and need not be a disc, as the graph need not be connected. -/
def faces : Set (Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
  connectedComponentIn G.carrierᶜ '' G.carrierᶜ

/-- The angle from a dart to the next one anticlockwise at its vertex, a whole turn if the dart is
alone there. -/
def gap (d : D) : ℝ :=
  toIocMod two_pi_pos 0 (Complex.arg ((G.direction (G.rotation d) : ℂ) / G.direction d))

/-- The **face beside a dart**: the component of the complement that contains the sector which
follows the dart anticlockwise at its vertex, so it lies to the left of the dart.

Original citation: Mohar, Thomassen, Graphs on Surfaces.
See more: Erickson, One-Dimensional Computational Topology, Surface Maps; Erickson, One-Dimensional
Computational Topology, notes 9: Planar Graphs
Convention: the side taken is the left one, seen along the dart from outside the sphere. -/
def face (d : D) : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  connectedComponentIn G.carrierᶜ
    (G.chart (G.base d) (((1 / 2 : ℝ) : ℂ) * ((Circle.exp (G.gap d / 2) * G.direction d :) : ℂ)))

/-- The **face-tracing permutation**: from a dart to the dart that follows it along the boundary of
the face on its left, found at the other end of its edge one place clockwise.

Original citation: Mohar, Thomassen, Graphs on Surfaces.
See more: Erickson, One-Dimensional Computational Topology (CS 598 JGE, 2023), Surface Maps, opening
paragraph; 'Surfaces, Polygonal Schemata, and Cellular Embeddings'; Di Giacomo, Liotta,
Montecchiani, Sketched representations and orthogonal planarity of bounded treewidth graphs,
arXiv:1908.05015
Convention: faces are traced with the face on the left, so the step is the inverse rotation after the flip. -/
def faceStep : Equiv.Perm D :=
  G.rotation.symm * G.flip

end EmbeddedSphereGraph

end Surface

end

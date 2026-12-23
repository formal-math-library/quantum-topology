import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.Separation.Hausdorff

/-!
# Ribbon graphs in a surface

A ribbon graph is a surface with boundary that is made of closed discs, one for every vertex of a
finite graph, and of bands, one for every edge. A band is a disc too, and it is glued to the discs
of the vertices of its edge along two opposite sides. Loops and parallel edges are allowed. Here the
surface lies in a given space, for example in another surface.

## Main definitions

* `Published2.BandGraph V E S`: ribbon graphs in `S` with the vertices `V` and the edges `E`.
* `Published2.BandGraph.surface G`: the union of the discs and bands.
-/

open Set Metric

namespace Published2

/-- A *ribbon graph* in the Hausdorff space `S`, with the finite sets `V` of vertices and `E` of
edges. Every vertex is a closed disc in `S`, given as the image of the square `[-1, 1] × [-1, 1]`,
and every edge is a band, the image of `[0, 1] × [-1, 1]`. The discs of the vertices are disjoint,
and so are the bands. A band meets the discs exactly in its two ends, the sides `0 × [-1, 1]` and `1
× [-1, 1]`, each of which is a segment on the boundary of one disc.

Original citation: Ellis-Monaghan, Moffatt, Graphs on Surfaces.
See more: Chmutov, Topological Tutte polynomial, arXiv:1708.08132, Definition 2.1; Moffatt, Unsigned
state models for the Jones polynomial, arXiv:0710.4152; Chmutov and Pak, The Kauffman bracket of
virtual links and the Bollobás-Riordan polynomial, arXiv:math/0609012
Convention: the discs are parametrised, so that an edge has a direction, and the graph lies in a space, which can be its own surface. -/
structure BandGraph (V E S : Type*) [TopologicalSpace S] [T2Space S] where
  /-- There are finitely many vertices. -/
  finite_vertices : Finite V
  /-- There are finitely many edges. -/
  finite_edges : Finite E
  /-- The vertex at the beginning, `false`, and at the end, `true`, of an edge. -/
  ends : E → Bool → V
  /-- The parametrisation of the disc of a vertex by the square. -/
  disc : V → ℝ × ℝ → S
  /-- The parametrisation of the band of an edge by `[0, 1] × [-1, 1]`. -/
  band : E → ℝ × ℝ → S
  /-- The parametrisations of the discs are continuous. -/
  continuousOn_disc : ∀ v, ContinuousOn (disc v) (closedBall 0 1)
  /-- The parametrisations of the bands are continuous. -/
  continuousOn_band : ∀ e, ContinuousOn (band e) (Icc 0 1 ×ˢ Icc (-1) 1)
  /-- The discs are embedded and disjoint. -/
  disc_injective : ∀ v v', ∀ p ∈ closedBall (0 : ℝ × ℝ) 1, ∀ p' ∈ closedBall (0 : ℝ × ℝ) 1,
    disc v p = disc v' p' → v = v' ∧ p = p'
  /-- The bands are embedded and disjoint. -/
  band_injective : ∀ e e', ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
    ∀ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, band e p = band e' p' → e = e' ∧ p = p'
  /-- The two ends of a band lie in the discs of the two vertices of its edge. -/
  band_end_mem : ∀ e b, ∀ s ∈ Icc (-1 : ℝ) 1,
    band e (if b then 1 else 0, s) ∈ disc (ends e b) '' closedBall 0 1
  /-- A common point of a band and a disc lies on an end of the band and on the boundary of the
  disc. -/
  attach : ∀ e v, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ q ∈ closedBall (0 : ℝ × ℝ) 1,
    band e p = disc v q → (p.1 = 0 ∨ p.1 = 1) ∧ ‖q‖ = 1

/-- The surface with boundary that a ribbon graph is: the union of its discs and bands.

Original citation: Ellis-Monaghan, Moffatt, Graphs on Surfaces.
See more: Chmutov, Topological Tutte polynomial, arXiv:1708.08132, Definition 2.1; Moffatt, Unsigned
state models for the Jones polynomial, arXiv:0710.4152; Chmutov and Pak, The Kauffman bracket of
virtual links and the Bollobás-Riordan polynomial, arXiv:math/0609012 -/
def BandGraph.surface {V E S : Type*} [TopologicalSpace S] [T2Space S] (G : BandGraph V E S) :
    Set S :=
  (⋃ v, G.disc v '' closedBall 0 1) ∪ ⋃ e, G.band e '' (Icc 0 1 ×ˢ Icc (-1) 1)

end Published2

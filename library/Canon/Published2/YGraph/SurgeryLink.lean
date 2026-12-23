/-
Families of disjoint Y-graphs in a 3-manifold and the framed links along which one does surgery.
-/
import Canon.Manifold3.FiniteType

/-!
# Y-links and their surgery links

A Y-graph is an embedded graph with one trivalent node and three loops, given here as a clasper
with one node and three leaves.  Surgery on it is surgery on a framed link with six components in
a neighbourhood of the graph.  The standard Y-graph lies flat in a plane, and its framed link is
written down once; the framed link of any other Y-graph is the image of this one.

## Main definitions

* `Published2.YGraph.standardTube`: the six framed solid tori of the standard Y-graph.
* `Published2.YGraph.IsYLink`: a finite family of disjoint Y-graphs.
* `Published2.YGraph.IsSurgeryLink`: the framed link of such a family.
-/

open Clasper

namespace Published2.YGraph

/-- The framed link with six components of the *standard Y-graph*.  This graph lies in the plane of
height `0` of the space `ℝ × ℂ`, whose points are a height and a point of the plane: the node is at
the origin, and from it three edges lead in the directions `1`, `e^{2πi/3}` and `e^{4πi/3}` to three
loops.

The map `standardTube x` parametrises a solid torus around the component `x`.  The component is the
core `t ↦ standardTube x (t, 0)`, for `t` modulo `2π`, and the parallel `t ↦ standardTube x (t, 1)`
is its framing.  Two components belong to the edge `k`: `(k, true)` runs along the loop at the end
of the edge, and `(k, false)` runs along the edge and around the node, and is clasped once with
`(k, true)`.  The three components `(k, false)` are Borromean rings.  All framings are zero: over
the plane, each component is a circle, and its parallel is a larger circle with the same centre.

See more: ggp-calculus-clovers-finite p.3
Convention: which of the two mirror images of the figure is meant is fixed by the heights in `Clasper.stdTube`, as for every clasper of this library. -/
noncomputable def standardTube (x : Fin 3 × Bool) (p : ℝ × ℂ) : ℝ × ℂ :=
  slotRot x.1 (if x.2 then stdFlip false (stdTube p) else stdTube p)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M} {ι : Type*}

/-- The family `G` of graph claspers in an oriented manifold is a **Y-link**: there are finitely
many of them, each is a Y-graph, and they are pairwise disjoint.

See more: ggp-calculus-clovers-finite p.4 -/
def IsYLink (G : ι → GraphClasper o γ) : Prop :=
  Finite ι ∧ (∀ i, (G i).IsYGraph) ∧ Pairwise fun i j => Disjoint (G i).carrier (G j).carrier

/-- The solid tori `κ i x` are the **framed link of the Y-link** `G`, along which one does surgery:
for each Y-graph `G i` they are the image of the framed link of the standard Y-graph in a
neighbourhood `U i` of `G i`, and the neighbourhoods of different members are disjoint.

See more: ggp-calculus-clovers-finite p.3 ; ggp-calculus-clovers-finite p.4
Convention: the framed link is given by solid tori around its components, each framed by its parallel; two of them belong to each edge of each Y-graph, so a Y-link with `n` members has `6n`. -/
def IsSurgeryLink (G : ι → GraphClasper o γ)
    (κ : ∀ i, Fin (G i).numEdges × Bool → ℝ × ℂ → M) : Prop :=
  IsYLink G ∧ ∃ U : ι → Set M, (∀ i, (G i).IsSurgeryTube (U i) (κ i)) ∧
    Pairwise fun i j => Disjoint (U i) (U j)

end Published2.YGraph

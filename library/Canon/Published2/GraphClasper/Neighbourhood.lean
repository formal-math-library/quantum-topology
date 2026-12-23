/-
Regular neighbourhoods of graph claspers.
-/
import Canon.Clasper.Graph

/-!
# Regular neighbourhoods of graph claspers

Surgery on a graph clasper takes place in a small regular neighbourhood of its surface.  An atlas of
star charts thickens the leaves, disk-leaves, nodes and edges, and so gives such a neighbourhood.

## Main definitions

* `Published2.GraphClasper.IsRegularNeighbourhood G N`: the set `N` is a regular neighbourhood of
  the graph clasper `G`.
-/

open scoped Manifold ContDiff

namespace Published2.GraphClasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- The set `N` is a **regular neighbourhood** `N_G` of the graph clasper `G`: for some atlas of
star charts of `G` it is the union of the thickened constituents and edges, that is, of the images
of the domains of the charts.  It is an open set that contains the surface of `G`, and the link
meets it in short segments across the disk-leaves only.

See more: habiro-claspers p.11
Convention: the neighbourhood is open, the interior of the handlebody of the source; there are such neighbourhoods inside every open set that contains the surface. -/
def IsRegularNeighbourhood (G : Clasper.GraphClasper o γ) (N : Set M) : Prop :=
  ∃ (ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool) (twist : Fin G.numEdges → Bool)
      (χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M),
    Clasper.IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ ∧
      N = ⋃ c, χ c '' Clasper.chartDomain c

end Published2.GraphClasper

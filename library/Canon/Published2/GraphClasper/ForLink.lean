/-
Surfaces that are graph claspers for several links.
-/
import Canon.Clasper.Graph

/-!
# Claspers for a link

A graph clasper is a surface, cut into leaves, disk-leaves, nodes and edges, together with a link
that avoids it but for the disk-leaves, which the link may cross.  The type
`Clasper.GraphClasper o γ` has the link `γ` in it.  The same surface may be a clasper for other
links.

## Main definitions

* `Published2.GraphClasper.IsFor G γ'`: the surface of the graph clasper `G` is a clasper for `γ'`.
-/

open scoped Manifold ContDiff

namespace Published2.GraphClasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- The surface of the graph clasper `G`, with its leaves, disk-leaves, nodes and edges, is a
**clasper for** the set `γ'`, in the source a link: `γ'` misses the leaves, the nodes and the edges,
and it crosses the disk-leaves transversally, in finitely many interior points.

As in the definition of graph claspers this is said by an atlas of star charts: the pieces of `G`
have an atlas in which `γ'` runs through the charts of the disk-leaves in vertical segments over
finitely many points, and avoids the other charts.

See more: habiro-claspers p.10
Convention: the clasper `G` comes with a set `γ` of its own, which plays no part; it is empty for a clasper without a link. -/
def IsFor (G : Clasper.GraphClasper o γ) (γ' : Set M) : Prop :=
  ∃ (ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool) (twist : Fin G.numEdges → Bool)
      (χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M),
    Clasper.IsAtlas o γ' G.leaf G.diskLeaf G.node G.edge ends twist χ

end Published2.GraphClasper

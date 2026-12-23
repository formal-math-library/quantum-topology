/-
The internal degree of a graph clasper.
-/
import Canon.Clasper.Graph

/-!
# The internal degree of a graph clasper

## Main definitions

* `Published2.GraphClasper.internalDegree G`: the number of nodes of the graph clasper `G`.
-/

open scoped Manifold

namespace Published2.GraphClasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- The **internal degree** of a graph clasper: the number of its nodes.  The leaves and the
disk-leaves are not counted.  For the connected graph claspers without disk-leaves that have a node
this is the `A`-degree.

See more: chm-functorial-lmo-invariant p.39
See more: habiro-claspers p.73
Convention: the graph claspers of the sources have no disk-leaves; here they may have some. -/
def internalDegree (G : Clasper.GraphClasper o γ) : ℕ :=
  G.numNodes

end Published2.GraphClasper

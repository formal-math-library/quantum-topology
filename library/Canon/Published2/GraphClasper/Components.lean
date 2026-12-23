/-
The components of a graph clasper that lie in a set.
-/
import Canon.Lemmas.Links2.Clasper.ComponentIndices

/-!
# Unions of components of a graph clasper

A graph clasper need not be connected, and some of its components form a graph clasper of their own.

## Main definition

* `Published2.GraphClasper.componentsIn G U`: the components of the graph clasper `G` that lie in
  `U`.
-/

open scoped Manifold

noncomputable section

namespace Published2.GraphClasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- The **components of the graph clasper `G` that lie in the set `U`**, together a graph clasper.
Its surface consists of the connected components of the surface of `G` that are subsets of `U`, and
its leaves, disk-leaves, nodes and edges are those of `G` on this surface, in the same order.  If
`U` is a connected component of the surface, this is a component of `G`.

See more: habiro-claspers p.11
Convention: the source names single components; here any number of them may lie in `U`. -/
def componentsIn (G : Clasper.GraphClasper o γ) (U : Set M) : Clasper.GraphClasper o γ :=
  let P (x : M) : Prop := connectedComponentIn G.carrier x ⊆ U
  { numLeaves := (indices P G.leaf).card
    numDiskLeaves := (indices P G.diskLeaf).card
    numNodes := (indices P G.node).card
    numEdges := (indices P G.edge).card
    leaf := G.leaf ∘ (indices P G.leaf).orderEmbOfFin rfl
    diskLeaf := G.diskLeaf ∘ (indices P G.diskLeaf).orderEmbOfFin rfl
    node := G.node ∘ (indices P G.node).orderEmbOfFin rfl
    edge := G.edge ∘ (indices P G.edge).orderEmbOfFin rfl
    exists_atlas' := exists_isAtlas_indices G fun x y hy => by
      simp [P, connectedComponentIn_eq hy] }

end Published2.GraphClasper

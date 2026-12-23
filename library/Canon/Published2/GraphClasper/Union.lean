/-
The union of two disjoint graph claspers.
-/
import Canon.Lemmas.Links2.Clasper.DisjointAtlas

/-!
# Unions of graph claspers

Two disjoint graph claspers for the same link form together a graph clasper for this link.  Surgery
on the union amounts to surgery on the one clasper followed by surgery on the other.

## Main definition

* `Published2.GraphClasper.union G₁ G₂ h`: the union of two disjoint graph claspers.
-/

open scoped Manifold

noncomputable section

namespace Published2.GraphClasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- The **union** `G₁ ∪ G₂` of two disjoint graph claspers for the same set `γ`, in the source a
link: the graph clasper whose leaves, disk-leaves, nodes and edges are those of `G₁`, followed by
those of `G₂`.

See more: habiro-claspers p.48
Convention: the source forms the union of any finite number of disjoint claspers; here there are two, and they have no boxes. -/
def union [T2Space M] (G₁ G₂ : Clasper.GraphClasper o γ) (h : Disjoint G₁.carrier G₂.carrier) :
    Clasper.GraphClasper o γ :=
  G₁.sum G₂ (exists_isSurgeryTube_disjoint h)

end Published2.GraphClasper

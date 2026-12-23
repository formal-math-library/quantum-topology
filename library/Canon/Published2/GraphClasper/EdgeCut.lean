/-
Cutting an edge of a graph clasper.
-/
import Canon.Lemmas.Links2.Clasper.EdgeCut

/-!
# Cutting an edge of a graph clasper

An edge of a graph clasper can be replaced by two edges that end in a pair of clasped leaves.  This does not
change the result of surgery.

## Main definition

* `Published2.GraphClasper.IsEdgeCut G k G'`: the graph clasper `G'` results from `G` by cutting the edge `k`.
-/

open Clasper Set
open scoped Manifold ContDiff

namespace Published2.GraphClasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- The graph clasper `G'` is obtained from `G` by **cutting the edge** `k`: instead of this edge it has two
edges, which lead from the two ends of the old one to two new leaves, and the new leaves are clasped like the
components of a Hopf link.  All other leaves, disk-leaves, nodes and edges are those of `G`.

The picture lies in a box of `ℝ × ℂ` that `Φ` embeds smoothly, with its orientation, in the interior of the
3-manifold, as a neighbourhood of the edge `k`.  The box misses `γ`, in the source a link, and between the ends
of the edge it contains nothing else of `G`.

See more: habiro-claspers p.14 ; habiro-claspers p.15
Convention: a relation, since the source fixes the result up to isotopy only; the sense of the clasp, given by a figure in the source, is the one for which the cut does not change the result of surgery. -/
def IsEdgeCut (G : Clasper.GraphClasper o γ) (k : Fin G.numEdges) (G' : Clasper.GraphClasper o γ) : Prop :=
  ∃ Φ : ℝ × ℂ → M, ContMDiffOn 𝓘(ℝ, ℝ × ℂ) I ∞ Φ cutBox ∧ InjOn Φ cutBox ∧
    (∀ p ∈ cutBox, Φ p ∈ I.interior M ∧ stdOr.PreservesAt o Φ p ∧ Φ p ∉ γ) ∧
    Φ '' longBand = G.edge k ∧
    (∀ p ∈ innerBox, Φ p ∈ G.carrier → p ∈ longBand) ∧
    range G'.leaf = range G.leaf ∪ range (fun b => Φ ∘ clasped b '' stdAnnulus) ∧
    range G'.diskLeaf = range G.diskLeaf ∧ range G'.node = range G.node ∧
    range G'.edge = range G.edge \ {G.edge k} ∪ range (fun b => Φ ∘ clasped b '' stdBand)

end Published2.GraphClasper

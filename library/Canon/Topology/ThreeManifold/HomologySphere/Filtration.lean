import Canon.Topology.ThreeManifold.HomologySphere.FiniteType
import Canon.Topology.Knot.Clasper.Basic

open Set Topology unitInterval Manifold

noncomputable section

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace Clasper

variable [IsManifold 𝓜 ((⊤ : ℕ∞) : WithTop ℕ∞) M] {P : LinkPattern 𝓜 M} {γ : P.Link}
  (G : Clasper γ)

/-- `G` is a collection of disjoint Y-graphs (Figure 11): every edge joins a node to a leaf.
See more: ohtsuki-problems-invariants, §10.2, prose, Figure 11.
Catalogue: qt-def-y-graph-clasper. -/
def IsYGraphs : Prop :=
  (∀ c, G.kind c = .node ∨ G.kind c = .leaf) ∧
    ∀ e, ∃ b, G.kind (G.target (e, b)) = .node ∧ G.kind (G.target (e, !b)) = .leaf

/-- The nodes of `G`; for a collection of Y-graphs, its Y-graphs.
See more: ohtsuki-problems-invariants, §10.2, prose, Figure 11.
Catalogue: qt-def-y-graph-clasper. -/
def nodes : Finset G.Constituent := Finset.univ.filter fun c => G.kind c = .node

end Clasper


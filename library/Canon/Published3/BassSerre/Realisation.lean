/-
Graphs of groups as quotients of a group that acts on a graph.
-/
import Canon.Lemmas.Links3.BassSerre.TreeStabilizer
import Canon.Lemmas.Links3.BassSerre.VertexGroup
import Canon.Published3.BassSerre.QuotientLift

/-!
# Realisations of graphs of groups

A graph of groups is realised by a group that acts on a graph if it is isomorphic to the quotient
graph of groups of the action.  The fundamental group realises a graph of groups by its action on
the Bass–Serre tree.

## Main definitions

* `Published3.BassSerre.Realisation Γ T G X`: the realisations of `Γ` by `G` acting on `X`.
* `Published3.BassSerre.treeRealisation`: the realisation by the fundamental group.
-/

universe u

namespace Published3.BassSerre

/-- A **realisation** of the graph of groups `Γ` by a group `G` that acts without inversion on the
graph `X`: an isomorphism of `Γ` to the quotient graph of groups.  It consists of a lift of the
quotient graph, which is the graph of `Γ`, and of isomorphisms from the groups of the vertices to
the stabilizers of the chosen vertices.  These take the groups of the edges to the stabilizers of
the chosen edges, and they are compatible with the homomorphisms of the groups of the edges.

See more: standard notion (Bays, Geometrische Gruppentheorie I, §7.8, Definition 7.36, Theorem 7.41; H. Bass,
Covering theory for graphs of groups, §3; Morgan, Λ-trees and their applications,
arXiv:math/9201265, Theorem 1; Druţu and Kapovich, Geometric Group Theory).
Convention: relative to a set `T` of edges, as for `QuotientLift`; with `T` empty there is no condition on the lift. -/
structure Realisation (Γ : BassSerre.GraphOfGroups.{u}) (T : Set Γ.E) (G : Type*) [Group G]
    {V : Type*} [MulAction G V] (X : SimpleGraph V) extends
    QuotientLift G X Γ.tail Γ.head T where
  /-- The isomorphism from the group of a vertex to the stabilizer of the chosen vertex. -/
  vertexIso : ∀ v, Γ.vertexGroup v ≃* MulAction.stabilizer G (vertex v)
  /-- The group of an edge is the stabilizer of the chosen edge. -/
  mem_range_α : ∀ (e : Γ.E) (g : Γ.vertexGroup (Γ.tail e)), g ∈ (Γ.α e).range ↔
    (vertexIso _ g : G) • γ e • vertex (Γ.head e) = γ e • vertex (Γ.head e)
  /-- The homomorphism to the group of the head is the conjugation `g ↦ γ⁻¹ g γ`. -/
  map_ω : ∀ (e : Γ.E) (c : Γ.edgeGroup e),
    (vertexIso _ (Γ.ω e c) : G) = (γ e)⁻¹ * vertexIso _ (Γ.α e c) * γ e

variable {Γ : BassSerre.GraphOfGroups.{u}} {T : Set Γ.E}

/-- The **realisation of a graph of groups by its fundamental group**, relative to a maximal tree,
which acts on the Bass–Serre tree.  The chosen vertices are the cosets of `1`, and the element for
an edge is its letter.

Original citation: Serre, Trees.
See more: standard notion (Bays, Geometrische Gruppentheorie I, Definition 7.27, Lemma 7.28; Druţu and
Kapovich, Geometric Group Theory). -/
noncomputable def treeRealisation (hT : IsMaximalTree Γ.tail Γ.head T) :
    Realisation Γ T (FundamentalGroup Γ T) (tree T) where
  vertex v := ⟨v, (1 : FundamentalGroup Γ T)⟩
  γ e := stableLetter T (e, true)
  existsUnique_vertex x := ⟨x.1, (exists_smul_eq_iff _ x).2 rfl,
    fun _ h => (exists_smul_eq_iff _ x).1 h⟩
  adj_iff x y := by
    simp only [smul_translate]
    exact tree_adj_iff hT x y
  edge_unique e e' g h := by
    rw [smul_translate, ← one_smul (FundamentalGroup Γ T) (⟨Γ.tail e', _⟩ : TreeVertex T),
      ← one_smul (FundamentalGroup Γ T) (stableLetter T (e', true) • _), smul_translate] at h
    obtain ⟨rfl, h2⟩ := edge_eq hT h.symm
    exact ⟨rfl, (smul_tail e g).trans (edge_congr h2).1.symm⟩
  γ_eq_one e he := stableLetter_of_mem T he true
  vertexIso v := (MonoidHom.ofInjective (ofVertex_injective hT v)).trans
    (MulEquiv.subgroupCongr (Subgroup.ext fun g => (smul_vertex_iff v g).symm))
  mem_range_α e g := by
    rw [← mk_eq_smul]
    have h := smul_edge_iff hT e (ofVertex T _ g)
    rw [and_iff_right (ofVertex_smul _ g)] at h
    exact ⟨fun ⟨c, hc⟩ => h.2 ⟨c, by rw [hc]⟩,
      fun h' => (h.1 h').imp fun c hc => ofVertex_injective hT _ hc⟩
  map_ω e c := by
    show ofVertex T _ (Γ.ω e c) =
      (stableLetter T (e, true))⁻¹ * ofVertex T _ (Γ.α e c) * stableLetter T (e, true)
    rw [← stableLetter_mul]
    simp [mul_assoc]

end Published3.BassSerre

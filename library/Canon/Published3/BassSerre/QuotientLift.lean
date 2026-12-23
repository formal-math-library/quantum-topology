/-
The quotient graph of groups of a group that acts on a graph.
-/
import Canon.GroupTheory.GraphOfGroups
import Canon.Lemmas.Links3.BassSerre.MaximalTree
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# The quotient graph of groups

A group that acts without inversion on a connected graph gives a graph of groups on the quotient
graph: the groups are the stabilizers of representatives of the vertices and edges, which are
chosen over a maximal tree of the quotient graph.

## Main definitions

* `Published3.BassSerre.QuotientLift G X tail head T`: representatives of the vertices and edges of
  the quotient graph.
* `Published3.BassSerre.QuotientLift.graphOfGroups`: the quotient graph of groups.
-/

universe u

namespace Published3.BassSerre

/-- A **lift of the quotient graph** for a group `G` that acts without inversion on the graph `X`.
The quotient graph `G \ X` has the vertices `Y` and the edges `E`, with an orientation from `tail e`
to `head e`, and the maximal tree `T`.  A lift consists of a vertex of `X` over every vertex of the
quotient graph, and of an element `γ e` of `G` for every edge `e` such that an edge of `X` over `e`
goes from the chosen vertex over `tail e` to the translate by `γ e` of the chosen vertex over
`head e`.  For the edges of the tree this element is `1`.

Original citation: Serre, Trees.
See more: standard notion (Bays, Geometrische Gruppentheorie I, §7.8; Kapovich, A note on properly
discontinuous actions, arXiv:2301.05325, Lemma 39).
Convention: the graph `X` is simple, as every tree is. The set `T` of edges is arbitrary; a standard treatment takes a maximal tree. -/
structure QuotientLift (G : Type*) [Group G] {V Y E : Type*} [MulAction G V] (X : SimpleGraph V)
    (tail head : E → Y) (T : Set E) where
  /-- The chosen vertex over a vertex of the quotient graph. -/
  vertex : Y → V
  /-- The element that moves the chosen vertex over `head e` to the end of the chosen edge. -/
  γ : E → G
  /-- Every vertex is a translate of exactly one of the chosen vertices. -/
  existsUnique_vertex : ∀ x, ∃! v, x ∈ MulAction.orbit G (vertex v)
  /-- The edges of `X` are the translates of the chosen edges. -/
  adj_iff : ∀ x y, X.Adj x y ↔
    ∃ (e : E) (g : G), s(x, y) = s(g • vertex (tail e), g • γ e • vertex (head e))
  /-- An element that moves one chosen edge to another one moves it to itself and keeps its
  direction. -/
  edge_unique : ∀ (e e' : E) (g : G), s(g • vertex (tail e), g • γ e • vertex (head e)) =
    s(vertex (tail e'), γ e' • vertex (head e')) → e = e' ∧ g • vertex (tail e) = vertex (tail e')
  /-- The chosen edges over the edges in `T` go from a chosen vertex to a chosen vertex. -/
  γ_eq_one : ∀ e ∈ T, γ e = 1

variable {G Y E : Type u} {V : Type*} [Group G] [MulAction G V] {X : SimpleGraph V}
  {tail head : E → Y} {T : Set E}

/-- The **quotient graph of groups** of a group that acts without inversion on a graph.  The group
of a vertex of the quotient graph is the stabilizer of the chosen vertex over it, and the group of
an edge is the stabilizer of the chosen edge.  The latter is a subgroup of the group of the tail,
and it is mapped to the group of the head by `g ↦ γ⁻¹ g γ`.

See more: standard notion (Bays, Geometrische Gruppentheorie I, §7.8, Definition 7.36; Diekert and Weiß,
Context-Free Groups and Bass-Serre Theory, arXiv:1307.8297, Definition 7.36; Forester, Deformation
and rigidity of simplicial group actions on trees, arXiv:math/0107008) -/
abbrev QuotientLift.graphOfGroups (L : QuotientLift G X tail head T)
    (hT : IsMaximalTree tail head T) : BassSerre.GraphOfGroups.{u} where
  V := Y
  E := E
  tail := tail
  head := head
  nonempty := (isMaximalTree_iff.1 hT).1
  connected x y := Relation.ReflTransGen.mono (fun _ _ ⟨e, _, h⟩ => ⟨e, h⟩) _ _
    ((isMaximalTree_iff.1 hT).2.1 x y)
  vertexGroup v := MulAction.stabilizer G (L.vertex v)
  edgeGroup e := (MulAction.stabilizer G (L.vertex (tail e)) ⊓
    MulAction.stabilizer G (L.γ e • L.vertex (head e)) : Subgroup G)
  α _ := Subgroup.inclusion inf_le_left
  ω e := MonoidHom.mk' (fun g => ⟨(L.γ e)⁻¹ * g * L.γ e, by
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, MulAction.mem_stabilizer_iff.1 g.2.2,
        inv_smul_smul]⟩)
    fun g h => Subtype.ext (by simp [mul_assoc])
  α_injective _ := Subgroup.inclusion_injective _
  ω_injective e g h hgh := Subtype.ext (by simpa using congrArg Subtype.val hgh)

end Published3.BassSerre

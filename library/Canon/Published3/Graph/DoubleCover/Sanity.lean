/-
Tests for the bipartite double cover of a multigraph.
-/
import Canon.Combinatorics.Multigraph.Bipartite
import Canon.Combinatorics.Multigraph.TuttePolynomial
import Canon.Published3.Graph.DoubleCover
import Mathlib.Combinatorics.Graph.Simple
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Tests for `Published3.bipartiteDoubleCover`

* Adjacency in the double cover, and the agreement with Mathlib's double cover of a simple graph.
* The double cover is bipartite.
* Each edge has two edges over it.  At a vertex over an end of an edge that is not a loop there is
  exactly one of them, at a vertex over the end of a loop there are both.
* The graph is bipartite exactly when no vertex is joined to its other copy.
-/

namespace Published3

open Graph

variable {α β : Type*} [LinearOrder α] {G : Graph α β}

/-- Adjacent vertices lie over adjacent vertices and in different copies. -/
theorem adj_bipartiteDoubleCover {x y : α} {b c : Bool} :
    (bipartiteDoubleCover G).Adj (x, b) (y, c) ↔ G.Adj x y ∧ c = !b := by
  constructor
  · rintro ⟨e, u, v, -, h, he⟩
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · cases h1
      cases h2
      exact ⟨h.adj, rfl⟩
    · cases h1
      cases h2
      exact ⟨h.symm.adj, by simp⟩
  · rintro ⟨⟨e, h⟩, rfl⟩
    rcases le_total x y with hxy | hxy
    · exact ⟨(e, b), x, y, hxy, h, rfl⟩
    · exact ⟨(e, !b), y, x, hxy, h.symm, by simp⟩

/-- **Simple graphs**: the adjacency is that of Mathlib's double cover. -/
theorem adj_bipartiteDoubleCover_ofSimpleGraph (S : SimpleGraph α) (x y : α) :
    (bipartiteDoubleCover (ofSimpleGraph S)).Adj (x, false) (y, true) ↔
      S.bipartiteDoubleCover.Adj (.inl x) (.inr y) := by
  rw [adj_bipartiteDoubleCover]
  simp

/-- The double cover of the graph with one edge `01`: the vertex `(0, false)` is joined to
`(1, true)` and not to `(1, false)`. -/
theorem adj_bipartiteDoubleCover_edge :
    (bipartiteDoubleCover (ofSimpleGraph (⊤ : SimpleGraph (Fin 2)))).Adj (0, false) (1, true) ∧
      ¬ (bipartiteDoubleCover (ofSimpleGraph (⊤ : SimpleGraph (Fin 2)))).Adj (0, false)
        (1, false) := by
  simp [adj_bipartiteDoubleCover]

/-- The two edges over an edge `e` from `x` to `y`. -/
theorem isLink_bipartiteDoubleCover {e : β} {x y : α} (h : G.IsLink e x y) (hxy : x ≤ y) {b : Bool}
    {p q : α × Bool} :
    (bipartiteDoubleCover G).IsLink (e, b) p q ↔ s(p, q) = s((x, b), (y, !b)) := by
  refine ⟨?_, fun he => ⟨x, y, hxy, h, he⟩⟩
  rintro ⟨u, v, huv, h', he⟩
  rcases h.eq_and_eq_or_eq_and_eq h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact he
  · rwa [le_antisymm hxy huv] at he ⊢

/-- The double cover is bipartite, the two sides being the two copies of the vertices. -/
theorem isBipartition_bipartiteDoubleCover :
    (bipartiteDoubleCover G).IsBipartition {p | p.1 ∈ V(G) ∧ p.2 = false}
      {p | p.1 ∈ V(G) ∧ p.2 = true} := by
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨x, b⟩
    cases b <;> simp [bipartiteDoubleCover]
  · rw [Set.disjoint_left]
    rintro ⟨x, b⟩ ⟨-, h⟩ ⟨-, h'⟩
    exact absurd (h.symm.trans h') (by decide)
  · rintro ⟨e, b⟩ ⟨p, q, x, y, hxy, h, -⟩
    have h1 := (isLink_bipartiteDoubleCover h hxy (b := b)).2 rfl
    cases b
    · exact ⟨⟨_, ⟨h.left_mem, rfl⟩, h1.inc_left⟩, _, ⟨h.right_mem, rfl⟩, h1.inc_right⟩
    · exact ⟨⟨_, ⟨h.right_mem, rfl⟩, h1.inc_right⟩, _, ⟨h.left_mem, rfl⟩, h1.inc_left⟩

/-- **Local bijection**: for an edge `e` that is not a loop, each vertex over an end of `e` has
exactly one of the two edges over `e`. -/
theorem existsUnique_inc_bipartiteDoubleCover {e : β} {x : α} (h : G.IsNonloopAt e x) (b : Bool) :
    ∃! c, (bipartiteDoubleCover G).Inc (e, c) (x, b) := by
  obtain ⟨y, hne, h⟩ := h
  rcases le_total x y with hxy | hxy
  · refine ⟨b, ⟨(y, !b), (isLink_bipartiteDoubleCover h hxy).2 rfl⟩, fun c ⟨q, hq⟩ => ?_⟩
    rw [isLink_bipartiteDoubleCover h hxy, Sym2.eq_iff] at hq
    rcases hq with ⟨hq, -⟩ | ⟨hq, -⟩
    · exact (Prod.ext_iff.1 hq).2.symm
    · exact absurd (Prod.ext_iff.1 hq).1.symm hne
  · refine ⟨!b, ⟨(y, !b), (isLink_bipartiteDoubleCover h.symm hxy).2 (by simp)⟩,
      fun c ⟨q, hq⟩ => ?_⟩
    rw [isLink_bipartiteDoubleCover h.symm hxy, Sym2.eq_iff] at hq
    rcases hq with ⟨hq, -⟩ | ⟨hq, -⟩
    · exact absurd (Prod.ext_iff.1 hq).1.symm hne
    · rw [show b = !c from (Prod.ext_iff.1 hq).2, Bool.not_not]

/-- Over a loop there are two parallel edges. -/
theorem isLink_bipartiteDoubleCover_of_isLoopAt {e : β} {x : α} (h : G.IsLoopAt e x) (b : Bool) :
    (bipartiteDoubleCover G).IsLink (e, b) (x, false) (x, true) := by
  rw [isLink_bipartiteDoubleCover h le_rfl]
  cases b
  exacts [rfl, Sym2.eq_swap]

/-- **Bipartite graphs**: the graph is bipartite exactly when no chain of edges of the double cover
leads from a vertex to its other copy. -/
theorem isBipartite_iff_not_reachable :
    G.IsBipartite ↔ ∀ x, ¬ (bipartiteDoubleCover G).Reachable (x, false) (x, true) := by
  constructor
  · rintro ⟨V₀, V₁, -, hd, hE⟩ x ⟨-, h⟩
    have key : ∀ p, Relation.ReflTransGen (bipartiteDoubleCover G).Adj (x, false) p →
        ((p.1 ∈ V₀ ↔ p.2 = false) ↔ x ∈ V₀) := by
      intro p hp
      induction hp with
      | refl => simp
      | @tail q r _ hqr ih =>
        obtain ⟨y, b⟩ := q
        obtain ⟨z, c⟩ := r
        obtain ⟨⟨e, he⟩, rfl⟩ := adj_bipartiteDoubleCover.1 hqr
        have hyz : z ∈ V₀ ↔ y ∉ V₀ := by
          obtain ⟨⟨u, hu, hu'⟩, v, hv, hv'⟩ := hE e he.edge_mem
          have hv₀ : v ∉ V₀ := fun h => Set.disjoint_left.1 hd h hv
          rcases hu'.eq_or_eq_of_isLink he with rfl | rfl <;>
            rcases hv'.eq_or_eq_of_isLink he with rfl | rfl <;> tauto
        rw [← ih]
        cases b <;> simp [hyz]
    have := key _ h
    simp at this
  · intro h
    have : Std.Symm G.Adj := ⟨fun _ _ h => h.symm⟩
    have : Std.Symm (bipartiteDoubleCover G).Adj := ⟨fun _ _ h => h.symm⟩
    let s : Setoid α := ⟨Relation.ReflTransGen G.Adj, fun _ => .refl, fun h => symm h, .trans⟩
    let r : α → α := fun x => (Quotient.mk s x).out
    have hr : ∀ x, Relation.ReflTransGen G.Adj (r x) x := fun x =>
      Quotient.exact (Quotient.out_eq (Quotient.mk s x))
    have hadj : ∀ x y, G.Adj x y → r x = r y := fun x y h =>
      congrArg Quotient.out (Quotient.sound (.single h))
    have hlift : ∀ x y, Relation.ReflTransGen G.Adj x y →
        ∃ c, Relation.ReflTransGen (bipartiteDoubleCover G).Adj (x, false) (y, c) := by
      intro x y h
      induction h with
      | refl => exact ⟨false, .refl⟩
      | tail _ h ih =>
        obtain ⟨c, hc⟩ := ih
        exact ⟨!c, hc.tail (adj_bipartiteDoubleCover.2 ⟨h, rfl⟩)⟩
    let W : Bool → Set α := fun c =>
      {x | x ∈ V(G) ∧ Relation.ReflTransGen (bipartiteDoubleCover G).Adj (r x, false) (x, c)}
    refine ⟨W false, W true, ?_, ?_, ?_⟩
    · ext x
      refine ⟨fun hx => hx.elim And.left And.left, fun hx => ?_⟩
      obtain ⟨_ | _, hc⟩ := hlift _ _ (hr x)
      exacts [.inl ⟨hx, hc⟩, .inr ⟨hx, hc⟩]
    · exact Set.disjoint_left.2 fun x ⟨hx, h₀⟩ ⟨_, h₁⟩ => h x ⟨hx, (symm h₀).trans h₁⟩
    · intro e he
      obtain ⟨x, y, he⟩ := exists_isLink_of_mem_edgeSet he
      have hstep : ∀ c, Relation.ReflTransGen (bipartiteDoubleCover G).Adj (r x, false) (x, c) →
          Relation.ReflTransGen (bipartiteDoubleCover G).Adj (r y, false) (y, !c) := fun c hc => by
        rw [← hadj x y he.adj]
        exact hc.tail (adj_bipartiteDoubleCover.2 ⟨he.adj, rfl⟩)
      obtain ⟨_ | _, hc⟩ := hlift _ _ (hr x)
      · exact ⟨⟨x, ⟨he.left_mem, hc⟩, he.inc_left⟩, y, ⟨he.right_mem, hstep _ hc⟩, he.inc_right⟩
      · exact ⟨⟨y, ⟨he.right_mem, hstep _ hc⟩, he.inc_right⟩, x, ⟨he.left_mem, hc⟩, he.inc_left⟩

end Published3

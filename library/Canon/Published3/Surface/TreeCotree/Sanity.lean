import Canon.Published3.Surface.TreeCotree
import Canon.Lemmas.Links3.Surface.FlagSurfacePart
import Canon.Lemmas.Links3.Surface.MaximalForest

/-!
# Tests for tree–cotree decompositions
-/

namespace Published3.TreeCotreeSanity

open scoped Graph

variable {Φ : Type*}

/-! ### The two graphs -/

/-- Every edge of the surface is an edge of the graph. -/
theorem edgeSet_graph (S : FlagSurface Φ) : E(S.graph) = Set.univ := by
  refine Set.eq_univ_of_forall fun e => ?_
  obtain ⟨x, rfl⟩ := S.cellOf_surjective 1 e
  exact (Graph.edge_mem_iff_exists_isLink ..).2 ⟨_, _, x, rfl, rfl, rfl⟩

/-- The edges of the dual graph are those that are not on the boundary. -/
theorem mem_edgeSet_dualGraph_iff (S : FlagSurface Φ) (x : Φ) :
    S.cellOf 1 x ∈ E(S.dualGraph) ↔ S.switch 2 x ≠ x := by
  rw [Graph.edge_mem_iff_exists_isLink]
  constructor
  · rintro ⟨_, _, y, hy, h, -, -⟩
    rcases FlagSurface.cellOf_one_eq_iff.1 h with rfl | rfl | rfl | rfl
    · exact hy
    · rw [← S.switch_comm]
      exact (S.switch 0).injective.ne hy
    · exact (S.switch 2).injective.ne hy
    · rw [← S.switch_comm]
      exact (S.switch 0).injective.ne ((S.switch 2).injective.ne hy)
  · exact fun h => ⟨_, _, x, h, rfl, rfl, rfl⟩

/-- The graph of a connected surface is connected. -/
theorem connected_graph (S : FlagSurface Φ) (x : Φ) (h : S.component x = Set.univ) :
    S.graph.Connected := by
  have hx : ∀ y, S.graph.Reachable (S.cellOf 0 x) (S.cellOf 0 y) := fun y => by
    refine FlagSurface.component_subset
      (A := {y | S.graph.Reachable (S.cellOf 0 x) (S.cellOf 0 y)}) (.refl trivial)
      (fun k z hz => ?_) (h.ge (Set.mem_univ y))
    by_cases hk : k = 0
    · subst hk
      exact hz.trans (Graph.IsLink.reachable (e := S.cellOf 1 z) ⟨z, rfl, rfl, rfl⟩)
    · rwa [Set.mem_ofPred_eq, FlagSurface.cellOf_switch hk]
  refine ⟨⟨S.cellOf 0 x, trivial⟩, fun v _ w _ => ?_⟩
  obtain ⟨y, rfl⟩ := S.cellOf_surjective 0 v
  obtain ⟨z, rfl⟩ := S.cellOf_surjective 0 w
  exact (hx y).symm.trans (hx z)

/-- The dual graph of a connected surface is connected. -/
theorem connected_dualGraph (S : FlagSurface Φ) (x : Φ) (h : S.component x = Set.univ) :
    S.dualGraph.Connected := by
  have hx : ∀ y, S.dualGraph.Reachable (S.cellOf 2 x) (S.cellOf 2 y) := fun y => by
    refine FlagSurface.component_subset
      (A := {y | S.dualGraph.Reachable (S.cellOf 2 x) (S.cellOf 2 y)}) (.refl trivial)
      (fun k z hz => ?_) (h.ge (Set.mem_univ y))
    by_cases hk : k = 2
    · subst hk
      by_cases hz' : S.switch 2 z = z
      · rwa [hz']
      · exact hz.trans (Graph.IsLink.reachable (e := S.cellOf 1 z) ⟨z, hz', rfl, rfl, rfl⟩)
    · rwa [Set.mem_ofPred_eq, FlagSurface.cellOf_switch hk]
  refine ⟨⟨S.cellOf 2 x, trivial⟩, fun v _ w _ => ?_⟩
  obtain ⟨y, rfl⟩ := S.cellOf_surjective 2 v
  obtain ⟨z, rfl⟩ := S.cellOf_surjective 2 w
  exact (hx y).symm.trans (hx z)

/-! ### Tree–cotree decompositions -/

/-- **Connected surfaces.**  There the decompositions consist of spanning trees of the two graphs
without common edges. -/
theorem isTreeCotree_iff_of_connected [Finite Φ] (S : FlagSurface Φ) (x : Φ)
    (h : S.component x = Set.univ) (T : Graph (S.Cell 0) (S.Cell 1))
    (C : Graph (S.Cell 2) (S.Cell 1)) : S.IsTreeCotree T C ↔
      T.IsSpanningTree S.graph ∧ C.IsSpanningTree S.dualGraph ∧ Disjoint E(T) E(C) := by
  rw [← Graph.maximal_isAcyclic_iff_isSpanningTree (Set.toFinite _) (Set.toFinite _)
    (connected_graph S x h), ← Graph.maximal_isAcyclic_iff_isSpanningTree (Set.toFinite _)
    (Set.toFinite _) (connected_dualGraph S x h)]
  exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- **The remaining edges.**  In a connected surface `2 - χ` edges are in neither tree: twice the
genus if the surface is closed and orientable. -/
theorem card_remaining_edges [Finite Φ] (S : FlagSurface Φ) (x : Φ) (h : S.component x = Set.univ)
    (T : Graph (S.Cell 0) (S.Cell 1)) (C : Graph (S.Cell 2) (S.Cell 1)) (hTC : S.IsTreeCotree T C) :
    ((E(T) ∪ E(C))ᶜ.ncard : ℤ) = 2 - S.eulerChar := by
  obtain ⟨hT, hC, hd⟩ := (isTreeCotree_iff_of_connected S x h T C).1 hTC
  have h1 := hT.ncard_edgeSet_add_one (Set.toFinite _) (Set.toFinite _)
  have h2 := hC.ncard_edgeSet_add_one (Set.toFinite _) (Set.toFinite _)
  have h3 := Set.ncard_add_ncard_compl (E(T) ∪ E(C))
  rw [Set.ncard_union_eq hd] at h3
  have h4 : V(S.graph).ncard = Nat.card (S.Cell 0) := Set.ncard_univ _
  have h5 : V(S.dualGraph).ncard = Nat.card (S.Cell 2) := Set.ncard_univ _
  rw [FlagSurface.eulerChar]
  omega

/-- A finite set with an involution without fixed points has an even number of elements. -/
private theorem even_card {Φ : Type*} {s : Finset Φ} (r : Equiv.Perm Φ) (hr : ∀ x, r (r x) = x)
    (hs : ∀ x ∈ s, r x ∈ s) (hne : ∀ x ∈ s, r x ≠ x) : Even s.card := by
  rw [← ZMod.natCast_eq_zero_iff_even, Finset.cast_card]
  exact Finset.sum_involution (fun x _ => r x) (fun _ _ => by decide) (fun x hx _ => hne x hx) hs
    fun x _ => hr x

/-- The ends of an edge of a forest in the dual graph are joined by edges outside the forest. -/
private theorem reachable_compl [Finite Φ] (S : FlagSurface Φ) {C : Graph (S.Cell 2) (S.Cell 1)}
    (hC : C ≤s S.dualGraph) (hac : C.IsAcyclic) (x : Φ) (hx : S.cellOf 1 x ∈ E(C)) :
    (S.graph.restrict E(C)ᶜ).Reachable (S.cellOf 0 x) (S.cellOf 0 (S.switch 0 x)) := by
  classical
  cases nonempty_fintype Φ
  by_contra hD
  -- the flags at the vertices on one side of the edge, and those in the faces on one side
  let P : Φ → Prop := fun y => (S.graph.restrict E(C)ᶜ).Reachable (S.cellOf 0 x) (S.cellOf 0 y)
  let A : Φ → Prop := fun y =>
    (C.deleteEdges {S.cellOf 1 x}).Reachable (S.cellOf 2 x) (S.cellOf 2 y)
  have hCV : ∀ f, f ∈ V(C) := fun f => hC.vertexSet_eq ▸ trivial
  have hlink : ∀ y, S.cellOf 1 y ∈ E(C) →
      C.IsLink (S.cellOf 1 y) (S.cellOf 2 y) (S.cellOf 2 (S.switch 2 y)) := fun y hy =>
    (Graph.IsSubgraph.isLink_iff hC.le hy).2
      ⟨y, (mem_edgeSet_dualGraph_iff S y).1 (hC.le.edgeSet_mono hy), rfl, rfl, rfl⟩
  have P₀ : P x := .refl trivial
  have P₁ : ∀ k ≠ 0, ∀ y, P (S.switch k y) ↔ P y := fun k hk y => by
    simp only [P, FlagSurface.cellOf_switch hk]
  have P₂ : ∀ y, S.cellOf 1 y ∉ E(C) → P y → P (S.switch 0 y) := fun y hy h =>
    h.trans (Graph.IsLink.reachable (e := S.cellOf 1 y) ⟨hy, y, rfl, rfl, rfl⟩)
  have A₀ : A x := .refl (hCV _)
  have A₁ : ∀ k ≠ 2, ∀ y, A (S.switch k y) ↔ A y := fun k hk y => by
    simp only [A, FlagSurface.cellOf_switch hk]
  have A₂ : ∀ y, S.cellOf 1 y ∈ E(C) → S.cellOf 1 y ≠ S.cellOf 1 x → A y → A (S.switch 2 y) :=
    fun y hy hne h => h.trans (Graph.IsLink.reachable (e := S.cellOf 1 y) ⟨hlink y hy, hne⟩)
  have hA : ¬ A (S.switch 2 x) := by
    obtain ⟨u, v, huv, hn⟩ := hac hx
    rcases huv.eq_and_eq_or_eq_and_eq (hlink x hx) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hn
    · exact fun h => hn h.symm
  have hr := S.switch_switch
  -- the flags on both sides are even in number, and so are those whose edge stays on its side
  have h1 : Even (Finset.univ.filter fun y => A y ∧ P y).card :=
    even_card (S.switch 1) (hr 1) (fun y hy => by
      rw [Finset.mem_filter_univ] at hy ⊢
      exact ⟨(A₁ 1 (by decide) y).2 hy.1, (P₁ 1 (by decide) y).2 hy.2⟩) fun y _ => S.switch_one_ne y
  have h2 : Even (Finset.univ.filter fun y => (A y ∧ P y) ∧ P (S.switch 0 y)).card :=
    even_card (S.switch 0) (hr 0) (fun y hy => by
      rw [Finset.mem_filter_univ] at hy ⊢
      rw [hr]
      exact ⟨⟨(A₁ 0 (by decide) y).2 hy.1.1, hy.2⟩, hy.1.2⟩) fun y _ => S.switch_zero_ne y
  -- of the others all but one are paired by the last switch
  let s := Finset.univ.filter fun y => (A y ∧ P y) ∧ ¬ P (S.switch 0 y)
  have hxs : x ∈ s := Finset.mem_filter_univ _ |>.2 ⟨⟨A₀, P₀⟩, hD⟩
  have key : ∀ y ∈ s.erase x, S.cellOf 1 y ∈ E(C) ∧ S.cellOf 1 y ≠ S.cellOf 1 x := fun y hy => by
    obtain ⟨hyx, hy⟩ := Finset.mem_erase.1 hy
    obtain ⟨⟨hAy, hPy⟩, hPy'⟩ := Finset.mem_filter_univ _ |>.1 hy
    refine ⟨by_contra fun h => hPy' (P₂ y h hPy), fun h => ?_⟩
    rcases FlagSurface.cellOf_one_eq_iff.1 h.symm with rfl | rfl | rfl | rfl
    · exact hyx rfl
    · exact hD hPy
    · exact hA hAy
    · exact hA ((A₁ 0 (by decide) _).1 hAy)
  have h3 : Even (s.erase x).card :=
    even_card (S.switch 2) (hr 2) (fun y hy => by
      obtain ⟨hy1, hy2⟩ := key y hy
      obtain ⟨hyx, hy⟩ := Finset.mem_erase.1 hy
      obtain ⟨⟨hAy, hPy⟩, hPy'⟩ := Finset.mem_filter_univ _ |>.1 hy
      refine Finset.mem_erase.2 ⟨fun h => hA (h ▸ (hr 2 y).symm ▸ hAy), ?_⟩
      refine Finset.mem_filter_univ _ |>.2 ⟨⟨A₂ y hy1 hy2 hAy, (P₁ 2 (by decide) y).2 hPy⟩, ?_⟩
      rwa [S.switch_comm, P₁ 2 (by decide)]) fun y hy =>
      (mem_edgeSet_dualGraph_iff S y).1 (hC.le.edgeSet_mono (key y hy).1)
  have h4 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun y => A y ∧ P y)
    fun y => P (S.switch 0 y)
  rw [Finset.filter_filter, Finset.filter_filter] at h4
  have h5 := Finset.card_erase_add_one hxs
  rw [← h4, Nat.even_add] at h1
  have h6 : Even s.card := h1.1 h2
  rw [← h5, Nat.even_add_one] at h6
  exact h6 h3

/-- **Existence.**  Every surface given by flags has a tree–cotree decomposition. -/
theorem exists_isTreeCotree [Finite Φ] (S : FlagSurface Φ) : ∃ T C, S.IsTreeCotree T C := by
  obtain ⟨C, hC, -⟩ := Graph.exists_maximal_isAcyclic (G := S.dualGraph) (Set.toFinite _)
    (Set.toFinite _) subset_rfl rfl
  have hr : S.graph.rank E(C)ᶜ = S.graph.rank E(S.graph) := by
    refine Graph.rank_eq_rank_edgeSet_of_forall_insert (Set.toFinite _) (Set.toFinite _)
      (by rw [edgeSet_graph]; exact Set.subset_univ _) fun e _ => ?_
    obtain ⟨x, rfl⟩ := S.cellOf_surjective 1 e
    by_cases hx : S.cellOf 1 x ∈ E(C)
    · have h := reachable_compl S hC.prop.1 hC.prop.2 x hx
      refine Graph.rank_insert_of_reachable (u := S.cellOf 0 x) (v := S.cellOf 0 (S.switch 0 x))
        ⟨x, rfl, rfl, rfl⟩ ?_
      exact (Graph.reachable_iff_toSimpleGraph_reachable h.1 h.right_mem).1 h
    · rw [Set.insert_eq_of_mem hx]
  obtain ⟨T, hT, hTC⟩ := Graph.exists_maximal_isAcyclic (G := S.graph) (Set.toFinite _)
    (Set.toFinite _) (by rw [edgeSet_graph]; exact Set.subset_univ _) hr
  exact ⟨T, C, hT, hC, Set.disjoint_left.2 hTC⟩

end Published3.TreeCotreeSanity

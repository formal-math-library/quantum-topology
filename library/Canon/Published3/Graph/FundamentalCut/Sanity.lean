/-
Tests of the fundamental cuts and cycles of a spanning tree.
-/
import Mathlib.Tactic
import Canon.Lemmas.Links3.Graph.TriangleExample
import Canon.Published3.Graph.FundamentalCut

/-!
# Fundamental cuts and cycles, tested

Both sets are compared with the descriptions by exchanges and by bridges, and they are computed in a
triangle with a doubled side and a loop.
-/

namespace Published3.SpanningTreeSanity

open Graph Published3.SpanningTree

variable {α β : Type*} {G T : Graph α β} {e f : β}

/-- Property. The fundamental cut of `e` consists of the edges that can take the place of `e` in the
tree. -/
theorem fundamentalCut_eq_fundCut (hT : T.IsSpanningTree G) (he : e ∈ E(T)) :
    fundamentalCut G T e = G.fundCut T e := by
  have hS := hT.1.restrict_edgeSet
  ext f
  obtain ⟨u, v, huv⟩ := T.exists_isLink_of_mem_edgeSet he
  have key : ∀ {x y}, G.IsLink f x y → ((G.restrict (insert f (E(T) \ {e}))).IsTree ↔
      ¬ (T.deleteEdges {e}).Reachable x y) := fun {x y} hf => by
    rw [isTree_restrict_insert_iff (hS.symm ▸ hT.2) he (hT.1.le.isLink_mono huv) hf, not_iff_not,
      ← deleteEdges_restrict_singleton, hS]
    exact ⟨fun h => ⟨hT.1.vertexSet_eq ▸ hf.left_mem, h⟩, fun h => h.2⟩
  constructor
  · rintro ⟨x, y, hf, hxy⟩
    exact ⟨hf.edge_mem, ⟨restrict_le, rfl⟩, (key hf).2 hxy⟩
  · rintro ⟨hf, -, htree⟩
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet hf
    exact ⟨x, y, hxy, (key hxy).1 htree⟩

/-- Property. The fundamental cycle of `e` consists of the edges of the tree with `e` added that are
not bridges of it. -/
theorem fundamentalCycle_eq_fundCycle (hT : T.IsSpanningTree G) (heG : e ∈ E(G)) (he : e ∉ E(T)) :
    fundamentalCycle G T e = G.fundCycle T e := by
  have hS := hT.1.restrict_edgeSet
  ext f
  constructor
  · rintro ⟨hf, hfe, -, htree⟩
    exact ⟨⟨hf, hfe⟩, (isTree_restrict_sdiff_iff (hS.symm ▸ hT.2) he heG hf hfe).1 htree⟩
  · rintro ⟨⟨hf, hfe⟩, h⟩
    exact ⟨hf, hfe, ⟨restrict_le, rfl⟩,
      (isTree_restrict_sdiff_iff (hS.symm ▸ hT.2) he heG hf hfe).2 h⟩

/-- Property. An edge `f` of the tree lies on the cycle of an edge `e` outside the tree exactly when
`e` lies in the cut of `f`. -/
theorem mem_fundamentalCycle_iff (hT : T.IsSpanningTree G) (heG : e ∈ E(G)) (he : e ∉ E(T))
    (hf : f ∈ E(T)) : f ∈ fundamentalCycle G T e ↔ e ∈ fundamentalCut G T f := by
  have hne : e ≠ f := fun h => he (h ▸ hf)
  rw [fundamentalCut_eq_fundCut hT hf, fundamentalCycle, fundCut, Set.mem_ofPred_eq,
    Set.mem_ofPred_eq, Set.insert_sdiff_of_notMem _ (by simpa using hne)]
  exact ⟨fun h => ⟨heG, h.2.2⟩, fun h => ⟨hT.1.le.edgeSet_mono hf, .inr hf, h.2⟩⟩

/-- Property. The only edge of the tree in the fundamental cut of `e` is `e`. -/
theorem fundamentalCut_inter_edgeSet (hT : T.IsSpanningTree G) (he : e ∈ E(T)) :
    fundamentalCut G T e ∩ E(T) = {e} := by
  ext f
  constructor
  · rintro ⟨⟨x, y, hf, hxy⟩, hfT⟩
    by_contra hfe
    exact hxy ⟨hT.1.vertexSet_eq ▸ hf.left_mem,
      .single ⟨f, (hT.1.le.isLink_iff hfT).2 hf, hfe⟩⟩
  · rintro rfl
    obtain ⟨x, y, hxy, h⟩ := hT.2.2 he
    exact ⟨⟨x, y, hT.1.le.isLink_mono hxy, h⟩, he⟩

/-- Property. The fundamental cut separates the graph. -/
theorem not_connected_deleteEdges (hT : T.IsSpanningTree G) (he : e ∈ E(T)) :
    ¬ (G.deleteEdges (fundamentalCut G T e)).Connected := by
  intro h
  obtain ⟨x, y, hxy, hne⟩ := hT.2.2 he
  have hl := hT.1.le.isLink_mono hxy
  refine hne ⟨hxy.left_mem, ?_⟩
  have hw := (h.2 hl.left_mem hl.right_mem).2
  clear hxy hne h hl
  induction hw with
  | refl => exact .refl
  | tail _ hyz ih =>
    obtain ⟨g, hg, hgc⟩ := hyz
    by_contra hn
    refine hgc ⟨_, _, hg, fun hr => hn (ih.trans hr.2)⟩

/-- Property. The fundamental cycle of `e` is the only cycle in the tree with `e` added: a set of
its edges contains a cycle exactly when it contains the fundamental cycle. -/
theorem fundamentalCycle_subset_iff (hT : T.IsSpanningTree G) (heG : e ∈ E(G)) (he : e ∉ E(T))
    {C : Set β} (hC : C ⊆ insert e E(T)) :
    fundamentalCycle G T e ⊆ C ↔ ¬ (G.restrict C).IsAcyclic := by
  have hS := hT.1.restrict_edgeSet
  have htree : (G.restrict E(T)).IsTree := hS.symm ▸ hT.2
  constructor
  · intro hsub hac
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet heG
    have heC : e ∈ C := hsub ⟨heG, .inl rfl, by
      rw [Set.insert_sdiff_self_of_notMem he, hS]; exact hT⟩
    refine ((isBridge_restrict_iff hxy).1 (hac ⟨heG, heC⟩)).2 (reflTransGen_restrict_mono ?_
      (reflTransGen_of_separating htree.2 (htree.1.2 hxy.left_mem hxy.right_mem).2))
    rintro f ⟨hf, hsep⟩
    refine ⟨hsub ((mem_fundamentalCycle_iff hT heG he hf).2 ⟨x, y, hxy, fun h => hsep ?_⟩),
      fun h => he (h ▸ hf)⟩
    rw [← hS, deleteEdges_restrict_singleton] at h
    exact h.2
  · rintro hac f ⟨hf, hfe, -, h⟩
    by_contra hfC
    exact hac (h.2.restrict_mono fun g hg => ⟨hC hg, fun hgf => hfC (hgf ▸ hg)⟩)

open Triangle

/-- Value. In the triangle the cut of the side `0` consists of this side, the side `2` and the edge
parallel to the side `0`. -/
theorem fundamentalCut_zero : fundamentalCut graph tree 0 = {0, 2, 3} := by
  ext f
  simp only [fundamentalCut, Set.mem_ofPred_eq, reachable_deleteEdges_zero]
  change (∃ x y, ends f = s(x, y) ∧ _) ↔ _
  revert f
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

/-- Value. In the triangle the cut of the side `1` consists of this side and the side `2`. -/
theorem fundamentalCut_one : fundamentalCut graph tree 1 = {1, 2} := by
  ext f
  simp only [fundamentalCut, Set.mem_ofPred_eq, reachable_deleteEdges_one]
  change (∃ x y, ends f = s(x, y) ∧ _) ↔ _
  revert f
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

/-- The fundamental cycles of the triangle, read off the fundamental cuts. -/
theorem mem_fundamentalCycle_triangle {e : Fin 5} (he : e ∈ ({2, 3, 4} : Set (Fin 5))) (f : Fin 5) :
    f ∈ fundamentalCycle graph tree e ↔
      f = e ∨ (f = 0 ∧ e ∈ ({0, 2, 3} : Set (Fin 5))) ∨ (f = 1 ∧ e ∈ ({1, 2} : Set (Fin 5))) := by
  have heT : e ∉ E(tree) := by
    rintro ⟨-, rfl | rfl⟩ <;> simp at he
  have hT := isSpanningTree_tree
  constructor
  · intro h
    rcases h.2.1 with hfe | ⟨-, rfl | rfl⟩
    · exact .inl hfe
    · exact .inr (.inl ⟨rfl, fundamentalCut_zero ▸
        (mem_fundamentalCycle_iff hT trivial heT ⟨trivial, by simp⟩).1 h⟩)
    · exact .inr (.inr ⟨rfl, fundamentalCut_one ▸
        (mem_fundamentalCycle_iff hT trivial heT ⟨trivial, by simp⟩).1 h⟩)
  · rintro (rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩)
    · refine ⟨trivial, .inl rfl, ?_⟩
      rwa [Set.insert_sdiff_self_of_notMem heT, hT.1.restrict_edgeSet]
    · exact (mem_fundamentalCycle_iff hT trivial heT ⟨trivial, by simp⟩).2
        (fundamentalCut_zero.symm ▸ h)
    · exact (mem_fundamentalCycle_iff hT trivial heT ⟨trivial, by simp⟩).2
        (fundamentalCut_one.symm ▸ h)

/-- Value. The side `2` closes the triangle. -/
theorem fundamentalCycle_two : fundamentalCycle graph tree 2 = {0, 1, 2} := by
  ext f
  rw [mem_fundamentalCycle_triangle (by simp)]
  fin_cases f <;> simp

/-- Value. The edge parallel to the side `0` forms a cycle with it. -/
theorem fundamentalCycle_three : fundamentalCycle graph tree 3 = {0, 3} := by
  ext f
  rw [mem_fundamentalCycle_triangle (by simp)]
  fin_cases f <;> simp

/-- Value. A loop is its own fundamental cycle. -/
theorem fundamentalCycle_four : fundamentalCycle graph tree 4 = {4} := by
  ext f
  rw [mem_fundamentalCycle_triangle (by simp)]
  fin_cases f <;> simp

end Published3.SpanningTreeSanity

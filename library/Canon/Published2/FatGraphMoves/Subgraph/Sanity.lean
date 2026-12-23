import Canon.Lemmas.Links2.GraphHomology.Examples
import Canon.Published2.FatGraphMoves.Subgraph

/-!
# Tests of the subgraphs that can be collapsed
-/

namespace Published2.FatGraphMoves.SubgraphSanity

open Graph GraphHomology

variable {V L : Type*}

/-- The whole graph and the empty set are subgraphs, one orientation of an edge is not. -/
theorem isSubgraph_values : IsSubgraph Graph.segment Set.univ ∧ IsSubgraph Graph.segment ∅ ∧
    ¬ IsSubgraph Graph.segment {true} :=
  ⟨fun _ _ => trivial, fun _ h => h.elim, fun h => by simpa [Graph.segment] using h true rfl⟩

/-- The two ends of a segment belong to one component, and to two when the edge is taken away. -/
theorem component_segment : component Graph.segment Set.univ false = Set.univ ∧
    component Graph.segment ∅ false = {false} := by
  refine ⟨Set.eq_univ_of_forall fun y => ?_, Set.eq_singleton_iff_unique_mem.2 ⟨⟨[], rfl, by simp⟩, ?_⟩⟩
  · cases y
    · exact ⟨[], rfl, by simp⟩
    · exact ⟨[true], ⟨rfl, rfl⟩, by simp⟩
  · rintro y ⟨p, hp, h⟩
    cases p with
    | nil => exact Eq.symm hp
    | cons e p => exact (h e (by simp)).elim

/-- The component of a vertex in the subgraph `S` contains with a vertex the ends of the edges of
`S` that start there. -/
theorem target_mem_component {Γ : LinkGraph V L} {S : Set L} {x : V} {e : L} (he : e ∈ S)
    (h : Γ.source e ∈ component Γ S x) : Γ.target e ∈ component Γ S x := by
  obtain ⟨p, hp, hS⟩ := h
  exact ⟨p ++ [e], (isEdgePath_append Γ).2 ⟨_, hp, rfl, rfl⟩, by
    simpa [or_imp, forall_and, he] using hS⟩

/-- A twist of the torus along the first loop leaves this loop invariant, and not the second one. -/
theorem isInvariant_torusTwist : IsInvariant torusTwist {0, 2} ∧ ¬ IsInvariant torusTwist {1, 3} := by
  refine ⟨?_, fun h => ?_⟩
  · rintro e (rfl | rfl) e' he' <;> simp_all [torusTwist]
  · have := h 1 (by simp) 0 (by simp [torusTwist])
    simp at this

/-- A closed path in a segment that does not backtrack has length zero. -/
theorem eq_nil_segment (x : Bool) (p : List Bool) (h : IsEdgePath Graph.segment x p x)
    (hr : IsReduced Graph.segment p) : p = [] := by
  match p with
  | [] => rfl
  | [e] =>
    obtain ⟨h1, h2⟩ := h
    have h3 : (!e) = e := h1.trans h2.symm
    simp at h3
  | e :: f :: p => exact ((List.isChain_cons_cons.1 hr).1 (by
      have h1 : (!f) = e := h.2.1
      simp [Graph.segment, ← h1])).elim

/-- A segment can be contracted if one of its ends is marked, and not if both are. -/
theorem isContractible_segment : IsContractible Graph.segment {true} Set.univ ∧
    ¬ IsContractible Graph.segment Set.univ Set.univ := by
  refine ⟨⟨fun _ _ => trivial, fun x p h hr _ => eq_nil_segment x p h hr, fun x =>
    Set.subsingleton_singleton.anti Set.inter_subset_right⟩, fun h => ?_⟩
  have h1 := h.subsingleton false
  rw [component_segment.1, Set.univ_inter] at h1
  exact absurd (h1 (Set.mem_univ true) (Set.mem_univ false)) (by decide)

/-- A loop cannot be contracted. -/
theorem not_isContractible_rose : ¬ IsContractible (rose Unit) ∅ Set.univ := fun h =>
  absurd (h.eq_nil () [((), true)] ⟨rfl, rfl⟩ (.singleton _) fun _ _ => trivial) (by simp)

/-- One orientation of an edge is no subgraph and so cannot be contracted. -/
theorem not_isContractible_half : ¬ IsContractible Graph.segment ∅ {true} :=
  fun h => isSubgraph_values.2.2 h.isSubgraph

/-- One orientation of an edge is no subgraph and so cannot be collapsed. -/
theorem not_isCollapsible_half : ¬ IsCollapsible sphereEdge ∅ {true} :=
  fun h => by simpa [sphereEdge] using h.isSubgraph true rfl

/-- A subgraph that can be contracted can be collapsed. -/
theorem IsContractible.isCollapsible {Γ : FatGraph V L} {P : Set V} {S : Set L}
    (h : IsContractible Γ.toLinkGraph P S) : IsCollapsible Γ P S := by
  refine ⟨h.isSubgraph, fun x => .inl ⟨Set.eq_empty_of_forall_notMem ?_, h.subsingleton x⟩⟩
  rintro e ⟨p, ⟨⟨y, hy⟩, hr, -⟩, hS, he⟩
  rw [h.eq_nil y p hy hr fun e he => (hS e he).1] at he
  simp at he

/-- A loop on the sphere can be collapsed, if its vertex is not marked. -/
theorem isCollapsible_sphereLoop : IsCollapsible sphereLoop ∅ Set.univ ∧
    ¬ IsCollapsible sphereLoop Set.univ Set.univ := by
  have hc : component sphereLoop.toLinkGraph Set.univ () = Set.univ :=
    Set.eq_univ_of_forall fun y => ⟨[], rfl, by simp⟩
  have hcore : core sphereLoop.toLinkGraph {e ∈ Set.univ | sphereLoop.source e ∈
      component sphereLoop.toLinkGraph Set.univ ()} = Set.univ :=
    Set.eq_univ_of_forall fun e => ⟨[e], ⟨⟨(), rfl, rfl⟩, .singleton e, by
      rintro _ ⟨⟩ _ ⟨⟩
      exact (sphereLoop.reverse_ne e).symm⟩, fun e _ => ⟨trivial, hc ▸ trivial⟩, by simp⟩
  refine ⟨⟨fun _ _ => trivial, fun x => .inr ⟨Set.inter_empty _, true, ?_, ?_⟩⟩, fun h => ?_⟩
  · rintro e he e' he' -
    have h1 : ∀ i : Bool, FatGraph.faceOf sphereLoop i = FatGraph.faceOf sphereLoop true → i = true :=
      fun i hi => by
        cases i
        exacts [(faceOf_sphereLoop_ne hi.symm).elim, rfl]
    rw [h1 e he, h1 e' he']
  · rw [hcore]
    refine (Set.eq_univ_of_forall fun e => ?_).symm
    cases e
    exacts [.inr rfl, .inl rfl]
  · obtain ⟨h1, -⟩ | ⟨h1, -⟩ := h.tree_or_circle ()
    · exact Set.univ_nonempty.ne_empty (hcore.symm.trans h1)
    · rw [hc, Set.inter_univ] at h1
      exact Set.univ_nonempty.ne_empty h1

/-- On the torus neither one of two crossing loops nor both together can be collapsed. -/
theorem not_isCollapsible_torusLoops : ¬ IsCollapsible torusLoops ∅ {0, 2} ∧
    ¬ IsCollapsible torusLoops ∅ Set.univ := by
  have h0 : ∀ S : Set (Fin 4), 0 ∈ S → ¬ IsCollapsible torusLoops ∅ S := fun S hS h => by
    obtain ⟨h1, -⟩ | ⟨-, i, h1, -⟩ := h.tree_or_circle ()
    · refine Set.eq_empty_iff_forall_notMem.1 h1 0 ⟨[0], ⟨⟨(), rfl, rfl⟩, .singleton _, ?_⟩, ?_, by simp⟩
      · rintro _ ⟨⟩ _ ⟨⟩
        exact (torusLoops.reverse_ne 0).symm
      · intro e he
        rw [List.mem_singleton.1 he]
        exact ⟨hS, [], rfl, by simp⟩
    · exact absurd (h1 (faceOf_torusLoops 0 i) (faceOf_torusLoops 1 i) rfl) (by decide)
  exact ⟨h0 _ (by simp), h0 _ trivial⟩

end Published2.FatGraphMoves.SubgraphSanity

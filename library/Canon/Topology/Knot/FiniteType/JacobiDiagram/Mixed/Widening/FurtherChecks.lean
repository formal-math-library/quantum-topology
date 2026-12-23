import Canon.Topology.Knot.FiniteType.JacobiDiagram.Mixed


namespace JacobiDiagram.MixedFurtherChecks

open JacobiDiagram (HalfEdge)

variable {X : TangleSkeleton} {Y : Type*}

def skeletonGraph (D : JacobiDiagram X Y) :
    SimpleGraph ({e // e ∈ D.ends} ⊕ (Fin X.circles ⊕ Fin X.arcs)) :=
  SimpleGraph.fromRel fun
    | .inl a, .inl b => b.1 = D.pair a.1 ∨ ∃ v k k', a.1 = .inner v k ∧ b.1 = .inner v k'
    | .inl a, .inr j => ∃ t, a.1 = .foot j t
    | .inr _, _ => False

theorem isBoundaryConnected_iff_forall_connectedComponent (D : JacobiDiagram X Y) :
    D.IsBoundaryConnected ↔ ∀ C : (skeletonGraph D).ConnectedComponent,
      (∃ j, Sum.inr j ∈ C.supp) ∨
        ∃ (y : Y) (n : ℕ) (h : HalfEdge.leg y n ∈ D.ends), Sum.inl ⟨.leg y n, h⟩ ∈ C.supp := by
  have hmem : ∀ a b, a ∈ D.ends → (b = D.pair a ∨ ∃ v k k', a = .inner v k ∧ b = .inner v k') →
      b ∈ D.ends := by
    rintro a b ha (rfl | ⟨v, k, k', rfl, rfl⟩)
    · by_contra hb
      rw [← D.pair_eq_self, D.pair_pair] at hb
      exact (D.pair_eq_self a).1 hb.symm ha
    · exact D.inner_mem v k k' ha
  constructor
  · intro h C
    induction C using SimpleGraph.ConnectedComponent.ind with
    | h w =>
    rcases w with ⟨e, he⟩ | j
    · obtain ⟨e', he', hr⟩ := h e he
      have key : ∀ b, Relation.ReflTransGen
          (fun a b => b = D.pair a ∨ ∃ v k k', a = .inner v k ∧ b = .inner v k') e b →
          ∃ hb : b ∈ D.ends, (skeletonGraph D).Reachable (.inl ⟨e, he⟩) (.inl ⟨b, hb⟩) := by
        intro b hb
        induction hb with
        | refl => exact ⟨he, SimpleGraph.Reachable.refl _⟩
        | @tail b c _ hbc ih =>
          obtain ⟨hb, hreach⟩ := ih
          refine ⟨hmem b c hb hbc, ?_⟩
          by_cases hbc' : b = c
          · subst hbc'
            exact hreach
          · refine hreach.trans (SimpleGraph.Adj.reachable ?_)
            rw [skeletonGraph, SimpleGraph.fromRel_adj]
            exact ⟨fun hh => hbc' (Subtype.ext_iff.1 (Sum.inl_injective hh)), Or.inl hbc⟩
      obtain ⟨he'm, hreach⟩ := key e' hr
      rcases e' with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
      · exact absurd he' (by simp [HalfEdge.isInner])
      · exact Or.inr ⟨y, n, he'm, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).2
          (SimpleGraph.ConnectedComponent.eq.2 hreach.symm)⟩
      · refine Or.inl ⟨j, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).2
          (SimpleGraph.ConnectedComponent.eq.2 (SimpleGraph.Reachable.symm ?_))⟩
        refine hreach.trans (SimpleGraph.Adj.reachable ?_)
        rw [skeletonGraph, SimpleGraph.fromRel_adj]
        exact ⟨Sum.inl_ne_inr, Or.inl ⟨t, rfl⟩⟩
    · exact Or.inl ⟨j, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).2 rfl⟩
  · intro h e he
    have key : ∀ w, (skeletonGraph D).Reachable (.inl ⟨e, he⟩) w →
        (∃ a : {x // x ∈ D.ends}, w = .inl a ∧ Relation.ReflTransGen
          (fun a b => b = D.pair a ∨ ∃ v k k', a = .inner v k ∧ b = .inner v k') e a.1) ∨
        ∃ e' : HalfEdge X Y, e'.isInner = false ∧ Relation.ReflTransGen
          (fun a b => b = D.pair a ∨ ∃ v k k', a = .inner v k ∧ b = .inner v k') e e' := by
      intro w hw
      rw [SimpleGraph.reachable_iff_reflTransGen] at hw
      induction hw with
      | refl => exact Or.inl ⟨⟨e, he⟩, rfl, Relation.ReflTransGen.refl⟩
      | @tail w w' _ hadj ih =>
        rcases ih with ⟨a, rfl, ha⟩ | hfin
        · rw [skeletonGraph, SimpleGraph.fromRel_adj] at hadj
          obtain ⟨-, hr⟩ := hadj
          rcases w' with b | j
          · refine Or.inl ⟨b, rfl, ha.tail ?_⟩
            rcases hr with hr | hr
            · exact hr
            · rcases hr with hr | ⟨v, k, k', h1, h2⟩
              · exact Or.inl (by rw [hr, D.pair_pair])
              · exact Or.inr ⟨v, k', k, h2, h1⟩
          · rcases hr with ⟨t, ht⟩ | hr
            · exact Or.inr ⟨a.1, by rw [ht]; rfl, ha⟩
            · exact hr.elim
        · exact Or.inr hfin
    rcases h ((skeletonGraph D).connectedComponentMk (.inl ⟨e, he⟩)) with ⟨j, hj⟩ | ⟨y, n, hl, hC⟩
    · rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at hj
      rcases key _ hj.symm with ⟨a, ha, -⟩ | hfin
      · exact absurd ha Sum.inr_ne_inl
      · exact hfin
    · rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at hC
      rcases key _ hC.symm with ⟨a, ha, hra⟩ | hfin
      · refine ⟨.leg y n, rfl, ?_⟩
        rw [← show a.1 = .leg y n from (Subtype.ext_iff.1 (Sum.inl_injective ha)).symm]
        exact hra
      · exact hfin

end JacobiDiagram.MixedFurtherChecks

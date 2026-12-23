import Canon.Topology.Knot.FiniteType.JacobiDiagram.Open


namespace JacobiDiagram.OpenWidening.LegGradingLabels

open JacobiDiagram

theorem reach_subset {Y : Type*} {D : JacobiDiagram (.twist 0) Y}
    {e₀ b : HalfEdge (.twist 0) Y} (h₀ : e₀ ∈ D.ends) (h : Relation.ReflTransGen D.Adj e₀ b) :
    b ∈ D.ends := by
  induction h with
  | refl => exact h₀
  | tail _ hab ih =>
    rcases hab with rfl | ⟨v, k, k', rfl, rfl⟩
    · by_contra hn
      exact (D.pair_eq_self _).1 (by rw [← (D.pair_eq_self _).2 hn, D.pair_pair]) ih
    · exact D.inner_mem v k k' ih

theorem components_eq {Y : Type*} {D : JacobiDiagram (.twist 0) Y} {e₀ : HalfEdge (.twist 0) Y}
    (h₀ : e₀ ∈ D.ends) (hc : ∀ e ∈ D.ends,
      Relation.ReflTransGen D.Adj e e₀ ∧ Relation.ReflTransGen D.Adj e₀ e) :
    D.components = {{b | Relation.ReflTransGen D.Adj e₀ b}} := by
  ext S
  simp only [components, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact Set.ext fun b => ⟨fun hb => (hc e he).2.trans hb, fun hb => (hc e he).1.trans hb⟩
  · rintro rfl; exact ⟨e₀, h₀, rfl⟩

theorem tripodId_reach : ∀ e ∈ (tripod (id : Fin 3 → Fin 3)).ends,
    Relation.ReflTransGen (tripod (id : Fin 3 → Fin 3)).Adj e (.inner 0 0) ∧
      Relation.ReflTransGen (tripod (id : Fin 3 → Fin 3)).Adj (.inner 0 0) e := by
  intro e he
  simp only [tripod, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨.refl, .refl⟩
  · exact ⟨.single (Or.inr ⟨0, 1, 0, rfl, rfl⟩), .single (Or.inr ⟨0, 0, 1, rfl, rfl⟩)⟩
  · exact ⟨.single (Or.inr ⟨0, 2, 0, rfl, rfl⟩), .single (Or.inr ⟨0, 0, 2, rfl, rfl⟩)⟩
  · exact ⟨.single (Or.inl (by decide)), .single (Or.inl (by decide))⟩
  · exact ⟨Relation.ReflTransGen.tail (b := .inner 0 1) (.single (Or.inl (by decide)))
        (Or.inr ⟨0, 1, 0, rfl, rfl⟩),
      Relation.ReflTransGen.tail (b := .inner 0 1) (.single (Or.inr ⟨0, 0, 1, rfl, rfl⟩))
        (Or.inl (by decide))⟩
  · exact ⟨Relation.ReflTransGen.tail (b := .inner 0 2) (.single (Or.inl (by decide)))
        (Or.inr ⟨0, 2, 0, rfl, rfl⟩),
      Relation.ReflTransGen.tail (b := .inner 0 2) (.single (Or.inr ⟨0, 0, 2, rfl, rfl⟩))
        (Or.inl (by decide))⟩

theorem tripodId_isBoundaryConnected : (tripod (id : Fin 3 → Fin 3)).IsBoundaryConnected :=
  fun e he => ⟨.leg 0 0, rfl, (tripodId_reach e he).1.tail (Or.inl (by decide))⟩

theorem tripodId_hasComponentLegs :
    (tripod (id : Fin 3 → Fin 3)).HasComponentLegs {3} ∧
      ¬ (tripod (id : Fin 3 → Fin 3)).HasComponentLegs {1, 2} := by
  have hC := components_eq (D := tripod (id : Fin 3 → Fin 3)) (by decide) tripodId_reach
  refine ⟨?_, ?_⟩
  · change ∃ c : Fin 1 ≃ (tripod (id : Fin 3 → Fin 3)).components,
      Finset.univ.val.map (fun i => ((c i : Set (HalfEdge (.twist 0) (Fin 3))) ∩
        ↑(tripod (id : Fin 3 → Fin 3)).legs).ncard) = {3}
    have hR : {b | Relation.ReflTransGen (tripod (id : Fin 3 → Fin 3)).Adj (.inner 0 0) b} ∈
        (tripod (id : Fin 3 → Fin 3)).components := by
      rw [hC]; exact Set.mem_singleton _
    have hT : ∀ T, T ∈ (tripod (id : Fin 3 → Fin 3)).components →
        T = {b | Relation.ReflTransGen (tripod (id : Fin 3 → Fin 3)).Adj (.inner 0 0) b} :=
      fun T h => by rw [hC] at h; exact h
    refine ⟨⟨fun _ => ⟨_, hR⟩, fun _ => 0, fun i => Subsingleton.elim _ _, fun S => Subtype.ext
      (hT S.1 S.2).symm⟩, ?_⟩
    rw [Finset.univ_unique, Finset.singleton_val, Multiset.map_singleton]
    show {({b | Relation.ReflTransGen (tripod (id : Fin 3 → Fin 3)).Adj (.inner 0 0) b} ∩
      ↑(tripod (id : Fin 3 → Fin 3)).legs).ncard} = ({3} : Multiset ℕ)
    rw [show {b | Relation.ReflTransGen (tripod (id : Fin 3 → Fin 3)).Adj (.inner 0 0) b} =
        ↑(tripod (id : Fin 3 → Fin 3)).ends from
      Set.ext fun b => ⟨reach_subset (by decide), fun hb => (tripodId_reach b hb).2⟩,
      ← Finset.coe_inter, Set.ncard_coe_finset]
    decide
  · rintro ⟨c, -⟩
    have h := Nat.card_congr c
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_coe_set_eq, hC,
      Set.ncard_singleton] at h
    simp at h

theorem tripodId_mem_gradedParts :
    RingQuot.mkAlgHom ℚ (AlgRel ℚ (Fin 3)) (FreeAlgebra.ι ℚ (tripod (id : Fin 3 → Fin 3))) ∈
        JacobiAlgebra.legGradedPart ℚ (Fin 3) 2 3 ∧
      RingQuot.mkAlgHom ℚ (AlgRel ℚ (Fin 3)) (FreeAlgebra.ι ℚ (tripod (id : Fin 3 → Fin 3))) ∈
        JacobiAlgebra.componentGradedPart ℚ (Fin 3) 2 {3} :=
  ⟨Submodule.subset_span ⟨_, ⟨tripodId_isBoundaryConnected, by decide, by decide⟩, rfl⟩,
    Submodule.subset_span
      ⟨_, ⟨tripodId_isBoundaryConnected, by decide, tripodId_hasComponentLegs.1⟩, rfl⟩⟩

theorem tripodId_legs_distinct_labels :
    HalfEdge.leg 0 0 ∈ (tripod (id : Fin 3 → Fin 3)).legs ∧
      HalfEdge.leg 1 1 ∈ (tripod (id : Fin 3 → Fin 3)).legs ∧ (0 : Fin 3) ≠ 1 ∧
        ¬ Subsingleton (Fin 3) := by
  refine ⟨by decide, by decide, by decide, fun h => absurd (h.elim 0 1) (by decide)⟩

theorem strut_mem_legGradedPart :
    RingQuot.mkAlgHom ℚ (AlgRel ℚ Unit) (FreeAlgebra.ι ℚ strut) ∈
      JacobiAlgebra.legGradedPart ℚ Unit 1 2 := by
  have hbc : strut.IsBoundaryConnected := fun e he =>
    ⟨e, by simp only [strut, Finset.mem_insert, Finset.mem_singleton] at he
           rcases he with rfl | rfl <;> rfl, .refl⟩
  exact Submodule.subset_span ⟨strut, ⟨hbc, by decide, by decide⟩, rfl⟩

end JacobiDiagram.OpenWidening.LegGradingLabels

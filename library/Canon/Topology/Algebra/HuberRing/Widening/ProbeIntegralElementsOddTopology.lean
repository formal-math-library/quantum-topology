import Canon.Topology.Algebra.HuberRing.Sanity

open Filter Topology

namespace HuberRingSanity.IntegralElementsProbe

/-- There is a topology on `ℚ` for which `ℚ` is not a Huber ring and the subring `ℚ` is a ring of
integral elements. -/
theorem exists_not_isHuberRing_and_isRingOfIntegralElements_top :
    ∃ t : TopologicalSpace ℚ,
      ¬ @IsHuberRing ℚ _ t ∧ @Subring.IsRingOfIntegralElements ℚ _ t ⊤ := by
  obtain ⟨t, ht⟩ : ∃ t : TopologicalSpace ℚ, ∀ U : Set ℚ,
      t.IsOpen U ↔ (U ⊆ Set.range ((↑) : ℤ → ℚ) ∨ U = Set.univ) := by
    refine ⟨{ IsOpen := fun U => U ⊆ Set.range ((↑) : ℤ → ℚ) ∨ U = Set.univ
              isOpen_univ := Or.inr rfl
              isOpen_inter := ?_
              isOpen_sUnion := ?_ }, fun U => Iff.rfl⟩
    · rintro U V (hU | rfl) (hV | rfl)
      · exact Or.inl (Set.inter_subset_left.trans hU)
      · exact Or.inl (Set.inter_subset_left.trans hU)
      · exact Or.inl (Set.inter_subset_right.trans hV)
      · exact Or.inr (Set.univ_inter _)
    · intro S hS
      by_cases h : ∀ U ∈ S, U ⊆ Set.range ((↑) : ℤ → ℚ)
      · exact Or.inl (Set.sUnion_subset h)
      · obtain ⟨U, hU, hU'⟩ := not_forall₂.mp h
        rcases hS U hU with h1 | rfl
        · exact absurd h1 hU'
        · exact Or.inr (Set.eq_univ_of_univ_subset (Set.subset_sUnion_of_mem hU))
  refine ⟨t, fun h => ?_, ?_⟩
  · letI : TopologicalSpace ℚ := t
    have : IsTopologicalRing ℚ := h.toIsTopologicalRing
    have hc : Continuous (fun x : ℚ => 2 * x) := continuous_const_mul 2
    have ho := (ht _).mp (hc.isOpen_preimage {1} ((ht _).mpr (Or.inl ?_)))
    · rcases ho with h1 | h1
      · obtain ⟨n, hn⟩ := h1 (show (1 / 2 : ℚ) ∈ (fun x : ℚ => 2 * x) ⁻¹' {1} by norm_num)
        have h2 : ((2 * n : ℤ) : ℚ) = 1 := by
          push_cast
          rw [hn]
          norm_num
        have h3 : 2 * n = 1 := by exact_mod_cast h2
        omega
      · have h0 : (0 : ℚ) ∈ (fun x : ℚ => 2 * x) ⁻¹' {1} := h1 ▸ Set.mem_univ 0
        norm_num at h0
    · rintro _ rfl
      exact ⟨1, Int.cast_one⟩
  · letI : TopologicalSpace ℚ := t
    have h0 : IsOpen ({0} : Set ℚ) :=
      (ht _).mpr (Or.inl (by rintro _ rfl; exact ⟨0, Int.cast_zero⟩))
    refine ⟨(ht _).mpr (Or.inr Subring.coe_top),
      isIntegrallyClosedIn_iff.mpr ⟨fun _ _ h => Subtype.ext h,
        fun {x} _ => ⟨⟨x, Subring.mem_top x⟩, rfl⟩⟩,
      fun x _ U hU => ⟨{0}, h0.mem_nhds (Set.mem_singleton 0), fun v hv s _ => ?_⟩⟩
    rw [Set.mem_singleton_iff.mp hv, zero_mul]
    exact mem_of_mem_nhds hU

/-- The give-back, one instance: `ℚ_2` is a Huber ring, and `ℤ_2` is a ring of integral elements of
it. -/
theorem isHuberRing_padic_two_and_isRingOfIntegralElements :
    IsHuberRing ℚ_[2] ∧ (PadicInt.subring 2).IsRingOfIntegralElements :=
  ⟨isHuberRing_padic_two, isRingOfIntegralElements_padicInt_subring_two⟩

end HuberRingSanity.IntegralElementsProbe

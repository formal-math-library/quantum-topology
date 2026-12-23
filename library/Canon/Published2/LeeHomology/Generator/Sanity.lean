/-
Tests for Lee's generators.
-/
import Canon.Diagram.SeifertResolution.Sanity
import Canon.Khovanov.Lee.Sanity
import Canon.Published2.KhovanovHomology.CoherentLabels.Sanity
import Canon.Published2.LeeHomology.Generator

/-!
# Tests for Lee's generators

* On one circle the generators are `v₋ + v₊` and `v₋ - v₊`, and the generators of a diagram form a
  basis of the chains.
* Lee's differential has the values of the source on the generators.  When two circles merge,
  `a ⊗ a`, `b ⊗ b` and `a ⊗ b` go to `2a`, `-2b` and `0`.  When a circle splits, `a` and `b` go to
  `a ⊗ a` and `b ⊗ b`.
* The generator of an orientation is a cycle of degree `0`, and its class is not zero.
-/

namespace Published2.LeeGeneratorSanity

open Diagram Diagram.Example KhovanovB LeeHomology

variable {D : PD}

/-! ### The vectors `a` and `b` -/

/-- On one circle the label `a` stands for `v₋ + v₊`. -/
theorem generator_a (s : D.State) [Unique (D.Circle s)] :
    generator (⟨s, fun _ => false⟩ : EnhancedState D) =
      Pi.single ⟨s, fun _ => true⟩ 1 + Pi.single ⟨s, fun _ => false⟩ 1 := by
  unfold generator
  rw [← (Equiv.funUnique (D.Circle s) Bool).symm.sum_comp, Fintype.sum_bool]
  simp [funext (uniqueElim_const (ι := D.Circle s) _)]

/-- On one circle the label `b` stands for `v₋ - v₊`. -/
theorem generator_b (s : D.State) [Unique (D.Circle s)] :
    generator (⟨s, fun _ => true⟩ : EnhancedState D) =
      Pi.single ⟨s, fun _ => true⟩ 1 - Pi.single ⟨s, fun _ => false⟩ 1 := by
  unfold generator
  rw [← (Equiv.funUnique (D.Circle s) Bool).symm.sum_comp, Fintype.sum_bool]
  simp [funext (uniqueElim_const (ι := D.Circle s) _), sub_eq_add_neg]

private theorem generator_eq (x : EnhancedState D) :
    generator x = LeeSanity.canonicalChain x.state x.label := by
  refine Finset.sum_congr rfl fun l _ => congrArg (· • _) (Finset.prod_congr rfl fun C _ => ?_)
  cases x.label C <;> cases l C <;> simp [LeeSanity.vecA, LeeSanity.vecB]

/-- The generators are linearly independent. -/
theorem linearIndependent_generator :
    LinearIndependent ℚ (generator : EnhancedState D → EnhancedState D → ℚ) := by
  rw [Fintype.linearIndependent_iff]
  intro g h x
  have h1 := congrArg (leeCoord x) h
  rw [map_sum, map_zero, Finset.sum_eq_single x] at h1
  · rw [map_smul, generator_eq, LeeSanity.canonicalChain_eq_smul, map_smul,
      leeCoord_leeCanonicalCycle, if_pos rfl, smul_eq_mul, smul_eq_mul, mul_one] at h1
    exact (mul_eq_zero.1 h1).resolve_right (LeeSanity.canonicalScale_ne_zero _ _)
  · intro y _ hy
    rw [map_smul, generator_eq, LeeSanity.canonicalChain_eq_smul, map_smul,
      leeCoord_leeCanonicalCycle, if_neg hy.symm, smul_zero, smul_zero]
  · exact fun h2 => absurd (Finset.mem_univ x) h2

/-- The generators span the chains. -/
theorem span_generator :
    Submodule.span ℚ (Set.range (generator : EnhancedState D → EnhancedState D → ℚ)) = ⊤ :=
  linearIndependent_generator.span_eq_top_of_card_eq_finrank'
    (Module.finrank_fintype_fun_eq_card ℚ).symm

/-! ### The differential -/

private theorem leeDifferential_generator {s t : D.State} (k : D.Circle s → Bool)
    (m : D.Circle t → Bool) (n : ℤ)
    (h1 : ∀ m', ∑ k' : D.Circle s → Bool, (∏ C, if k C = true ∧ k' C = false then -1 else 1) *
      leeIncidence D ⟨s, k'⟩ ⟨t, m'⟩ = n * ∏ C, if m C = true ∧ m' C = false then -1 else 1)
    (h2 : ∀ k' y, leeIncidence D ⟨s, k'⟩ y ≠ 0 → y.state = t) :
    leeDifferential D (generator ⟨s, k⟩) = (n : ℚ) • generator ⟨t, m⟩ := by
  funext y
  have h3 : leeDifferential D (generator ⟨s, k⟩) y = ((∑ k' : D.Circle s → Bool,
      (∏ C, if k C = true ∧ k' C = false then -1 else 1) * leeIncidence D ⟨s, k'⟩ y : ℤ) : ℚ) := by
    unfold generator
    push_cast
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [map_smul, Pi.smul_apply, LeeSanity.leeDifferential_single, smul_eq_mul]
  rw [h3, Pi.smul_apply, smul_eq_mul]
  obtain ⟨t', m'⟩ := y
  by_cases h4 : t' = t
  · subst h4
    rw [h1, generator_eq, (LeeSanity.leeCanonical_chain_apply t' m).1]
    push_cast
    rfl
  · rw [generator_eq, (LeeSanity.leeCanonical_chain_apply t m).2 _ h4, mul_zero,
      Finset.sum_eq_zero fun k' _ => ?_, Int.cast_zero]
    rw [not_not.1 fun h5 => h4 (h2 k' _ h5), mul_zero]

/-- When two circles merge, `a ⊗ a` goes to `2a`. -/
theorem merge_a_a : leeDifferential kink (generator ⟨fun _ => false, fun _ => false⟩) =
    (2 : ℚ) • generator ⟨fun _ => true, fun _ => false⟩ :=
  leeDifferential_generator _ _ 2 (by decide +kernel) (by decide +kernel)

/-- When two circles merge, `b ⊗ b` goes to `-2b`. -/
theorem merge_b_b : leeDifferential kink (generator ⟨fun _ => false, fun _ => true⟩) =
    (-2 : ℚ) • generator ⟨fun _ => true, fun _ => true⟩ := by
  exact_mod_cast leeDifferential_generator (D := kink) (fun _ => true) (fun _ => true) (-2)
    (by decide +kernel) (by decide +kernel)

/-- When two circles merge, `a ⊗ b` goes to `0`. -/
theorem merge_a_b (k : kink.Circle (fun _ => false) → Bool)
    (hk : k (kink.dartCircle _ ((0 : Fin 1), (0 : ZMod 4))) ≠
      k (kink.dartCircle _ ((0 : Fin 1), (2 : ZMod 4)))) :
    leeDifferential kink (generator ⟨fun _ => false, k⟩) = 0 := by
  rw [generator_eq]
  exact LeeSanity.leeCanonical_isCycle kink.isPlanar _ k fun (c : Fin 1) => by
    rwa [Subsingleton.elim c 0]

/-- When a circle splits, `a` goes to `a ⊗ a`. -/
theorem split_a : leeDifferential kinkNeg (generator ⟨fun _ => false, fun _ => false⟩) =
    generator ⟨fun _ => true, fun _ => false⟩ := by
  simpa using leeDifferential_generator (D := kinkNeg) (fun _ => false) (fun _ => false) 1
    (by decide +kernel) (by decide +kernel)

/-- When a circle splits, `b` goes to `b ⊗ b`. -/
theorem split_b : leeDifferential kinkNeg (generator ⟨fun _ => false, fun _ => true⟩) =
    generator ⟨fun _ => true, fun _ => true⟩ := by
  simpa using leeDifferential_generator (D := kinkNeg) (fun _ => true) (fun _ => true) 1
    (by decide +kernel) (by decide +kernel)

/-! ### Canonical generators -/

/-- Lee's canonical generators.  Label the circles of the resolution that respects an orientation
coherently: the generator is a cycle, and its class is not zero and has the degree `0`. -/
theorem canonical {o : D.Orientation} {x : EnhancedState D}
    (h : ∀ d, KhovanovHomology.IsCoherentAt D o x d) : ∃ z : LinearMap.ker (leeDifferential D),
      (z : EnhancedState D → ℚ) = generator x ∧ (Submodule.Quotient.mk z : LeeHomology D) ≠ 0 ∧
        (Submodule.Quotient.mk z : LeeHomology D) ∈ leeHomologyDegree D o 0 := by
  have hx : x.IsAlternating := fun c =>
    (KhovanovHomology.CoherentLabelsSanity.labelAt_opp h (c, 0)).symm
  have hz : generator x ∈ LinearMap.ker (leeDifferential D) := by
    rw [generator_eq]
    exact LinearMap.mem_ker.2 (LeeSanity.leeCanonical_isCycle D.isPlanar _ _ hx)
  refine ⟨⟨_, hz⟩, rfl, ?_, (mem_leeHomologyDegree_iff o 0 _).2 ⟨_, fun y hy => ?_, rfl⟩⟩
  · rw [LeeSanity.mk_canonicalChain D.isPlanar ⟨x, hx⟩ _ (generator_eq x)]
    exact smul_ne_zero (LeeSanity.canonicalScale_ne_zero _ _) (leeCanonical_ne_zero D.isPlanar _)
  · refine LeeSanity.height_sub_of_state_eq_orientedState o y (not_not.1 fun hne => hy ?_)
    refine (congrFun (generator_eq x) y).trans
      ((LeeSanity.leeCanonical_chain_apply x.state x.label).2 y fun h1 => hne ?_)
    rw [h1, KhovanovHomology.CoherentLabelsSanity.state_eq h]
    exact PD.SeifertResolutionSanity.seifertResolution_eq_orientedState D o

end Published2.LeeGeneratorSanity

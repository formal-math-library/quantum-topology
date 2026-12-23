/-
Tests for the stabilisation of closed braids.
-/
import Canon.Braid.Stabilisation.Sanity
import Canon.Published3.Braid.GrowthMove

/-!
# Tests for `Published3.Braid.GrowthMove`

* Examples: the stabilisations of braids, with a positive or a negative crossing; the braid
  `σ 0 * σ 1` of the unknot is reached from the trivial braid on one strand in two steps.
* The relation depends on the closed braids only, and the number of strands grows by one.
* With their inverses the stabilisations generate Markov equivalence.
* Non-examples: a conjugation, a destabilisation, the adding of a straight strand, and two
  stabilisations at once.
-/

namespace Published3.Braid.GrowthMoveSanity

open _root_.Braid BraidGroup _root_.Braid.Stabilisation

/-- A stabilisation of a braid is one of its closed braid. -/
theorem growthMove_of_isStabilisation {x y : Σ n, BraidGroup n} (h : IsStabilisation x y) :
    GrowthMove x y :=
  ⟨1, y, 1, by simpa using h, by simp⟩

/-- Example: from the trivial braid on one strand to the generator of `B_2`, and from there to the
braid `σ 0 * σ 1`; all three close to the unknot. -/
theorem growthMove_unknot :
    GrowthMove ⟨1, 1⟩ ⟨2, σ 0⟩ ∧ GrowthMove ⟨2, σ 0⟩ ⟨3, σ 0 * σ 1⟩ := by
  refine ⟨growthMove_of_isStabilisation ⟨0, rfl, Or.inl ?_⟩,
    growthMove_of_isStabilisation ⟨1, rfl, Or.inl ?_⟩⟩
  · rw [map_one, one_mul]
  · rw [inclSucc_gen]
    rfl

/-- Example: the new crossing may be negative. -/
theorem growthMove_negative : GrowthMove ⟨1, 1⟩ ⟨2, (σ 0)⁻¹⟩ := by
  refine growthMove_of_isStabilisation ⟨0, rfl, Or.inr ?_⟩
  rw [map_one, one_mul]

/-- The relation depends on the closed braids only. -/
theorem growthMove_conj_iff {m n : ℕ} (a b : BraidGroup m) (c d : BraidGroup n) :
    GrowthMove ⟨m, a⁻¹ * b * a⟩ ⟨n, c⁻¹ * d * c⟩ ↔ GrowthMove ⟨m, b⟩ ⟨n, d⟩ := by
  have key {m n : ℕ} {b : BraidGroup m} {d : BraidGroup n} (a : BraidGroup m) (c : BraidGroup n)
      (h : GrowthMove ⟨m, b⟩ ⟨n, d⟩) : GrowthMove ⟨m, a⁻¹ * b * a⟩ ⟨n, c⁻¹ * d * c⟩ := by
    obtain ⟨α, ⟨k, z⟩, β, hz, h⟩ := h
    obtain rfl : n = k := congrArg Sigma.fst h
    obtain rfl : d = β⁻¹ * z * β := eq_of_heq (Sigma.mk.inj_iff.1 h).2
    exact ⟨a⁻¹ * α, ⟨n, z⟩, β * c, by simpa [mul_assoc] using hz, by simp [mul_assoc]⟩
  refine ⟨fun h => ?_, key a c⟩
  simpa [mul_assoc] using key a⁻¹ c⁻¹ h

/-- A stabilisation of a closed braid is a sequence of Markov moves. -/
theorem markovEquiv_of_growthMove {x y : Σ n, BraidGroup n} (h : GrowthMove x y) :
    MarkovEquiv x y := by
  obtain ⟨α, z, β, hz, rfl⟩ := h
  have h1 : MarkovEquiv x ⟨x.1, α⁻¹ * x.2 * α⟩ := .rel _ _ (Or.inl ⟨α, rfl⟩)
  have h3 : MarkovEquiv z ⟨z.1, β⁻¹ * z.2 * β⟩ := .rel _ _ (Or.inl ⟨β, rfl⟩)
  exact (h1.trans _ _ _ (.rel _ _ (Or.inr (Or.inl hz)))).trans _ _ _ h3

/-- **Stabilisations of closed braids and their inverses generate Markov equivalence.** -/
theorem eqvGen_growthMove_iff {x y : Σ n, BraidGroup n} :
    Relation.EqvGen GrowthMove x y ↔ MarkovEquiv x y := by
  constructor
  · intro h
    induction h with
    | rel x y h => exact markovEquiv_of_growthMove h
    | refl x => exact .refl x
    | symm x y _ h => exact h.symm _ _
    | trans x y z _ _ h h' => exact h.trans _ _ _ h'
  · intro h
    induction h with
    | rel x y h =>
      rcases h with ⟨α, rfl⟩ | h | h
      · obtain ⟨_ | n, γ⟩ := x
        · have : Subsingleton (BraidGroup 0) := subsingleton_of_le_one zero_le_one
          rw [Subsingleton.elim (α⁻¹ * γ * α) γ]
          exact .refl _
        · -- conjugate braids have the same stabilisations
          have h : GrowthMove ⟨n + 1, γ⟩ ⟨n + 2, inclSucc _ γ * σ (n := n + 2) (Fin.last n)⟩ :=
            growthMove_of_isStabilisation ⟨Fin.last n, rfl, Or.inl rfl⟩
          refine (Relation.EqvGen.rel _ _ h).trans _ _ _ (Relation.EqvGen.rel _ _ ?_).symm
          simpa using (growthMove_conj_iff α γ 1 _).2 h
      · exact .rel _ _ (growthMove_of_isStabilisation h)
      · exact (Relation.EqvGen.rel _ _ (growthMove_of_isStabilisation h)).symm
    | refl x => exact .refl x
    | symm x y _ h => exact h.symm _ _
    | trans x y z _ _ h h' => exact h.trans _ _ _ h'

/-- A stabilisation raises the number of strands by one. -/
theorem growthMove_fst {x y : Σ n, BraidGroup n} (h : GrowthMove x y) : y.1 = x.1 + 1 := by
  obtain ⟨α, z, β, ⟨i, -, rfl | rfl⟩, rfl⟩ := h <;> rfl

/-- Non-example: a conjugation is no stabilisation. -/
theorem not_growthMove_conj {n : ℕ} (α γ : BraidGroup n) :
    ¬ GrowthMove ⟨n, γ⟩ ⟨n, α⁻¹ * γ * α⟩ := fun h => by
  simpa using growthMove_fst h

/-- Non-example: a destabilisation is no stabilisation. -/
theorem not_growthMove_destab : ¬ GrowthMove ⟨2, σ 0⟩ ⟨1, 1⟩ := fun h => by
  simpa using growthMove_fst h

/-- Non-example: two strands are not added at once. -/
theorem not_growthMove_two_strands : ¬ GrowthMove ⟨1, 1⟩ ⟨3, σ 0 * σ 1⟩ := fun h => by
  simpa using growthMove_fst h

/-- Non-example: no straight strand is added; the links are different. -/
theorem not_growthMove_add_strand : ¬ GrowthMove ⟨1, 1⟩ ⟨2, 1⟩ := fun h =>
  not_markovEquiv_one_two (markovEquiv_of_growthMove h)

end Published3.Braid.GrowthMoveSanity

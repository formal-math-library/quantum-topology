import Canon.Braid.KimRolfsenOrder.Proofs
import Canon.Lemmas.StandardForms.PureBraidOrder.Positive
import Canon.StandardForms.PureBraidOrder.Statements

/-!
# Proof of the theorem of Kim and Rolfsen on positive pure braids

The earlier proofs give the free subgroups of the strands, the unique factorisation, the
bi-invariant ordering and the least elements.  That a non-trivial positive pure braid exceeds the
identity is proved along the combing.
-/

namespace StandardForms.PureBraidOrder

open Braid Braid.PureBraidGroup

/-- The theorem of Kim and Rolfsen on positive pure braids.

Route: the source quotes the theorem from Kim and Rolfsen without proof.  Freeness of the
subgroup of each strand and unique combing:
`Braid.PureBraidGroup.combing_magnus_biOrdering_proved`, through the injective homomorphisms
`Braid.PureBraidGroup.strandHom`.  Bi-invariance: the Magnus ordering is preserved by Artin's
action (`Braid.PureBraidGroup.kimRolfsenLT_biInvariant`).  Positive braids exceed the identity:
`StandardForms.PureBraidOrder.combedLT_one_of_positive`, by induction on the number of strands,
the exponents of the last factor being crossing numbers of a positive word.  Least elements:
`Braid.PureBraidGroup.positive_pure_wellOrdered_proved`. -/
theorem kimRolfsen_positive_wellOrdered_proved (n : ℕ) (hn : 2 ≤ n) :
    (∃ e : (j : Fin n) → FreeGroup (Fin j) ≃* ↥(Subgroup.closure
          {x : ↥(PureBraidGroup n) | ∃ i : Fin n, i < j ∧ (x : BraidGroup n) = A i j}),
        (∀ (j : Fin n) (i : Fin j), ((e j (FreeGroup.of i) : ↥(PureBraidGroup n)) : BraidGroup n) =
          A (Fin.castLE j.isLt.le i) j) ∧
        ∀ b : (j : Fin n) → FreeGroup (Fin j), combedProduct n b =
          ((List.finRange n).map fun j => (e j (b j) : ↥(PureBraidGroup n))).prod) ∧
      (∀ β : ↥(PureBraidGroup n), ∃! c : Fin n → ↥(PureBraidGroup n),
        (∀ j, c j ∈ Subgroup.closure
          {x : ↥(PureBraidGroup n) | ∃ i : Fin n, i < j ∧ (x : BraidGroup n) = A i j}) ∧
        ((List.finRange n).map c).prod = β) ∧
      Function.Bijective (combedProduct n) ∧
      (∀ k : ℕ, Function.Injective (FreeGroup.magnus ℤ (Fin k))) ∧
      IsStrictTotalOrder ↥(PureBraidGroup n) KimRolfsenLT ∧
      (∀ β β' γ δ : ↥(PureBraidGroup n),
        KimRolfsenLT β β' → KimRolfsenLT (γ * β * δ) (γ * β' * δ)) ∧
      (∀ β : ↥(PureBraidGroup n),
        (β : BraidGroup n) ∈ positiveSubmonoid n → β ≠ 1 → KimRolfsenLT 1 β) ∧
      ∀ S : Set ↥(PureBraidGroup n), S.Nonempty →
        (∀ β ∈ S, (β : BraidGroup n) ∈ positiveSubmonoid n) →
          ∃ b ∈ S, ∀ c ∈ S, c ≠ b → KimRolfsenLT b c := by
  obtain ⟨-, hfactor, hbij, -, -⟩ := combing_magnus_biOrdering_proved n hn
  obtain ⟨hmagnus, -, hord, hinv, hwell⟩ := positive_pure_wellOrdered_proved n hn
  refine ⟨⟨fun j => (MonoidHom.ofInjective (strandHom_injective j)).trans
      (MulEquiv.subgroupCongr (range_strandHom j)), fun j i => ?_, fun b => rfl⟩,
    hfactor, hbij, hmagnus, hord, hinv, fun β hβ hne => ?_, hwell⟩
  · show ((strandHom n j (FreeGroup.of i) : ↥(PureBraidGroup n)) : BraidGroup n) = _
    rw [strandHom, FreeGroup.lift_apply_of]
  · exact (kimRolfsenLT_iff 1 β).mpr (combedLT_one_of_positive n β hβ hne)

end StandardForms.PureBraidOrder

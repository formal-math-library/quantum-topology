import Canon.StandardForms.QuasiHopfIntegrals.Statements
import Canon.Lemmas.StandardForms.QuasiHopfIntegrals.Dimension

/-!
# Proof that the integrals of a quasi-Hopf algebra form lines

The dimensions of the spaces of left and right integrals are computed in
`Canon.Lemmas.StandardForms.QuasiHopfIntegrals.Dimension`; a space of dimension one is spanned
by each of its non-zero elements.
-/

namespace StandardForms.QuasiHopfIntegrals

/-- Proof of `finrank_integrals_eq_one`.

Route: a departure from the published proof, which cites Corollary 6.4.5, the Frobenius property
obtained from finite tensor categories; here the endomorphisms of `H` are, as the tensor product
of the regular representation with its dual, free of rank `dim H`
(`StandardForms.QuasiHopfIntegrals.freeToEnd_bijective`) with invariants the maps `y ↦ β * y * a`
(`StandardForms.QuasiHopfIntegrals.exists_mulBetween_eq`), so the left integrals form a line
(`StandardForms.QuasiHopfIntegrals.finrank_leftIntegrals`); as in the source, the antipode
carries this to the right integrals (`StandardForms.QuasiHopfIntegrals.finrank_rightIntegrals`). -/
theorem finrank_integrals_eq_one_proved {k H : Type*} [Field k] [Ring H] [Algebra k H]
    [FiniteDimensional k H] (Q : Hopf.QuasiBialgebra k H) (hQ : Q.IsQuasiHopf) :
    (Module.finrank k Q.counit.leftIntegrals = 1 ∧
      ∃ Λ ∈ Q.counit.leftIntegrals, Λ ≠ 0 ∧
        ∀ Λ' ∈ Q.counit.leftIntegrals, Λ' ≠ 0 → ∃ c : k, c ≠ 0 ∧ Λ' = c • Λ) ∧
    (Module.finrank k Q.counit.rightIntegrals = 1 ∧
      ∃ Λ ∈ Q.counit.rightIntegrals, Λ ≠ 0 ∧
        ∀ Λ' ∈ Q.counit.rightIntegrals, Λ' ≠ 0 → ∃ c : k, c ≠ 0 ∧ Λ' = c • Λ) := by
  have key : ∀ I : Submodule k H, Module.finrank k I = 1 →
      ∃ Λ ∈ I, Λ ≠ 0 ∧ ∀ Λ' ∈ I, Λ' ≠ 0 → ∃ c : k, c ≠ 0 ∧ Λ' = c • Λ := by
    intro I hI
    obtain ⟨⟨Λ, hΛ⟩, hne, hspan⟩ := finrank_eq_one_iff'.1 hI
    refine ⟨Λ, hΛ, fun h => hne (Subtype.ext h), fun Λ' hΛ' h' => ?_⟩
    obtain ⟨c, hc⟩ := hspan ⟨Λ', hΛ'⟩
    have hc' : c • Λ = Λ' := congrArg Subtype.val hc
    refine ⟨c, fun h0 => h' ?_, hc'.symm⟩
    rw [← hc', h0, zero_smul]
  obtain ⟨S, α, β, hA, hbij⟩ := hQ
  have hl := finrank_leftIntegrals Q hA
  have hr := finrank_rightIntegrals Q hA hbij
  exact ⟨⟨hl, key _ hl⟩, hr, key _ hr⟩

end StandardForms.QuasiHopfIntegrals

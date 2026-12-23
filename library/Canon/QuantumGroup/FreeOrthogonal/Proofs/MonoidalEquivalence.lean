import Canon.Lemmas.QuantumGroup.FreeOrthogonal.MonoidalEquivalence
import Canon.QuantumGroup.FreeOrthogonal.Statements

/-!
# Monoidal equivalence of `O⁺(F)` with `SU_q(2)`

The deformation parameter of an admissible matrix exists and is unique, and the free orthogonal
quantum group is unitarily monoidally equivalent to `SU_q(2)`.
-/

open CategoryTheory MonoidalCategory Matrix

namespace CompactMatrixQuantumGroup

/-- `O⁺(F)` is monoidally equivalent to `SU_q(2)` for the unique deformation parameter `q`, whose
sign is opposite to that of `c`.

Route: the source deduces the equivalence of `A_o(F)` and `A_o(F₁)` from its theorem on the unitary
fiber functors of `A_o(F)`, and `SU_q(2)` is one of the `A_o(F₁)`. Here both fundamental matrices
are Temperley–Lieb models of cup data (`FreeOrth.isTLModel_freeOrthogonal`,
`FreeOrth.isTLModel_SUq`), with the same parameter for the right `q`
(`FreeOrth.existsUnique_qParameter`). Departures: no fiber functor is formed, nor is the uniqueness
of fiber functors used: the equivalence sends a corepresentation to a linked one
(`FreeOrth.EquivData.isMonoidallyEquivalent`). In place of the cited results of Banica, the fusion
rules and the surjectivity and faithfulness of the Temperley–Lieb map, we construct the GNS
representation of a completely positive expectation onto the Temperley–Lieb operators
(`FreeOrth.gnsMat`), and faithfulness follows from the uniqueness of Temperley–Lieb pairs
(`FreeOrth.TLPair.unique`). -/
theorem freeOrthogonal_isMonoidallyEquivalent_SUq_proved {n : ℕ} (hn : 2 ≤ n)
    (F : GL (Fin n) ℂ) (c : ℝ) (hF : IsAdmissibleParameter F c) :
    (∃! q : ℝ, IsDeformationParameter F c q) ∧
      ∀ (q : ℝ) (hq : IsDeformationParameter F c q),
        q * c < 0 ∧ IsMonoidallyEquivalent (freeOrthogonal F) (SUq q hq.2.1) := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨FreeOrth.existsUnique_qParameter hn
    (FreeOrth.ne_zero_of_mul_conj ((Matrix.isUnit_iff_isUnit_det _).1 F.isUnit) hF) hF,
    fun q hq => ⟨FreeOrth.mul_neg_of_isDeformationParameter hn hF hq,
      FreeOrth.isMonoidallyEquivalent_SUq hn hF hq⟩⟩

end CompactMatrixQuantumGroup

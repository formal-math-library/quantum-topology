/-
Proof of Torres symmetry with sign and parity.
-/
import Canon.Lemmas.StandardForms.Torres.ClosedBraid
import Canon.Lemmas.StandardForms.Torres.DeficiencyOne
import Canon.StandardForms.Torres.Statements

/-!
# Torres symmetry with sign and parity: proof

The coloured Burau matrices of a closed braid form of the link are unitary for a triangular form,
which gives the functional equation of its principal cofactors.
-/

open scoped Manifold
open Metric AddMonoidAlgebra

namespace StandardForms.Torres

/-- Torres symmetry of the multivariable Alexander polynomial, with the sign `(-1) ^ μ` and the
parities of the exponents.

Route: the source states the result without proof, citing Torres and Torres–Fox, and says that
the method of its reduction formula gives it.  Departure: neither Seifert surfaces nor the dual
presentations of Torres–Fox are used.  The link is a closed braid
(`Knot.Link.exists_isClosedBraidFrom_isotopic_toSphere`), whose Artin relators, the last of which
follows from the others, give the presentation of deficiency one
(`StandardForms.Torres.exists_deficiencyOne_presentation`).  A Fox polynomial is an order of the
Alexander module, and a principal cofactor of one minus the coloured Burau matrix is `t - 1`
times it (`Burau.associated_adjugate_one_sub_colBurau`).  These matrices preserve a triangular form
(`StandardForms.Torres.colBurau_inv_mul_colForm_mul_transpose`), which relates the cofactors at
the colours and at their inverses (`StandardForms.Torres.det_mul_adjugate_inv_eq`); the sign is
the sign of the permutation of the strands, and the exponents come from the determinant, that is
linking numbers plus self-crossings, whose parity is that of the number of strands less one
(`StandardForms.Torres.neg_one_zpow_selfCrossing`,
`StandardForms.Torres.exists_symmetry_exponents`).  The units of the Laurent ring are the signed
monomials (`AddMonoidAlgebra.int_isUnit_iff`). -/
theorem torres_symmetry_sign_parity_proved {μ : ℕ} (hμ : 2 ≤ μ)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) μ) :
    (∀ x : L.complement, ∃ (n : ℕ) (r : Fin n → FreeGroup (Fin (n + 1))),
      Nonempty (PresentedGroup (Set.range r) ≃* FundamentalGroup L.complement x)) ∧
      (∃ Δ, L.IsFoxAlexanderPolynomial Δ) ∧
      (∀ Δ Δ', L.IsFoxAlexanderPolynomial Δ → L.IsFoxAlexanderPolynomial Δ' →
        ∃ a : Fin μ → ℤ, Δ' = single a 1 * Δ ∨ Δ' = -(single a 1 * Δ)) ∧
      ∀ Δ, L.IsFoxAlexanderPolynomial Δ → ∃ ν : Fin μ → ℤ,
        mapDomain (fun s : Fin μ → ℤ => -s) Δ =
            (-1) ^ μ * single (fun i => ν i - 1) 1 * Δ ∧
          (Δ ≠ 0 → ∀ i,
            ν i ≡ ∑ j ∈ Finset.univ.erase i, L.sphereLinkingNumber i j [ZMOD 2]) := by
  have := L.pathConnectedSpace_complement_sphere
  obtain ⟨x⟩ := (inferInstance : Nonempty L.complement)
  refine ⟨exists_deficiencyOne_presentation hμ L, ?_, fun Δ Δ' h h' => ?_, fun Δ h => ?_⟩
  · obtain ⟨n, r, ⟨e⟩⟩ := exists_deficiencyOne_presentation hμ L x
    exact Knot.Link.exists_isFoxAlexanderPolynomial_of_mulEquiv (by omega) r e
  · obtain ⟨u, hu⟩ := h.associated_of_pos h' (by omega : 0 < μ)
    obtain ⟨a, ha⟩ := AddMonoidAlgebra.int_isUnit_iff.1 u.isUnit
    refine ⟨a, ?_⟩
    rcases ha with ha | ha
    · left
      rw [← hu, ha, mul_comm]
    · right
      rw [← hu, ha, single_neg, mul_neg, mul_comm]
  · obtain ⟨ν, hν, hpar⟩ :=
      exists_symmetry_exponents hμ L (h.isMultivariableAlexanderPolynomial_of_pos (by omega))
    exact ⟨ν, hν, fun _ => hpar⟩

end StandardForms.Torres

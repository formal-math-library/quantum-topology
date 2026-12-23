import Canon.ToricCode.Statements
import Canon.Lemmas.ToricCode.Operators
import Canon.CombinatorialMap.Witnesses.SquareTorus

/-!
# The toric code is a quantum error-correcting code: proof
-/

namespace ToricCode

open Quantum

/-- The toric code on the `L × L` torus has a four-dimensional ground space, which is a quantum
code of distance `L`: it detects every error on fewer than `L` qubits, and it satisfies the
Knill–Laflamme conditions for the errors on at most `⌊(L - 1) / 2⌋` qubits.

Route: Kitaev's stabiliser argument, in cohomological form. The ground space is the common fixed
space of the commuting vertex and face operators, because each term of the Hamiltonian preserves
the norm (`groundSpace_neg_sum_smul`). A fixed vector is a function on bit patterns of the edges
that is supported on mod 2 cocycles and invariant under coboundaries, so the space is spanned by
the indicator vectors of the four classes of `H¹(T²; ℤ/2)` (`fixed_iff_mem_span`,
`finrank_span_classVec`); the computation of `H¹` is done by hand on the lattice
(`IsCocycle.exists_eq_coboundary`). A cocycle supported on fewer than `L` edges is a coboundary
and every class has a representative avoiding fewer than `L` given edges, which gives
`P O P = c P` (`inner_classVec_apply_classVec`). Departure: the published argument expands `O`
in Pauli operators and uses their commutation with the stabilisers; here the matrix elements of
`O` between the class vectors are computed directly. The distance is not larger than `L`, because
the product of `σᶻ` over the `L` horizontal edges of a row acts on the class vectors by signs that
depend on the class (`pauliZString_rowLoop_classVec`). The Knill–Laflamme conditions follow
because `E₁† E₂` is supported on the union of the two supports. -/
theorem toricCode_errorCorrecting_proved (L : ℕ) [NeZero L] (hL : 2 ≤ L) (Je Jm : ℝ)
    (hJe : 0 < Je) (hJm : 0 < Jm) :
    hamiltonian L Je Jm = (CombinatorialMapB.squareTorus L).toricHamiltonian Je Jm ∧
    Quantum.groundSpace (hamiltonian L Je Jm) = codeSpace L ∧
    Module.finrank ℂ (Quantum.groundSpace (hamiltonian L Je Jm)) = 4 ∧
    Quantum.codeDistance (Quantum.groundSpace (hamiltonian L Je Jm)) = L ∧
    (∀ k < L, Quantum.Detects (Quantum.groundSpace (hamiltonian L Je Jm)) k) ∧
    Quantum.KnillLaflamme (Quantum.groundSpace (hamiltonian L Je Jm)) ((L - 1) / 2) := by
  have hspan := groundSpace_hamiltonian_eq_span L Je Jm hJe hJm
  have hdetect : ∀ k < L, Quantum.Detects (Quantum.groundSpace (hamiltonian L Je Jm)) k := by
    rintro k hk O ⟨j, hj, S, rfl, hO⟩
    exact exists_starProjection_mul_mul_eq_smul L _ hspan S (hj.trans_lt hk) O hO
  refine ⟨?_, SetLike.coe_injective (coe_groundSpace_hamiltonian L Je Jm hJe hJm), ?_, ?_,
    hdetect, ?_⟩
  · have h1 : ∀ p, (CombinatorialMapB.squareTorus L).dual.star p = faceVec L p :=
      fun p => CombinatorialMapB.squareTorus_dual_star L p
    have h2 : ∀ v, (CombinatorialMapB.squareTorus L).star v = starVec L v :=
      fun v => CombinatorialMapB.squareTorus_star L v
    simp only [hamiltonian, vertexOp_eq_pauliXString, plaquetteOp_eq_pauliZString,
      CombinatorialMapB.toricHamiltonian, h1, h2]
  · rw [hspan]
    exact finrank_span_classVec L
  · obtain ⟨S, O, hS, hO, hc⟩ := exists_card_eq_not_starProjection_mul_mul_eq_smul L _ hspan
    refine le_antisymm (iInf₂_le L fun h => hc (h O ⟨L, le_rfl, S, hS, hO⟩))
      (le_iInf₂ fun k hk => ?_)
    exact_mod_cast not_lt.mp fun hlt => hk (hdetect k hlt)
  · rintro E₁ E₂ ⟨k₁, hk₁, S₁, rfl, hE₁⟩ ⟨k₂, hk₂, S₂, rfl, hE₂⟩
    have hcard : (S₁ ∪ S₂).card < L := by
      have h := Finset.card_union_le S₁ S₂
      omega
    obtain ⟨c, hc⟩ := hdetect _ hcard (star E₁ * E₂)
      ⟨_, le_rfl, isLocal_star_mul hE₁ hE₂⟩
    exact ⟨c, by rw [← hc]; simp only [mul_assoc]⟩

end ToricCode

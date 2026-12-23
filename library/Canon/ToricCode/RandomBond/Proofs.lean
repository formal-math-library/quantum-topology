import Canon.ToricCode.RandomBond.Proofs.OptimalDecoding
import Canon.ToricCode.RandomBond.Statements

/-!
# The optimal threshold and the Nishimori critical point: proof
-/

namespace ToricCode

open CombinatorialMapB Filter Topology TorusChain

open scoped Classical in
/-- With perfect syndromes the optimal threshold of the toric code is the critical point of the
random-bond Ising model on the Nishimori line. For every `L ≥ 2` (written `n + 2`) and every
`p ∈ (0, 1/2)`: on the `L × L` lattice on the torus every decoder turns an error chain into a
cycle and another on the dual lattice into a cycle of that lattice, and fails with the probability
that one of the two cycles does not bound; maximum-likelihood decoders exist and attain the least
failure probability. For every such `p` this least probability tends to `0` as `L → ∞` exactly
when the model is ordered at `p`; and hence the two critical probabilities are equal.

Route: the argument of Dennis, Kitaev, Landahl and Preskill. The weight of a class is the
partition function on the Nishimori line (`classWeight_eq_ising`, `classWeight_eq_partition`), so
the free energy is large exactly when one class dominates (`not_lt_cheapestDomainWall_iff`). Order
asks for a large free energy with high probability and on average; the first implies the second
(`FurtherNotions.ToricCode.isDomainWallOrdered_iff`). A maximum-likelihood decoder succeeds most often
(`sectorSuccess_le`, `perfectSyndromeFailureProbability_eq_optimal`); every decoder fails on a
fixed share of the unclear syndromes (`sum_unclear_le_perfect`) and the optimal one only on unclear
ones (`optimalFailureProbability_le_two_mul`). Departure: the published comparison is informal;
here both directions are finite-size inequalities, and the two error types are joined by
`perfectSyndromeFailureProbability_eq`. -/
theorem optimalThreshold_eq_nishimoriCriticalPoint_proved :
    (∀ p : ℝ, 0 < p → p < 1 / 2 →
      (∀ n : ℕ,
        (∀ D : DecoderPair (n + 2),
          (∀ e, (squareTorus (n + 2)).boundary
              (e + D.1.1 ((squareTorus (n + 2)).boundary e)) = 0) ∧
          (∀ e, (squareTorus (n + 2)).dual.boundary
              (e + D.1.2 ((squareTorus (n + 2)).dual.boundary e)) = 0) ∧
          perfectSyndromeFailureProbability (n + 2) p D.1.1 D.1.2 =
            ∑ E : (ZMod (n + 2) × ZMod (n + 2) × Fin 2 → ZMod 2) ×
                (ZMod (n + 2) × ZMod (n + 2) × Fin 2 → ZMod 2)
              with E.1 + D.1.1 ((squareTorus (n + 2)).boundary E.1) ∉
                  (squareTorus (n + 2)).boundaries ∨
                E.2 + D.1.2 ((squareTorus (n + 2)).dual.boundary E.2) ∉
                  (squareTorus (n + 2)).dual.boundaries,
              bernoulliWeight p E.1 * bernoulliWeight p E.2) ∧
        (∃ D : DecoderPair (n + 2), IsMaximumLikelihoodDecoder (n + 2) p D.1.1 D.1.2) ∧
          ∀ D : DecoderPair (n + 2), IsMaximumLikelihoodDecoder (n + 2) p D.1.1 D.1.2 →
            perfectSyndromeFailureProbability (n + 2) p D.1.1 D.1.2 =
              optimalFailureProbability (n + 2) p) ∧
      (Tendsto (fun n : ℕ => optimalFailureProbability (n + 2) p) atTop (𝓝 0) ↔
        IsNishimoriOrdered p)) ∧
    optimalThreshold = nishimoriCriticalPoint := by
  classical
  have key : ∀ p : ℝ, 0 < p → p < 1 →
      (Tendsto (fun n : ℕ => optimalFailureProbability (n + 2) p) atTop (𝓝 0) ↔
        IsNishimoriOrdered p) := by
    intro p h0 h1
    rw [isNishimoriOrdered_iff_unclear h0 h1]
    constructor
    · intro h M
      refine squeeze_zero (fun n => Finset.sum_nonneg fun z _ =>
        EdgeTrail.chainWeight_nonneg h0.le h1.le _) (fun n => ?_)
        (by simpa using h.const_mul (1 + Real.exp M))
      obtain ⟨DX, DZ, hML⟩ := exists_isMaximumLikelihoodDecoder (L := n + 2) p
      rw [← perfectSyndromeFailureProbability_eq_optimal h0.le h1.le hML]
      exact sum_unclear_le_perfect h0 h1 M DX DZ
    · intro h
      exact squeeze_zero (fun n => optimalFailureProbability_nonneg h0.le h1.le)
        (fun n => optimalFailureProbability_le_two_mul h0 h1)
        (by simpa using (h 0).const_mul (2 : ℝ))
  refine ⟨fun p h0 h1 => ⟨fun n => ⟨fun D => ⟨fun e => ?_, fun e => ?_, ?_⟩,
    (exists_isMaximumLikelihoodDecoder p).elim fun DX ⟨DZ, h⟩ => ⟨⟨(DX, DZ), h.1⟩, h⟩,
    fun D h => perfectSyndromeFailureProbability_eq_optimal h0.le (by linarith) h⟩,
    key p h0 (by linarith)⟩, ?_⟩
  · rw [map_add, D.2.1]
    exact funext fun v => CharTwo.add_self_eq_zero _
  · rw [map_add, D.2.2]
    exact funext fun v => CharTwo.add_self_eq_zero _
  · exact Finset.sum_congr (Finset.filter_congr fun E _ => not_and_or) fun _ _ => rfl
  refine congrArg sSup (Set.ext fun p => and_congr_right fun hp => ?_)
  exact key p hp.1 (hp.2.trans (by norm_num))

end ToricCode

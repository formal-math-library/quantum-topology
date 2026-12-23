import Canon.ToricCode.RandomBond

/-!
# The optimal threshold and the Nishimori critical point: statement
-/

namespace ToricCode

open CombinatorialMapB Filter Topology

open scoped Classical in
/-- With perfect syndromes the optimal threshold of the toric code is the critical point of the
random-bond Ising model on the Nishimori line. For every `L ≥ 2` (written `n + 2`) and every
`p ∈ (0, 1/2)`: on the `L × L` lattice on the torus every decoder turns an error chain into a
cycle and another on the dual lattice into a cycle of that lattice, and fails with the probability
that one of the two cycles does not bound; maximum-likelihood decoders exist and attain the least
failure probability. For every such `p` this least probability tends to `0` as `L → ∞` exactly
when the model is ordered at `p`; and hence the two critical probabilities are equal.

Order is measured by the cost of the domain walls round the torus. The critical point of the
spins, up to which the model has a magnetisation, is the same: that is proved in
`AdditionalLemmas.RandomBond.ferromagneticCriticalPoint_eq`.

Catalogue: qt-thm-w-optimal-surface-code-threshold-with-perfect-synd
First proved or stated (we believe): Dennis, Kitaev, Landahl, Preskill (2001), Topological quantum memory [stated informally]; Bombin, Andrist, Ohzeki, Katzgraber, Martin-Delgado (2012), Strong resilience of topological codes to depolarization [argument sketched]; Chubb, Flammia (2018), Statistical mechanical models for quantum codes with correlated noise [equivalence with domain-wall cost divergence]. -/
theorem optimalThreshold_eq_nishimoriCriticalPoint :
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
    optimalThreshold = nishimoriCriticalPoint :=
  sorry

end ToricCode

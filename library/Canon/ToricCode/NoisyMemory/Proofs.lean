import Canon.ToricCode.NoisyMemory.Proofs.MemoryDecoder
import Canon.ToricCode.NoisyMemory.Statements

/-!
# A positive threshold for the toric code with faulty measurements: proof
-/

namespace ToricCode

open Filter Topology TorusChain

/-- The toric code on the `L × L` torus, kept for `L` rounds under bit flips, phase flips and
measurement faults, all independent with the common probability `p`, and read once without error
at the end, has a positive threshold: there are a `p_c > 0` and decoders, one for every `L ≥ 2`
(written `L = n + 2`), each a map from the records of `L` rounds and the final one to Pauli
operators up to phase with the final syndrome, such that for `0 ≤ p < p_c` the probability of a
logical error after correction tends to `0` as `L → ∞`.

Route: the energy–entropy argument of Dennis, Kitaev, Landahl and Preskill. The changes of the
record are the boundary of the chain of errors in space-time (`EdgeTrail.detect_eq_boundary`), each
of the two types of error is decoded by a chain of least weight (`ToricCode.minWeightDecoder`,
`ToricCode.isMemoryDecoder_minWeightDecoder`), and a failure leaves a homologically non-trivial
cycle in one of the two sectors (`ToricCode.mem_failures_of_isLogicalError`,
`TorusChain.exists_faceBoundary_eq`). In it lies a closed trail that winds around the torus
(`EdgeTrail.IsCycle.exists_odd_closed_trail`), hence has at least `L` edges, and at least half of
them are errors (`EdgeTrail.card_le_two_mul_card_inter`). The probabilities are summed over all such
trails (`EdgeTrail.sum_chainWeight_le_of_trail`, `TorusChain.sum_chainWeight_le_of_minWeight`).
Departures: the published proof cites a bound `P(ℓ) * μ ^ ℓ` for the number of self-avoiding
polygons with `ℓ` edges; here closed trails are counted by the degree of the space-time lattice, at
most `6 ^ ℓ` of them from a given site (`EdgeTrail.card_walks_le`), and the factors `1 - p` are
dropped, so the threshold obtained is `1 / 144`, lower than the published one. Among several chains
of least weight the decoder takes a fixed one, not a random one, and its running time, for which a
matching algorithm is cited, plays no part. As the last round is perfect, no chain ends at the last
time. -/
theorem exists_threshold_noisyMemory_proved :
    ∃ pc : ℝ, 0 < pc ∧
      ∃ D : (n : ℕ) → SyndromeRecord (n + 2) (n + 2) → PauliError (n + 2),
        (∀ n, IsMemoryDecoder (n + 2) (D n)) ∧
          ∀ p : ℝ, 0 ≤ p → p ≤ 1 → p < pc →
            Tendsto (fun n => memoryFailureProbability (n + 2) p p (D n)) atTop (𝓝 0) := by
  refine ⟨1 / 144, by norm_num, fun n => minWeightDecoder (n + 2),
    fun n => isMemoryDecoder_minWeightDecoder, fun p h0 h1 hp => ?_⟩
  have hr : 12 * Real.sqrt p < 1 := by
    have h : Real.sqrt p < 1 / 12 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    linarith
  have hlim := ((tendsto_failure_bound (by positivity) hr).comp (tendsto_add_atTop_nat 2)).const_mul
    (2 : ℝ)
  rw [mul_zero] at hlim
  refine squeeze_zero (fun n => ?_) (fun n => memoryFailureProbability_le h0 h1 hr) hlim
  refine Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun f _ => ?_
  rw [noiseWeight_eq]
  simp only [bernoulliWeight_eq_chainWeight]
  exact mul_nonneg (EdgeTrail.chainWeight_nonneg h0 h1 _) (EdgeTrail.chainWeight_nonneg h0 h1 _)

end ToricCode

import Canon.ToricCode.NoisyMemory
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A positive threshold for the toric code with faulty measurements: statement
-/

namespace ToricCode

open Filter Topology

/-- The toric code on the `L × L` torus, kept for `L` rounds under bit flips, phase flips and
measurement faults, all independent with the common probability `p`, and read once without error
at the end, has a positive threshold: there are a `p_c > 0` and decoders, one for every `L ≥ 2`
(written `L = n + 2`), each a map from the records of `L` rounds and the final one to Pauli
operators up to phase with the final syndrome, such that for `0 ≤ p < p_c` the probability of a
logical error after correction tends to `0` as `L → ∞`.

Convention: one rate `p` for bit flips, phase flips and measurement faults, on the periodic lattice with `L` noisy rounds and a perfect last one; of the threshold only the existence is asserted, the numerical bound of the source resting on a numerical value of the connective constant of the cubic lattice.

Catalogue: qt-thm-w-positive-error-threshold-for-the-toric-code-with
First proved or stated (we believe): Dennis, Kitaev, Landahl, Preskill (2001), Topological quantum memory. -/
theorem exists_threshold_noisyMemory :
    ∃ pc : ℝ, 0 < pc ∧
      ∃ D : (n : ℕ) → SyndromeRecord (n + 2) (n + 2) → PauliError (n + 2),
        (∀ n, IsMemoryDecoder (n + 2) (D n)) ∧
          ∀ p : ℝ, 0 ≤ p → p ≤ 1 → p < pc →
            Tendsto (fun n => memoryFailureProbability (n + 2) p p (D n)) atTop (𝓝 0) :=
  sorry

end ToricCode

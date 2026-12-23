import Canon.Published.ToricCode.ErrorHistory
import Canon.Published.ToricCode.MinimalChain
import Canon.Published.ToricCode.TorusLattice
import Canon.ToricCode.NoisyMemory

/-!
# Minimum-weight decoding of the toric code with faulty measurements

The checks of the toric code are measured in `T` rounds, in which qubits may suffer errors and
measurements may be wrong, and once more without error. To recover, one chooses an error history of
minimal weight among those whose boundary is the set of the detection events, projects it to the
lattice and corrects the qubits of the projection. The weight of a history is the sum of the weights
of its links, with one weight for the errors of qubits and one for the wrong measurements.

## Main definitions

* `Published.ToricCode.timeProjection`: the projection of a history to the lattice.
* `Published.ToricCode.IsMinimumWeightCorrection`: the corrections of minimal weight on one lattice.
* `Published.ToricCode.IsMinimumWeightDecoder`: the decoders of the toric code memory that make such
  corrections on the lattice and on the dual lattice.
* `Published.ToricCode.HistoryRecoveryFails`: recovery from an error history fails.
-/

open CombinatorialMapB ToricCode

namespace Published.ToricCode

section OneLattice

variable {Q : SourceTargetQuiver} {T : ℕ}

/-- The **projection** of a chain of links of the space-time lattice to the lattice `Q`: it contains
the links of `Q` that the chain contains at an odd number of times. Vertical links are forgotten.

See more: dklp-topological-quantum-memory p.33 -/
def timeProjection (c : (spacetimeLattice Q T).I₁ → ZMod 2) : Q.I₁ → ZMod 2 :=
  fun e => ∑ t, c (.inl e, t)

/-- The chain `x` of links of `Q` is a **minimum-weight correction** for the record `r` of `T` noisy
rounds and a final faultless round of measurements of the checks at the sites of `Q`: it is the
projection of an error history that has minimal weight among those whose boundary is the set of the
detection events of `r`, where the error of a qubit has the weight `a` and a wrong measurement the
weight `b`.

See more: dklp-topological-quantum-memory p.33
See more: dklp-topological-quantum-memory p.28
Convention: a final round without error closes the record, so that the whole boundary is given and not only the boundary relative to the last slice; the source has `a = log ((1 - p) / p)` and `b = log ((1 - q) / q)` for the probabilities `p` and `q` of the two kinds of errors. -/
def IsMinimumWeightCorrection [Fintype Q.I₀] [Fintype Q.I₁] [DecidableEq Q.I₀] (a b : ℝ)
    (r : (Fin T → Q.I₀ → ZMod 2) × (Q.I₀ → ZMod 2)) (x : Q.I₁ → ZMod 2) : Prop :=
  ∃ c, IsMinimalChain (spacetimeLattice Q T) (fun l => Sum.elim (fun _ => a) (fun _ => b) l.1)
    (detectionEvents r) c ∧ timeProjection c = x

end OneLattice

variable (L : ℕ) [NeZero L] {T : ℕ}

/-- The function `D` from records of `T` noisy rounds and a final round to Pauli operators up to
phase is a **minimum-weight decoder** of the toric code memory, for the weights `a` of the error of
a qubit and `b` of a wrong measurement. For every record that some history produces, the chain of
`σᶻ` factors of its answer is a minimum-weight correction on the square lattice for the record of
the star operators, and the chain of `σˣ` factors is a minimum-weight correction on the dual lattice
for the record of the plaquette operators.

See more: dklp-topological-quantum-memory p.33
See more: dklp-topological-quantum-memory p.17
Convention: records and Pauli operators are those of `ToricCode.SyndromeRecord` and `ToricCode.PauliError`; the answer to a record that no history produces is arbitrary, and so is the choice among several histories of minimal weight. -/
def IsMinimumWeightDecoder (a b : ℝ) (D : SyndromeRecord L T → PauliError L) : Prop :=
  ∀ r ∈ Set.range (syndromeHistory L (T := T)),
    IsMinimumWeightCorrection (Q := torusLattice L) a b
      (fun t x => r.1 t (.inl x), fun x => r.2 (.inl x)) (D r).2 ∧
    IsMinimumWeightCorrection (Q := dualTorusLattice L) a b
      (fun t x => r.1 t (.inr x), fun x => r.2 (.inr x)) (D r).1

/-- Recovery from the error history `c` **fails** for the rule `m`. The history is a chain of links
of the space-time lattice of the square lattice on the torus. The rule is given the boundary of `c`,
the set of the detection events, and answers with a hypothetical history, for example one of minimal
weight with that boundary. Recovery fails if the sum of the two histories is homologically
nontrivial, that is if its projection to the lattice is not a sum of boundaries of faces.

See more: dklp-topological-quantum-memory p.19
See more: dklp-topological-quantum-memory p.33
Convention: the class of a cycle in space-time is read off its projection to the lattice; an answer that leaves defects in the final state counts as a failure. -/
def HistoryRecoveryFails
    (m : ((ZMod L × ZMod L) × Fin (T + 1) → ZMod 2) →
      (spacetimeLattice (torusLattice L) T).I₁ → ZMod 2)
    (c : (spacetimeLattice (torusLattice L) T).I₁ → ZMod 2) : Prop :=
  timeProjection (c + m (linkBoundary (spacetimeLattice (torusLattice L) T) c)) ∉
    (squareTorus L).boundaries

end Published.ToricCode

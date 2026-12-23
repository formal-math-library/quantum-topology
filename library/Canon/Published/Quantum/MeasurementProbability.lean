import Canon.Quantum.QubitSpace

/-!
# Measurements in the computational basis

The probabilities of the outcomes when some of the qubits of a register are measured in the
computational basis.

## Main definition

* `Published.Quantum.measurementProbability A S ψ`: the probability that the bits of the qubits in
  `A` lie in the set `S` of bit strings.
-/

namespace Published.Quantum

open _root_.Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Classical in
/-- The probability that a measurement of the qubits in `A` in the computational basis has its
outcome in the set `S` of bit strings on `A`, when the register is in the state `ψ`.  By the **Born
rule** it is the sum of `|ψ x|²` over the bit strings `x` of the register whose part on `A` lies in
`S`: the bits outside `A` are summed over.  A state is a unit vector `ψ`.

See more: standard textbooks
Convention: for a vector `ψ` that is no unit vector the value is `‖ψ‖²` times that of the normalised vector. -/
noncomputable def measurementProbability (A : Finset ι) (S : Set (A → ZMod 2))
    (ψ : QubitSpace ι) : ℝ :=
  ∑ x : ι → ZMod 2 with (fun i : A => x i) ∈ S, ‖ψ x‖ ^ 2

end Published.Quantum

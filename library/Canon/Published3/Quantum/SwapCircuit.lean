/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Published3.Quantum.ReversibleCircuit

/-!
# Exchanging wires by controlled NOTs

## Main definitions

* `Published3.Quantum.swapCircuit l`: the reversible circuit that exchanges the two wires of every
  pair of the list `l`, by three controlled NOTs for each pair.
-/

namespace Published3.Quantum

variable {ι : Type*}

/-- The reversible circuit that exchanges the bits of the two wires of each pair of the list `l`,
one pair after the other.  A pair `(a, b)` of different wires is exchanged by three controlled NOTs:
`a` controls `b`, then `b` controls `a`, and then `a` controls `b` again.

Original citation: Nielsen, Chuang, Quantum computation and quantum information.
See more: standard notion (the exchange of two qubits by three controlled NOTs; Bataille, Quantum circuits of
CNOT gates, arXiv:2009.13247, §2, eq. (3); Heunen, Vicary, Categorical Quantum Mechanics: An
Introduction (lecture notes), Theorem 6.35; Shende, Prasad, Markov, Hayes, Synthesis of Reversible
Logic Circuits, arXiv:quant-ph/0207001, Definition 2)
Convention: the gates are generalized Toffoli gates with one control; a pair of equal wires has no meaning here, and its three gates flip the wire. -/
def swapCircuit (l : List (ι × ι)) : List (Finset ι × ι) :=
  l.flatMap fun p => [({p.1}, p.2), ({p.2}, p.1), ({p.1}, p.2)]

end Published3.Quantum

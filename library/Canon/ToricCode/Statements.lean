import Canon.ToricCode
import Canon.CombinatorialMap.SquareTorus
import Canon.LevinWen.ZModTwo
import Canon.Quantum.GroundSpace
import Canon.Quantum.ErrorCorrection
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The toric code is a quantum error-correcting code: statement
-/

namespace ToricCode

/-- The toric code on the `L × L` square lattice on the torus, `L ≥ 2`, with couplings
`J_e, J_m > 0`: its Hamiltonian is the toric code Hamiltonian of the lattice
`CombinatorialMapB.squareTorus L`, with one qubit on each edge and the operators `A_s`, `B_p` at
its vertices and around its faces. The ground space of this Hamiltonian is the code space, the set
of vectors fixed by every vertex operator and every face operator; it has dimension `4` (two
logical qubits); as a quantum code it has distance `L`; for every operator `O` that acts as the
identity on all but fewer than `L` of the edge qubits there is a scalar `c` with `P O P = c P`,
`P` being the orthogonal projection onto the ground space; and the ground space satisfies the
Knill–Laflamme conditions for the errors on at most `⌊(L - 1) / 2⌋` qubits.

Catalogue: qt-thm-toric-code-as-a-quantum-error-correcting-code
First proved or stated (we believe): Kitaev (1997), Quantum error correction with imperfect gates; Kitaev (1997), Quantum computations: algorithms and error correction; Kitaev (1997), Fault-tolerant quantum computation by anyons. -/
theorem toricCode_errorCorrecting (L : ℕ) [NeZero L] (hL : 2 ≤ L) (Je Jm : ℝ) (hJe : 0 < Je)
    (hJm : 0 < Jm) :
    hamiltonian L Je Jm = (CombinatorialMapB.squareTorus L).toricHamiltonian Je Jm ∧
    Quantum.groundSpace (hamiltonian L Je Jm) = codeSpace L ∧
    Module.finrank ℂ (Quantum.groundSpace (hamiltonian L Je Jm)) = 4 ∧
    Quantum.codeDistance (Quantum.groundSpace (hamiltonian L Je Jm)) = L ∧
    (∀ k < L, Quantum.Detects (Quantum.groundSpace (hamiltonian L Je Jm)) k) ∧
    Quantum.KnillLaflamme (Quantum.groundSpace (hamiltonian L Je Jm)) ((L - 1) / 2) :=
  sorry

end ToricCode

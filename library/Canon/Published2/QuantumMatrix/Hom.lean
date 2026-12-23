/-
The universal property of the quantum matrix algebra and its map onto O_q(SL_n).
-/
import Canon.Lemmas.Links2.QuantumMatrix.RTT
import Canon.Published2.QuantumMatrix.Algebra
import Canon.QuantumGroup.OqSL

/-!
# Homomorphisms out of the quantum matrix algebra

## Main definitions

* `Published2.QuantumMatrix.lift X hX`: the homomorphism that a quantum matrix `X` gives.
* `Published2.QuantumMatrix.toOqSL R q n`: the quotient map from `O_q(M_n)` onto `O_q(SL_n)`.
-/

noncomputable section

open QuantumGroup

universe u v

namespace Published2.QuantumMatrix

/-- The universal property of the quantum matrix algebra: a quantum matrix `X` with entries in an
`R`-algebra `B` gives the homomorphism `O_q(M_n) → B` that sends the generator in row `i` and
column `j` to `X i j`.

Original citation: Manin, Quantum groups and non-commutative geometry.
See more: standard notion (Takeuchi, A Short Course on Quantum Matrices, Definition 4.5, Proposition 4.6). -/
def lift {R : Type u} [CommRing R] {q : Rˣ} {n : ℕ} {B : Type v} [Ring B] [Algebra R B]
    (X : Matrix (Fin n) (Fin n) B) (hX : IsQuantumMatrix q X) : OqM R q n →ₐ[R] B :=
  FRTBialgebra.lift X (isRTT_iff_isQuantumMatrix.2 hX)

/-- The canonical homomorphism from the quantum matrix algebra `O_q(M_n)` onto `O_q(SL_n)`, its
quotient by the relation `det_q = 1`.  It sends each generator to the generator in the same row
and column.

See more: douglas-quantum-traces-sl p.48 -/
def toOqSL (R : Type u) [CommRing R] (q : Rˣ) (n : ℕ) : OqM R q n →ₐ[R] (OqSL R q n).1 :=
  lift (Matrix.of OqSL.x) (isQuantumMatrix_iff_isQMatrix.2 OqSL.isQMatrix_x)

end Published2.QuantumMatrix

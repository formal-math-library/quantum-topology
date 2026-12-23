/-
Qubits encoded in the path model of the Jones representation.
-/
import Canon.JonesRep.PathModel
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The sparse encoding of qubits in the path model

Four particles of spin `1/2` of total charge zero have two fusion paths, the two states of a qubit:
the first pair fuses to charge zero or to charge one. A register of `Q` qubits is encoded in `4 Q`
particles, a group of four for each qubit.

## Main definitions

* `Published3.PathModel.qubitWalk h x`: the walk that encodes the string `x` of bits.
* `Published3.PathModel.qubitEncoding h Q`: the linear map from the states of `Q` qubits to the
  vectors of the path model on `4 Q` strands.
-/

namespace Published3

namespace PathModel

/-- The walk on the line graph with vertices `1, …, r - 1` that encodes a string `x` of `Q` bits, a
fusion path of `4 Q` particles of spin `1/2`. It is made of `Q` closed walks of four steps from the
vertex `1`, the one of the number `i` being `1, 2, 1, 2, 1` if the bit `x i` is `false` and
`1, 2, 3, 2, 1` if it is `true`.

See more: rowell-wang-math-tqc p.31
See more: koenig-kuperberg-reichardt-tv-codes p.20
Convention: the sparse encoding for particles of spin `1/2` of `SU(2)`, every group of four of them having the total charge zero; the state `0` of a qubit is that in which each pair of its particles fuses to charge zero; the graph has the vertex `3` when `4 ≤ r`. -/
def qubitWalk {r : ℕ} (h : 4 ≤ r) {Q : ℕ} (x : Fin Q → Bool) : JonesRep.Path r (4 * Q) 1 :=
  ⟨fun j =>
    if (j : ℕ) % 2 = 1 then ⟨2, by omega⟩
    else if hj : (j : ℕ) % 4 = 2 then
      if x ⟨j / 4, by omega⟩ then ⟨3, by omega⟩ else ⟨1, by omega⟩
    else ⟨1, by omega⟩, by
    refine ⟨by simp, ?_, fun j => ?_, fun j => ?_⟩
    · have h2 : 4 * Q % 2 = 0 := by omega
      simp [h2]
    · dsimp only
      split_ifs <;> simp
    · have h2 : (j.castSucc : ℕ) % 2 = 1 ∧ (j.succ : ℕ) % 2 ≠ 1 ∨
          (j.castSucc : ℕ) % 2 ≠ 1 ∧ (j.succ : ℕ) % 2 = 1 := by
        simp only [Fin.val_castSucc, Fin.val_succ]
        omega
      rcases h2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [h1, h2, if_true, if_false] <;>
        split_ifs <;> simp⟩

/-- The sparse encoding of `Q` qubits in the path model on `4 Q` strands: the linear map that sends
the basis state of a string of bits to the basis vector of its walk.

See more: rowell-wang-math-tqc p.31
See more: koenig-kuperberg-reichardt-tv-codes p.20
Convention: as for `qubitWalk`; a state of the qubits is the function of its coefficients on the strings of bits, and a vector of the path model that of its coefficients on the walks. -/
noncomputable def qubitEncoding {r : ℕ} (h : 4 ≤ r) (Q : ℕ) :
    ((Fin Q → Bool) → ℂ) →ₗ[ℂ] (JonesRep.Path r (4 * Q) 1 → ℂ) :=
  Fintype.linearCombination ℂ fun x => Pi.single (qubitWalk h x) 1

end PathModel

end Published3

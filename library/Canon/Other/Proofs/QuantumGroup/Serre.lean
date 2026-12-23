import Canon.Other.Proofs.QuantumGroup.CartanDatum
import Canon.Other.Proofs.QuantumGroup.QuantumInteger
import Mathlib.Algebra.Algebra.Basic

/-!
# Quantum Serre elements

The left-hand side of the quantum Serre relation, for a family of elements of an algebra.
-/

namespace Canon

namespace CartanDatum

variable {I : Type*} (D : CartanDatum I) {k : Type*} [CommRing k] (q : kˣ)
  {A : Type*} [Ring A] [Algebra k A]

/-- The quantum Serre element of `x : I → A` at the pair `(i, j)`: with `r = 1 - a i j` and
`qᵢ = q ^ d i`, it is the alternating sum over `0 ≤ s ≤ r` of
`[r, s]_{qᵢ} • (x i ^ (r - s) * x j * x i ^ s)`.




-/
def quantumSerre (x : I → A) (i j : I) : A :=
  ∑ s ∈ Finset.range ((1 - D.a i j).toNat + 1),
    ((-1 : k) ^ s * qBinom (q ^ D.d i) (1 - D.a i j).toNat s) •
      (x i ^ ((1 - D.a i j).toNat - s) * x j * x i ^ s)

lemma map_quantumSerre {B : Type*} [Ring B] [Algebra k B] (φ : A →ₐ[k] B) (x : I → A) (i j : I) :
    φ (D.quantumSerre q x i j) = D.quantumSerre q (fun l => φ (x l)) i j := by
  simp [quantumSerre, map_sum]

end CartanDatum

end Canon

import Canon.QuantumGroup.CartanSlTwo
import Canon.QuantumGroup.Hopf
import Canon.QuantumGroup.RootLattice
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.Hopf

/-!
# Tests for the Cartan datum of `𝔰𝔩₂`

Its one entry and its symmetrizer, the length of its root, and the relations of `U_q(𝔰𝔩₂)` that it
gives: `K E K⁻¹ = q² E` and `E F - F E = (K - K⁻¹) / (q - q⁻¹)`.
-/

namespace QuantumGroup.CartanSlTwoSanity

open Uq

/-- The Cartan matrix is `(2)`, the symmetrizer `1`. -/
theorem slTwo_values :
    CartanDatum.slTwo.cartan 0 0 = 2 ∧ CartanDatum.slTwo.d 0 = 1 ∧
      CartanDatum.slTwo.pairing 0 0 = 2 :=
  ⟨CartanDatum.slTwo.cartan_diag 0, rfl, by
    rw [CartanDatum.pairing, CartanDatum.slTwo.cartan_diag]
    rfl⟩

/-- The datum is symmetric: the matrix of its form is the Cartan matrix. -/
theorem slTwo_isSymmetric : CartanDatum.slTwo.IsSymmetric :=
  fun _ => rfl

/-- The pairing of the simple root with itself in the root lattice is `2`. -/
theorem pairing_single :
    (RootDatum.rootLattice CartanDatum.slTwo).pairing 0 (Finsupp.single 0 1) = 2 := by
  have h : CartanMatrix.A 1 0 0 = 2 := congrFun (CartanMatrix.A_diag 1) 0
  simp [RootDatum.rootLattice, LatticeDatum.pairing, LatticeDatum.mk, CartanDatum.slTwo,
    CartanDatum.typeA, CartanDatum.ofSymm, h]

/-- In its quantum group `K E K⁻¹ = q² E`. -/
theorem K_mul_E_mul_K_neg {k : Type*} [Field k] (q : kˣ) :
    K k q (RootDatum.rootLattice CartanDatum.slTwo) (Finsupp.single 0 1) * E k q _ 0 *
        K k q _ (-Finsupp.single 0 1) = ((q : k) ^ 2) • E k q _ 0 := by
  rw [Uq.K_mul_E, smul_mul_assoc, mul_assoc, Uq.K_mul_K_neg, mul_one, pairing_single]
  congr 1

/-- In its quantum group `E F - F E = (K - K⁻¹) / (q - q⁻¹)`. -/
theorem E_mul_F_sub_F_mul_E {k : Type*} [Field k] (q : kˣ) :
    E k q (RootDatum.rootLattice CartanDatum.slTwo) 0 * F k q _ 0 - F k q _ 0 * E k q _ 0 =
      ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ •
        (K k q _ (Finsupp.single 0 1) - K k q _ (-Finsupp.single 0 1)) := by
  have h := Uq.E_mul_F_sub (k := k) (q := q) (R := RootDatum.rootLattice CartanDatum.slTwo) 0
  have hd : CartanDatum.slTwo.d (0 : Fin 1) = 1 := rfl
  rw [hd, pow_one] at h
  exact h

end QuantumGroup.CartanSlTwoSanity

import Canon.Other.Proofs.QuantumGroup.Basic
import Canon.Other.Proofs.QuantumGroup.GenericParameter
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# The natural representation of quantum `sl₂`

The two-dimensional representation of the quantum group of the root lattice of type `A₁` over
`ℚ(q)`, as an algebra homomorphism into two-by-two matrices.
-/

noncomputable section

namespace Canon

/-- The value of `K γ` in the natural representation: the diagonal matrix with entries `q^γ` and
`q^(-γ)`. -/
def naturalK (γ : Fin 1 →₀ ℤ) : Matrix (Fin 2) (Fin 2) (RatFunc ℚ) :=
  !![((qVar ^ γ 0 : (RatFunc ℚ)ˣ) : RatFunc ℚ), 0; 0, ((qVar ^ (-γ 0) : (RatFunc ℚ)ˣ) : RatFunc ℚ)]

lemma rootLattice_typeA_coroot (γ : Fin 1 →₀ ℤ) (i : Fin 1) :
    (CartanDatum.typeA 1).rootLattice.coroot i γ = 2 * γ 0 := by
  fin_cases i
  have h : γ = Finsupp.single 0 (γ 0) := Finsupp.ext fun j => by fin_cases j; simp
  rw [h]
  simp [CartanDatum.rootLattice, CartanDatum.typeA, CartanMatrix.A]
  ring

lemma qVar_sub_inv_ne_zero {n : ℕ} (hn : n ≠ 0) :
    ((qVar ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) - ((qVar ^ n : (RatFunc ℚ)ˣ)⁻¹ : (RatFunc ℚ)ˣ) ≠ 0 := by
  rw [sub_ne_zero]
  intro h
  have h' := qVar_zpow_injective (a₁ := (n : ℤ)) (a₂ := -(n : ℤ)) (by
    simpa [zpow_natCast, zpow_neg] using Units.ext h)
  omega

/-- The natural representation of quantum `sl₂`. -/
def naturalRepresentation :
    QuantumGroup (CartanDatum.typeA 1).rootLattice qVar →ₐ[RatFunc ℚ]
      Matrix (Fin 2) (Fin 2) (RatFunc ℚ) :=
  QuantumGroup.lift (fun _ => !![0, 1; 0, 0]) (fun _ => !![0, 0; 1, 0]) naturalK fun a b h => by
    cases h with
    | K_zero => ext i j; fin_cases i <;> fin_cases j <;> simp [naturalK]
    | K_add γ δ =>
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [naturalK, Matrix.mul_apply, zpow_add₀ (RatFunc.X_ne_zero (K := ℚ)), mul_comm,
          add_comm]
    | K_mul_E γ i =>
      rw [rootLattice_typeA_coroot, two_mul]
      ext r s
      fin_cases r <;> fin_cases s <;>
        simp [naturalK, Matrix.mul_apply, CartanDatum.typeA,
          zpow_add₀ (RatFunc.X_ne_zero (K := ℚ)), zpow_neg,
          zpow_ne_zero _ (RatFunc.X_ne_zero (K := ℚ))]
    | K_mul_F γ i =>
      rw [rootLattice_typeA_coroot, two_mul]
      ext r s
      fin_cases r <;> fin_cases s <;>
        simp [naturalK, Matrix.mul_apply, CartanDatum.typeA,
          zpow_add₀ (RatFunc.X_ne_zero (K := ℚ)), zpow_neg,
          zpow_ne_zero _ (RatFunc.X_ne_zero (K := ℚ))]
    | E_mul_F_self i =>
      fin_cases i
      have hne := qVar_sub_inv_ne_zero one_ne_zero
      simp [coe_qVar] at hne
      ext r s
      fin_cases r <;> fin_cases s <;>
        simp [naturalK, CartanDatum.typeA, CartanDatum.rootLattice]
      · rw [inv_mul_cancel₀ hne]
      · rw [← neg_sub RatFunc.X, mul_neg, inv_mul_cancel₀ hne]
    | E_mul_F_ne i j h => exact absurd (Subsingleton.elim i j) h
    | serre_E i j h => exact absurd (Subsingleton.elim i j) h
    | serre_F i j h => exact absurd (Subsingleton.elim i j) h

@[simp] lemma naturalRepresentation_E (i : Fin 1) :
    naturalRepresentation (QuantumGroup.E i) = !![0, 1; 0, 0] := QuantumGroup.lift_E _ _ _ _ _

@[simp] lemma naturalRepresentation_F (i : Fin 1) :
    naturalRepresentation (QuantumGroup.F i) = !![0, 0; 1, 0] := QuantumGroup.lift_F _ _ _ _ _

@[simp] lemma naturalRepresentation_K (γ : Fin 1 →₀ ℤ) :
    naturalRepresentation (QuantumGroup.K γ) = naturalK γ := QuantumGroup.lift_K _ _ _ _ _

end Canon

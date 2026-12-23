import Canon.Other.Proofs.Lemmas.StateSum.PairingContraction

/-!
# Moving a linear map across a sum over dual bases

In a sum over a basis and its dual basis, a linear map applied to the basis may be replaced by its
adjoint applied to the dual basis of the target.

## Main results

* `Canon.sum_pairingDualBasis_adjoint`: the exchange.
-/

namespace Canon

universe v v'

variable {k : Type*} [Field k] {H₁ H₁' : Type v} {H₂ H₂' : Type v'}
  [AddCommGroup H₁] [Module k H₁] [AddCommGroup H₁'] [Module k H₁']
  [AddCommGroup H₂] [Module k H₂] [AddCommGroup H₂'] [Module k H₂']
  {κ μ R : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  [AddCommMonoid R] [Module k R]
  (B₁ : H₁ →ₗ[k] H₁' →ₗ[k] k) (hB₁ : Function.Bijective B₁.flip)
  (B₂ : H₂ →ₗ[k] H₂' →ₗ[k] k) (hB₂ : Function.Bijective B₂.flip)

/-- The coordinates in a dual basis are the pairings with the basis. -/
theorem repr_pairingDualBasis (b : Module.Basis κ k H₁) (y : H₁') (j : κ) :
    (pairingDualBasis B₁ hB₁ b).repr y j = B₁ (b j) y := by
  conv_rhs => rw [← (pairingDualBasis B₁ hB₁ b).sum_repr y, map_sum]
  simp only [map_smul, pairing_pairingDualBasis, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- A linear map on the basis of one pairing is its adjoint on the dual basis of the other. -/
theorem sum_pairingDualBasis_adjoint (T : H₁ →ₗ[k] H₂) (S : H₂' →ₗ[k] H₁')
    (hTS : ∀ x y, B₁ x (S y) = B₂ (T x) y) (Φ : H₂ →ₗ[k] H₁' →ₗ[k] R)
    (b : Module.Basis κ k H₁) (d : Module.Basis μ k H₂) :
    ∑ a, Φ (T (b a)) (pairingDualBasis B₁ hB₁ b a) =
      ∑ c, Φ (d c) (S (pairingDualBasis B₂ hB₂ d c)) := by
  have hS : ∀ c, S (pairingDualBasis B₂ hB₂ d c) =
      ∑ a, d.repr (T (b a)) c • pairingDualBasis B₁ hB₁ b a := fun c => by
    conv_lhs => rw [← (pairingDualBasis B₁ hB₁ b).sum_repr (S _)]
    simp only [repr_pairingDualBasis, hTS, pairing_apply_pairingDualBasis]
  simp only [hS, map_sum, map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs => rw [← d.sum_repr (T (b a))]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

end Canon

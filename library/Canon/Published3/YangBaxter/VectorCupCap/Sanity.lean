import Canon.Lemmas.Links3.YangBaxter.VectorKauffman
import Canon.Published3.YangBaxter.VectorCupCap

/-!
# Tests for the cup and the cap of the vector representations

* The values on the tensors of basis vectors, and the matrices of `so_2`, `so_3` and `sp_2`.
* The operator is the one of the skein relation of the braiding, which determines it for
  `q ^ 2 ≠ 1`.
* For `q = 1` it is the contraction with the invariant form, symmetric for `so_N` and alternating
  for `sp_N`.
-/

namespace Published3.VectorCupCapSanity

open TensorProduct

variable {K : Type*} [Field K]

/-- The entries of the operator in the basis `e_a ⊗ e_b`. -/
theorem vectorCupCap_single (ε : ℤˣ) (N : ℕ) (q : K) (a b : Fin N) :
    vectorCupCap ε N q (Pi.single a 1 ⊗ₜ Pi.single b 1) =
      if b = Fin.rev a then
        ∑ d, (YangBaxter.vectorWeight ε N q d / YangBaxter.vectorWeight ε N q a) •
          (Pi.single (Fin.rev d) 1 ⊗ₜ[K] Pi.single d 1) else 0 := by
  rw [vectorCupCap, LinearMap.smulRight_apply, vectorCap_single]
  split_ifs
  · rw [vectorCup, Finset.smul_sum]
    exact Finset.sum_congr rfl fun d _ => by rw [smul_smul, div_eq_inv_mul]
  · rw [zero_smul]

/-- The skein relation `σ - σ⁻¹ = (q - q⁻¹) (1 - e)` with the braiding `σ` of the vector
representation. -/
theorem skein (ε : ℤˣ) (N : ℕ) {q : K} (hq : q ≠ 0) (h : ε = 1 ∨ Even N)
    (σ : (Fin N → K) ⊗[K] (Fin N → K) ≃ₗ[K] (Fin N → K) ⊗[K] (Fin N → K))
    (hσ : σ.toLinearMap = Matrix.toLin
      ((Pi.basisFun K (Fin N)).tensorProduct (Pi.basisFun K (Fin N)))
      ((Pi.basisFun K (Fin N)).tensorProduct (Pi.basisFun K (Fin N)))
      (YangBaxter.vectorBraiding ε N q)) :
    σ.toLinearMap - σ.symm.toLinearMap = (q - q⁻¹) • (1 - vectorCupCap ε N q) := by
  have h1 : σ = vectorCrossing hq h := LinearEquiv.toLinearMap_injective hσ
  rw [h1]
  exact LinearMap.ext fun x => vectorCrossing_sub_symm hq h x

/-- The loop value of `so_3` is `q + 1 + q⁻¹`. -/
theorem vectorCupCap_mul_self_so_three (q : ℚ) :
    vectorCupCap 1 3 q * vectorCupCap 1 3 q = (q + 1 + q⁻¹) • vectorCupCap 1 3 q := by
  have h : vectorCap 1 3 q (vectorCup 1 3 q) = q + 1 + q⁻¹ := by
    simp only [vectorCup, Fin.sum_univ_three, map_add, map_smul, vectorCap_single]
    simp [YangBaxter.vectorWeight, YangBaxter.vectorRho, Fin.rev]
  refine LinearMap.ext fun x => ?_
  rw [Module.End.mul_apply, LinearMap.smul_apply, vectorCupCap, LinearMap.smulRight_apply,
    LinearMap.smulRight_apply, map_smul, h, smul_eq_mul, mul_smul, smul_comm]

/-- The operator of `sp_2` on `e_0 ⊗ e_1`: the coefficients are those of the Temperley–Lieb
algebra. -/
theorem vectorCupCap_sp_two (q : ℚ) :
    vectorCupCap (-1) 2 q (Pi.single 0 1 ⊗ₜ Pi.single 1 1) =
      Pi.single 1 1 ⊗ₜ Pi.single 0 1 - (q ^ 2)⁻¹ • (Pi.single 0 1 ⊗ₜ[ℚ] Pi.single 1 1) := by
  rw [vectorCupCap_single, if_pos (by decide), Fin.sum_univ_two]
  simp [YangBaxter.vectorWeight, YangBaxter.vectorRho, Fin.rev]
  module

/-- For `q = 1` the operator of `so_N` is the contraction with a symmetric form. -/
theorem vectorCupCap_one (N : ℕ) (x y : Fin N → K) :
    vectorCupCap 1 N 1 (x ⊗ₜ y) =
      (∑ i, x i * y (Fin.rev i)) • ∑ i, Pi.single (Fin.rev i) 1 ⊗ₜ[K] Pi.single i 1 := by
  have h : ∀ i, YangBaxter.vectorWeight 1 N (1 : K) i = 1 := fun i => by
    simp [YangBaxter.vectorWeight]
  rw [vectorCupCap, LinearMap.smulRight_apply, vectorCap_tmul, vectorCup]
  simp only [h, inv_one, one_mul, one_smul]

end Published3.VectorCupCapSanity

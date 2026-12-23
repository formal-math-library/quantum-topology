import Canon.Lemmas.Frobenius.DualBases
import Canon.Lemmas.Links2.HeckeA.PermutationBraid
import Canon.Published2.HeckeA.Casimir
import Canon.RingTheory.Frobenius.Form

/-!
# Tests for the Casimir element of the Hecke algebra of type A

Casimir element: it is `1 ⊗ 1 + σ ⊗ σ` on two strands; it commutes with the algebra and has the
partial traces `1`; the standard trace is a Frobenius form in the sense of the library, and the
library's Casimir element of this form is the class of the same sum.

Higman operator: on two strands it sends `g` to `g + σ g σ`; its values are central; it is computed
by any pair of dual bases for the standard trace.
-/

namespace Published2.HeckeACasimirSanity

open TensorProduct Published2.HeckeA

variable {R : Type*} [CommRing R] (s : Rˣ) {n : ℕ}

/-- The permutations of two points. -/
theorem univ_perm_two : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
    {1, Garside.Perm.adjSwap (m := 1) 0} := by
  decide

theorem permutationBraidBasis_one : permutationBraidBasis s 1 n 1 = 1 := by
  rw [permutationBraidBasis_apply, inv_one, standardBasis_one, Garside.Perm.invCount_one, pow_zero,
    one_smul]

theorem permutationBraidBasis_adjSwap {m : ℕ} (i : Fin m) :
    permutationBraidBasis s 1 (m + 1) (Garside.Perm.adjSwap i) = crossing s 1 (n := m + 1) i := by
  rw [permutationBraidBasis_apply, Garside.Perm.adjSwap_inv, standardBasis_adjSwap,
    Garside.Perm.invCount_adjSwap, pow_one]
  rfl

/-- On two strands the Casimir element is `1 ⊗ 1 + σ ⊗ σ`. -/
theorem casimir_two :
    casimir s 2 = 1 ⊗ₜ 1 + (crossing s 1 (0 : Fin (2 - 1))).val ⊗ₜ (crossing s 1 0).val := by
  rw [casimir, univ_perm_two, Finset.sum_pair (by decide), inv_one, permutationBraidBasis_one,
    Garside.Perm.adjSwap_inv, permutationBraidBasis_adjSwap]

/-- The dual expansion, with the factors exchanged. -/
theorem sum_standardTrace_smul' (g : HeckeAlgebraB R ((s : R) ^ 2 - 1) ((s : R) ^ 2) n) :
    ∑ π, standardTrace _ _ n (permutationBraidBasis s 1 n π⁻¹ * g) •
      permutationBraidBasis s 1 n π = g := by
  conv_rhs => rw [← sum_standardTrace_smul s g, ← Equiv.sum_comp (Equiv.inv _)]
  simp only [Equiv.inv_apply, inv_inv, standardTrace_comm]

/-- The Casimir element commutes with the algebra: `(a ⊗ 1) C = C (1 ⊗ a)`. -/
theorem tmul_one_mul_casimir (a : HeckeAlgebraB R ((s : R) ^ 2 - 1) ((s : R) ^ 2) n) :
    a ⊗ₜ 1 * casimir s n = casimir s n * 1 ⊗ₜ a := by
  simpa only [casimir, Finset.mul_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one] using Frobenius.sum_mul_tmul_eq_sum_tmul_mul (standardTrace _ _ n) Finset.univ
      (permutationBraidBasis s 1 n) (fun π => permutationBraidBasis s 1 n π⁻¹)
        (sum_standardTrace_smul s) (sum_standardTrace_smul' s) a

/-- The partial trace of the Casimir element over the first factor is `1`. -/
theorem trace_casimir :
    TensorProduct.lid R _ ((standardTrace _ _ n).rTensor _ (casimir s n)) = 1 := by
  simpa [casimir] using sum_standardTrace_smul s (1 : HeckeAlgebraB R _ _ n)

/-- The standard trace is a Frobenius form in the sense of the library, and the Casimir element of
this form is the class of the sum of the tensors `X_π ⊗ X_{π⁻¹}`. -/
theorem exists_frobeniusForm :
    ∃ t : FrobeniusForm R (HeckeAlgebraB R ((s : R) ^ 2 - 1) ((s : R) ^ 2) n),
      t.toLinearMap = standardTrace _ _ n ∧ t.casimir = Submodule.Quotient.mk
        (∑ π, permutationBraidBasis s 1 n π ⊗ₜ[ℤ] permutationBraidBasis s 1 n π⁻¹) := by
  refine ⟨{ toLinearMap := standardTrace _ _ n
            map_mul_smul_one := fun a r => by rw [mul_smul_one, map_smul, smul_eq_mul, mul_comm]
            projective := Module.Projective.of_basis (permutationBraidBasis s 1 n)
            finite := Module.Finite.of_basis (permutationBraidBasis s 1 n)
            bijective_frobeniusHat := ⟨fun x y h => ?_, fun f => ?_⟩ }, rfl, ?_⟩
  · rw [← sum_standardTrace_smul' s x, ← sum_standardTrace_smul' s y]
    exact Finset.sum_congr rfl fun π _ => congrArg (· • _) (LinearMap.congr_fun h _)
  · refine ⟨∑ π, f (permutationBraidBasis s 1 n π) • permutationBraidBasis s 1 n π⁻¹,
      (permutationBraidBasis s 1 n).ext fun ρ => ?_⟩
    rw [LinearMap.frobeniusHat_apply]
    simp [Finset.mul_sum, standardTrace_permutationBraidBasis_mul, mul_inv_eq_one]
  · refine (Equiv.symm_apply_eq _).2 (LinearMap.ext fun a => ?_)
    change a * 1 = FrobeniusForm.tensorHat _ _ a
    rw [mul_one, ← Submodule.mkQ_apply, map_sum, map_sum, LinearMap.sum_apply]
    simp only [Submodule.mkQ_apply, FrobeniusForm.tensorHat_mk]
    exact (sum_standardTrace_smul s a).symm

/-- On two strands the Higman operator sends `g` to `g + σ g σ`. -/
theorem higman_two (g : HeckeAlgebraB R ((s : R) ^ 2 - 1) ((s : R) ^ 2) 2) :
    higman s 2 g = g + (crossing s 1 (0 : Fin (2 - 1))).val * g * (crossing s 1 0).val := by
  rw [higman, univ_perm_two, Finset.sum_pair (by decide), inv_one, permutationBraidBasis_one,
    Garside.Perm.adjSwap_inv, permutationBraidBasis_adjSwap]
  simp [mul_assoc]

/-- The Higman operator is the Casimir element applied on both sides. -/
theorem higman_eq_casimir (g : HeckeAlgebraB R ((s : R) ^ 2 - 1) ((s : R) ^ 2) n) :
    higman s n g = LinearMap.mul' R _ (1 ⊗ₜ g * casimir s n) := by
  simp [higman, casimir, Finset.mul_sum]

/-- The values of the Higman operator are central. -/
theorem higman_mem_center (g : HeckeAlgebraB R ((s : R) ^ 2 - 1) ((s : R) ^ 2) n) :
    higman s n g ∈ Subalgebra.center R _ := by
  refine Subalgebra.mem_center_iff.2 fun a => ?_
  have h := congrArg (LinearMap.mul' R _ ∘ₗ (LinearMap.mulRight R g).rTensor _)
    (tmul_one_mul_casimir s a)
  simpa [casimir, higman, Finset.mul_sum, Finset.sum_mul, mul_assoc] using h

/-- The Higman operator is computed by any pair of dual bases for the standard trace. -/
theorem higman_eq_sum {ι : Type*} [Fintype ι]
    (x y : ι → HeckeAlgebraB R ((s : R) ^ 2 - 1) ((s : R) ^ 2) n)
    (h : ∀ a, ∑ i, standardTrace _ _ n (a * x i) • y i = a)
    (g : HeckeAlgebraB R ((s : R) ^ 2 - 1) ((s : R) ^ 2) n) :
    higman s n g = ∑ i, x i * g * y i := by
  have hx : ∀ i, x i * g * y i = ∑ π, permutationBraidBasis s 1 n π * g *
      standardTrace _ _ n (permutationBraidBasis s 1 n π⁻¹ * x i) • y i := fun i => by
    conv_lhs => rw [← sum_standardTrace_smul' s (x i)]
    simp [Finset.sum_mul]
  simp only [hx]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, h]
  simp [higman, mul_assoc]

end Published2.HeckeACasimirSanity

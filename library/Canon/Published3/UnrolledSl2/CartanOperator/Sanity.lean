/-
Tests for the operator `q ^ (H ⊗ H / 2)` on a tensor product of weight modules.
-/
import Canon.Published3.UnrolledSl2.CartanOperator
import Canon.Lemmas.LinearAlgebra.SpectralProjection
import Canon.Lemmas.QuantumSl2.Unrolled.WeightVector

/-!
# Tests for the operator `q ^ (H ⊗ H / 2)`

* The value on a tensor product of weight vectors, and that these values determine the operator.
* The operator is invertible and natural in the two modules.
* A value on `V_0 ⊗ V_0` at `r = 2`, which shows that the operator is not the identity.
-/

namespace Published3

namespace UnrolledSl2

universe u

open QuantumSl2 QuantumSl2.WeightModule
open scoped TensorProduct

variable {r : ℕ} (M N : WeightModule.{u} r)

/-- The operator `q ^ (H ⊗ H / 2)` multiplies `v ⊗ w` by `q ^ (μ ν / 2)` for weight vectors `v` and
`w` of weights `μ` and `ν`. -/
theorem cartanOperator_tmul {μ ν : ℂ} {v : M} {w : N} (hv : M.ρ (Restricted.gen .H) v = μ • v)
    (hw : N.ρ (Restricted.gen .H) w = ν • w) :
    cartanOperator M N (v ⊗ₜ[ℂ] w) = qPow r (μ * ν / 2) • (v ⊗ₜ[ℂ] w) :=
  toModule_directSum_tmul M N (fun i => qPow r (i.1 * i.2 / 2)) μ ν v
    (Module.End.mem_eigenspace_iff.2 hv) w (Module.End.mem_eigenspace_iff.2 hw)

/-- The operator `q ^ (H ⊗ H / 2)` is the only one that multiplies `v ⊗ w` by `q ^ (μ ν / 2)` for
all weight vectors `v` and `w` of weights `μ` and `ν`. -/
theorem eq_cartanOperator {T : Module.End ℂ (M ⊗[ℂ] N)}
    (hT : ∀ (μ ν : ℂ) (v : M) (w : N), M.ρ (Restricted.gen .H) v = μ • v →
      N.ρ (Restricted.gen .H) w = ν • w → T (v ⊗ₜ[ℂ] w) = qPow r (μ * ν / 2) • (v ⊗ₜ[ℂ] w)) :
    T = cartanOperator M N :=
  Module.End.ext_tmul_of_iSup_eigenspace M.iSup_eigenspace N.iSup_eigenspace fun μ ν v w hv hw =>
    (hT μ ν v w hv hw).trans (cartanOperator_tmul M N hv hw).symm

/-- The operator `q ^ (H ⊗ H / 2)` is invertible. -/
theorem isUnit_cartanOperator : IsUnit (cartanOperator M N) := by
  have h : (LinearMap.range (cartanOperator M N)).mkQ = 0 :=
    Module.End.ext_tmul_of_iSup_eigenspace M.iSup_eigenspace N.iSup_eigenspace
      fun μ ν v w hv hw => by
        rw [LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        refine ⟨(qPow r (μ * ν / 2))⁻¹ • (v ⊗ₜ[ℂ] w), ?_⟩
        rw [map_smul, cartanOperator_tmul M N hv hw, inv_smul_smul₀ (qPow_ne_zero _ _)]
  rw [← LinearMap.ker_eq_top, Submodule.ker_mkQ, LinearMap.range_eq_top] at h
  rw [Module.End.isUnit_iff]
  exact ⟨LinearMap.injective_iff_surjective.2 h, h⟩

/-- The operator `q ^ (H ⊗ H / 2)` commutes with the tensor product of two maps that commute with
`H`. -/
theorem cartanOperator_natural {V W V' W' : WeightModule.{u} r} (f : V →ₗ[ℂ] V')
    (g : W →ₗ[ℂ] W')
    (hf : f ∘ₗ V.ρ (Restricted.gen .H) = V'.ρ (Restricted.gen .H) ∘ₗ f)
    (hg : g ∘ₗ W.ρ (Restricted.gen .H) = W'.ρ (Restricted.gen .H) ∘ₗ g) :
    TensorProduct.map f g ∘ₗ cartanOperator V W =
      cartanOperator V' W' ∘ₗ TensorProduct.map f g := by
  refine Module.End.ext_tmul_of_iSup_eigenspace V.iSup_eigenspace W.iSup_eigenspace
    fun μ ν v w hv hw => ?_
  have hv' : V'.ρ (Restricted.gen .H) (f v) = μ • f v := by
    rw [← map_smul, ← hv]
    exact (LinearMap.congr_fun hf v).symm
  have hw' : W'.ρ (Restricted.gen .H) (g w) = ν • g w := by
    rw [← map_smul, ← hw]
    exact (LinearMap.congr_fun hg w).symm
  rw [LinearMap.comp_apply, LinearMap.comp_apply, cartanOperator_tmul V W hv hw, map_smul,
    TensorProduct.map_tmul, cartanOperator_tmul V' W' hv' hw']

open TypicalTwo in
/-- On the highest weight vector `e₀ ⊗ e₀` of `V_0 ⊗ V_0` at `r = 2`, where both weights are `1`,
the operator `q ^ (H ⊗ H / 2)` is a square root of `q = i`, and so it is not the identity. -/
theorem cartanOperator_typical_two :
    ∃ s : ℂ, s ^ 2 = Complex.I ∧ cartanOperator (typical 2 0 zero_mem) (typical 2 0 zero_mem)
      (e0 0 zero_mem ⊗ₜ[ℂ] e0 0 zero_mem) = s • (e0 0 zero_mem ⊗ₜ[ℂ] e0 0 zero_mem) := by
  have h := Module.End.mem_eigenspace_iff.1 (e0_mem 0 zero_mem)
  refine ⟨_, qPow_two_half_sq, (cartanOperator_tmul _ _ h h).trans ?_⟩
  norm_num

end UnrolledSl2

end Published3

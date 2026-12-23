/-
Quasi-periods of classical r-matrices with spectral parameter.
-/
import Mathlib.Algebra.Lie.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Topology.DiscreteSubset

/-!
# Quasi-periods of classical r-matrices

A nondegenerate solution `r` of the classical Yang–Baxter equation in difference form need not be
periodic, but a translation by one of its poles changes it only by an automorphism of the Lie
algebra, which acts on the first tensor factor.  The translations with this property form a group,
the group of quasi-periods, whose rank distinguishes rational, trigonometric and elliptic solutions.

## Main definitions

* `Published.Lie.quasiPeriods`: the group of quasi-periods of a map from `ℂ` to `g ⊗ g`.
-/

open Filter TensorProduct

namespace Published.Lie

/-- The preimage under a translation of the complement of a closed discrete set is such a
complement. -/
theorem tendsto_add_right_codiscrete (w : ℂ) :
    Tendsto (fun u => u + w) (codiscrete ℂ) (codiscrete ℂ) := fun s hs => by
  rw [mem_map, mem_codiscrete]
  intro x
  have h := mem_codiscrete.1 hs (x + w)
  rw [disjoint_principal_right, compl_compl] at h ⊢
  rwa [← map_add_right_nhdsNE, mem_map] at h

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

/-- The group of **quasi-periods** of a map `r` from the complex plane to `g ⊗ g`: the complex
numbers `w` for which an automorphism `A` of the Lie algebra `g` satisfies
`r (u + w) = (A ⊗ 1)(r u)` for all `u` outside a closed discrete set.

See more: Belavin–Drinfeld, Solutions of the classical Yang–Baxter equation for simple Lie algebras
Convention: solutions are meromorphic, so that the identity is asked for outside a closed discrete set and the values of `r` at its poles play no role.
-/
def quasiPeriods (r : ℂ → g ⊗[ℂ] g) : AddSubgroup ℂ where
  carrier := {w | ∃ A : g ≃ₗ⁅ℂ⁆ g, (fun u => r (u + w)) =ᶠ[codiscrete ℂ]
    fun u => LinearMap.rTensor g (A : g →ₗ[ℂ] g) (r u)}
  zero_mem' := ⟨LieEquiv.refl, Eventually.of_forall fun u => by
    change r (u + 0) = LinearMap.rTensor g LinearMap.id (r u)
    rw [add_zero, LinearMap.rTensor_id_apply]⟩
  add_mem' := by
    rintro v w ⟨A, hA⟩ ⟨B, hB⟩
    refine ⟨B.trans A, ?_⟩
    filter_upwards [(tendsto_add_right_codiscrete w).eventually hA, hB] with u hu hu'
    change r (u + (v + w)) =
      LinearMap.rTensor g ((A : g →ₗ[ℂ] g) ∘ₗ (B : g →ₗ[ℂ] g)) (r u)
    rw [add_comm v w, ← add_assoc, hu, hu', LinearMap.rTensor_comp_apply]
  neg_mem' := by
    rintro w ⟨A, hA⟩
    refine ⟨A.symm, ?_⟩
    filter_upwards [(tendsto_add_right_codiscrete (-w)).eventually hA] with u hu
    have h : (A.symm : g →ₗ[ℂ] g) ∘ₗ (A : g →ₗ[ℂ] g) = LinearMap.id :=
      LinearMap.ext A.symm_apply_apply
    rw [neg_add_cancel_right] at hu
    rw [hu, ← LinearMap.rTensor_comp_apply, h, LinearMap.rTensor_id_apply]

end Published.Lie

import Canon.Other.Proofs.Lemmas.QuantumGroup.TensorAction
import Canon.Other.Proofs.QuantumGroup.WeylModule

/-!
# Singular vectors at a parameter

A vector of weight `μ` of a module at `q = ζ` is singular when every positive divided power of every
`E i` kills it. These vectors form a subspace, which receives the highest weight vectors of maps
from Weyl modules.

## Main definitions

* `Canon.LusztigSpecialisation.singularSpace`
-/

noncomputable section

namespace Canon.LusztigSpecialisation

variable {I : Type*} (D : CartanDatum I) {k : Type*} [Field k] [CharZero k] (ζ : kˣ)
  (V : Type*) [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V]

/-- The singular vectors of weight `μ`: the vectors of that weight killed by every positive divided
power of every `E i`. -/
def singularSpace (μ : I → ℤ) : Submodule k V :=
  weightSpace D ζ V μ ⊓ ⨅ i, ⨅ r : ℕ,
    LinearMap.ker (Algebra.lsmul k k V (ofForm D ζ (lusztigForm.dividedE D i (r + 1))))

variable {D ζ V}

theorem mem_singularSpace {μ : I → ℤ} {v : V} :
    v ∈ singularSpace D ζ V μ ↔ v ∈ weightSpace D ζ V μ ∧
      ∀ i r, r ≠ 0 → ofForm D ζ (lusztigForm.dividedE D i r) • v = 0 := by
  simp only [singularSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    Algebra.lsmul_coe]
  refine and_congr_right fun _ => ⟨fun h i r hr => ?_, fun h i r => h i _ r.succ_ne_zero⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  exact h i r

theorem singularSpace_le_weightSpace (μ : I → ℤ) :
    singularSpace D ζ V μ ≤ weightSpace D ζ V μ :=
  inf_le_left

end Canon.LusztigSpecialisation

end

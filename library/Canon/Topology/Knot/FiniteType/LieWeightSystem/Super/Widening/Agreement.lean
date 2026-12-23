import Canon.Topology.Knot.FiniteType.LieWeightSystem.Super

noncomputable section

namespace LieSuperWeightAgreement

open scoped TensorProduct DirectSum

variable {k L : Type*} [Field k] [AddCommGroup L] [Module k L]
  (𝓛 : ZMod 2 → Submodule k L) [DirectSum.Decomposition 𝓛]

/-- The super swap is its own inverse: `S⁻¹ = S`, since Mathlib's Koszul braiding
`gradedComm` of `⨁ᵢ 𝓛ᵢ` with itself is its own inverse.
Module: `Canon.Topology.Knot.FiniteType.LieWeightSystem.Super`.
Catalogue: qt-def-super-symmetry-koszul-sign-swap-map. -/
theorem superSwap_symm : (TensorProduct.superSwap 𝓛).symm = TensorProduct.superSwap 𝓛 :=
  LinearEquiv.ext fun _ => rfl

/-- The printed involution: `S ∘ S = id` on `𝔤 ⊗ 𝔤`.
Module: `Canon.Topology.Knot.FiniteType.LieWeightSystem.Super`.
Catalogue: qt-def-super-symmetry-koszul-sign-swap-map. -/
theorem superSwap_comp_superSwap :
    (TensorProduct.superSwap 𝓛).toLinearMap ∘ₗ (TensorProduct.superSwap 𝓛).toLinearMap =
      LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_coe]
  nth_rewrite 1 [← superSwap_symm 𝓛]
  exact LinearEquiv.symm_apply_apply _ x

/-- The printed involution, pointwise: `S (S x) = x` for every `x ∈ 𝔤 ⊗ 𝔤`.
Module: `Canon.Topology.Knot.FiniteType.LieWeightSystem.Super`.
Catalogue: qt-def-super-symmetry-koszul-sign-swap-map. -/
theorem superSwap_superSwap (x : L ⊗[k] L) :
    TensorProduct.superSwap 𝓛 (TensorProduct.superSwap 𝓛 x) = x :=
  LinearMap.congr_fun (superSwap_comp_superSwap 𝓛) x

/-- The printed involution as `Function.Involutive`: `S` is a self-inverse map of `𝔤 ⊗ 𝔤`.
Module: `Canon.Topology.Knot.FiniteType.LieWeightSystem.Super`.
Catalogue: qt-def-super-symmetry-koszul-sign-swap-map. -/
theorem superSwap_involutive : Function.Involutive (TensorProduct.superSwap 𝓛) :=
  superSwap_superSwap 𝓛

end LieSuperWeightAgreement

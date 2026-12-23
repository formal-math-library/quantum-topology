import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.LinearAlgebra.Dual.Defs

universe u v

open TensorProduct

namespace HopfAlgebra

variable {k : Type u} [Field k]

variable (k) in
/-- The right integrals on a bialgebra `H` over a field `k`, in Kuperberg's sense: the linear
functionals `µ : H → k` with `µ(x₍₁₎) x₍₂₎ = µ(x) 1` for every `x : H`. Here `µ` is applied to the
first leg of the coproduct, `(µ ⊗ id)(Δ x) = µ(x) 1`; equivalently, `µ * p = p(1) µ` in the
convolution algebra `H*`. They form a `k`-subspace of `H*`, the zero functional included.

Regime: the declaration is stated for a bialgebra over a field, as the sibling `leftIntegrals`,
because the case of interest, a Hopf algebra, is an instance.
The source works with Hopf objects in a tensor category, where `µ_R` may fail to be a morphism
when `σ = −1`; that setting is not covered here. The source allows integrals to be tensors of
arbitrary type; this declaration covers dual vectors only.

Not claimed: existence (Lemma 3.3), uniqueness up to a scalar (Corollary 3.5), or the
normalisation `µ_R(e_R) = 1`; finite dimension is not asked.
See more: kuperberg-noninvolutory-hopf, §3, pdf p. 20.
Catalogue: qt-def-kuperberg-right-integral. -/
def rightIntegralsOn (H : Type v) [Ring H] [Bialgebra k H] : Submodule k (Module.Dual k H) where
  carrier := {μ : Module.Dual k H | ∀ x : H,
    TensorProduct.lid k H (LinearMap.rTensor H μ (Coalgebra.comul x)) = μ x • (1 : H)}
  add_mem' {μ ν} hμ hν x := by
    rw [LinearMap.rTensor_add, LinearMap.add_apply, map_add, hμ x, hν x, LinearMap.add_apply,
      add_smul]
  zero_mem' x := by simp only [LinearMap.rTensor_zero, LinearMap.zero_apply, map_zero, zero_smul]
  smul_mem' c μ hμ x := by
    rw [LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul, hμ x, LinearMap.smul_apply,
      smul_smul, smul_eq_mul]

end HopfAlgebra

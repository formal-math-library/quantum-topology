import Canon.QuantumGroup.FreeOrthogonal
import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# The cup of a free orthogonal quantum group

The fundamental corepresentation `u` of the free orthogonal quantum group `O⁺(F)` acts on `ℂⁿ`, and
`u ⊗ u` fixes the vector `t_F = ∑ i, e_i ⊗ F e_i`. The maps `1_r ⊗ t_F ⊗ 1_s`, which insert this
vector into a tensor power of `ℂⁿ`, generate all intertwiners between the tensor powers of `u`.
When `Tr (F* F) = 1` the vector `t_F` has norm `1`, and the relation `F F̄ = β` says that it solves
the conjugate equation `(t_F* ⊗ 1) (1 ⊗ t_F) = β`.

## Main definitions

* `Published.FreeOrthogonal.IsNormalizedParameter F β`: `F F̄ = β` and `Tr (F* F) = 1`.
* `Published.FreeOrthogonal.cup F`: the vector `t_F`.
* `Published.FreeOrthogonal.cupAt F r s`: the linear map `1_r ⊗ t_F ⊗ 1_s`.
-/

open Matrix PiTensorProduct TensorProduct

namespace Published.FreeOrthogonal

variable {n : ℕ}

/-- The matrix `F` is a normalised parameter of a free orthogonal quantum group, with constant
`β`: `F F̄ = β`, and `Tr (F* F) = 1`, so that the vector `∑ i, e_i ⊗ F e_i` has norm `1`.

See more: bdv-ergodic-coactions-with p.20
Convention: an arbitrary parameter `F` with `F F̄ = c` is divided by the square root of `Tr (F* F)`, which replaces `c` by `β = c / Tr (F* F)`. -/
def IsNormalizedParameter (F : GL (Fin n) ℂ) (β : ℝ) : Prop :=
  IsAdmissibleParameter F β ∧
    ((F : Matrix (Fin n) (Fin n) ℂ).conjTranspose * (F : Matrix (Fin n) (Fin n) ℂ)).trace = 1

/-- The vector `t_F = ∑ i, e_i ⊗ F e_i` of `ℂⁿ ⊗ ℂⁿ`, with `e_i` the standard basis.

See more: bdv-ergodic-coactions-with p.20
Convention: the formula is used for every matrix `F`. -/
noncomputable def cup (F : Matrix (Fin n) (Fin n) ℂ) : ⨂[ℂ]^2 (Fin n → ℂ) :=
  ∑ i, tprod ℂ ![Pi.single i 1, F *ᵥ Pi.single i 1]

/-- The linear map `1_r ⊗ t_F ⊗ 1_s` from the tensor power `r + s` of `ℂⁿ` to the tensor power
`r + 2 + s`: it inserts the vector `t_F = ∑ i, e_i ⊗ F e_i` after the first `r` factors.

See more: bdv-ergodic-coactions-with p.20
Convention: the vector `t_F` is not divided by its norm; for a normalised parameter `F` the norm is `1`. -/
noncomputable def cupAt (F : Matrix (Fin n) (Fin n) ℂ) (r s : ℕ) :
    ⨂[ℂ]^(r + s) (Fin n → ℂ) →ₗ[ℂ] ⨂[ℂ]^(r + 2 + s) (Fin n → ℂ) :=
  TensorPower.mulEquiv.toLinearMap ∘ₗ
    (TensorPower.mulEquiv.toLinearMap ∘ₗ (TensorProduct.mk ℂ _ _).flip (cup F)).rTensor _ ∘ₗ
      TensorPower.mulEquiv.symm.toLinearMap

end Published.FreeOrthogonal

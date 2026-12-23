import Canon.Published2.HeckeA.StandardBasis
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The Casimir element of the Hecke algebra of type A

The Hecke algebra `H_q(n)`, `q = s ^ 2`, is a symmetric algebra for the standard trace, and the
normalised basis `X_π = s ^ (-ℓ(π)) T_π` is dual to the basis `X_{π⁻¹}`.  The sum of the tensors
`X_π ⊗ X_{π⁻¹}` is the Casimir element, and the sum of the products `X_π g X_{π⁻¹}` is a central
element for every `g`.

## Main definitions

* `Published2.HeckeA.casimir s n`: the Casimir element.
* `Published2.HeckeA.higman s n`: the Higman operator `g ↦ ∑ X_π g X_{π⁻¹}`.
-/

open TensorProduct

namespace Published2.HeckeA

variable {R : Type*} [CommRing R]

/-- **The Casimir element** of the Hecke algebra `H_q(n)`, `q = s ^ 2`, for its standard trace: the
sum of `X_π ⊗ X_{π⁻¹}` over all permutations, where `X_π = s ^ (-ℓ(π)) T_π`.

See more: standard textbooks
Convention: the trace has the value `1` at `1` and `0` at the other basis vectors. -/
noncomputable def casimir (s : Rˣ) (n : ℕ) :
    HeckeAlgebraB R ((s : R) ^ 2 - 1) ((s : R) ^ 2) n ⊗[R]
      HeckeAlgebraB R ((s : R) ^ 2 - 1) ((s : R) ^ 2) n :=
  ∑ π, permutationBraidBasis s 1 n π ⊗ₜ permutationBraidBasis s 1 n π⁻¹

/-- **The Higman operator** of the Hecke algebra `H_q(n)`, `q = s ^ 2`, for its standard trace: it
sends `g` to the central element `∑ X_π g X_{π⁻¹}`, the sum over all permutations, where
`X_π = s ^ (-ℓ(π)) T_π`.

See more: standard textbooks
Convention: the operator of the symmetric algebra for the trace with the value `1` at `1` and `0` at the other basis vectors; it does not depend on the dual bases. -/
noncomputable def higman (s : Rˣ) (n : ℕ) :
    HeckeAlgebraB R ((s : R) ^ 2 - 1) ((s : R) ^ 2) n →ₗ[R]
      HeckeAlgebraB R ((s : R) ^ 2 - 1) ((s : R) ^ 2) n :=
  ∑ π, LinearMap.mulLeft R (permutationBraidBasis s 1 n π) ∘ₗ
    LinearMap.mulRight R (permutationBraidBasis s 1 n π⁻¹)

end Published2.HeckeA

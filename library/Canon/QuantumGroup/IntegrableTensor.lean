/-
The generators of a quantum group on tensor products of integrable highest weight modules.
-/
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Canon.QuantumGroup.IntegrableForm
import Canon.QuantumGroup.IntegrableModule
import Canon.QuantumGroup.IteratedComul

/-!
# Tensor products of integrable highest weight modules

Let `C` be a Cartan datum on `I`, `W` a weight lattice for `C` and `lam = (λ₁, …, λ_ℓ)` a list of
dominant weights.  The tensor product `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` over `ℚ(q)` of the integrable highest
weight modules `QuantumGroup.IntegrableModule W (lam m) (hlam m)` is Mathlib's `PiTensorProduct`
of the family.  The `ℓ`-fold tensor power of the quantum group `U_q(𝔤)`, whose torus consists of
the `q ^ h` with `h` in the dual of the weight lattice, acts on the tensor product of the modules
factor by factor: a pure tensor `u₁ ⊗ ⋯ ⊗ u_ℓ` acts by `u_m` on the factor `m`.  The generators
`E_i` and `F_i` act on the tensor product through their iterated coproducts
`Δ^(ℓ)(E_i) = ∑ K_i ⊗ ⋯ ⊗ K_i ⊗ E_i ⊗ 1 ⊗ ⋯ ⊗ 1` and
`Δ^(ℓ)(F_i) = ∑ 1 ⊗ ⋯ ⊗ 1 ⊗ F_i ⊗ K_i⁻¹ ⊗ ⋯ ⊗ K_i⁻¹`, the elements
`QuantumGroup.Uq.iteratedComulE` and `QuantumGroup.Uq.iteratedComulF` of the tensor power, where
`K_i = q ^ (d_i h_i)`.

## Main definitions

* `QuantumGroup.IntegrableModule.piTensorE W lam hlam i`, `piTensorF W lam hlam i`: the operators
  of `E_i` and `F_i` on the tensor product.
* `QuantumGroup.IntegrableModule.piTensorIntegralForm W lam hlam`: the tensor product of the
  integral forms of the factors, inside the tensor product over `ℚ(q)`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace IntegrableModule

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
  {l : ℕ} (lam : Fin l → P) (hlam : ∀ m, W.IsDominant (lam m))

/-- The action of the generator `E_i` of the quantum group on the tensor product
`V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` of integrable highest weight modules over `ℚ(q)`, for dominant weights
`λ_m = lam m` of a weight lattice `W`: the operator
`v ↦ Δ^(ℓ)(E_i) v` of the iterated coproduct `Δ^(ℓ)(E_i) = QuantumGroup.Uq.iteratedComulE`, an
element of the `ℓ`-fold tensor power of `U_q(𝔤)`.  The tensor power acts on the tensor product
of the modules factor by factor: a pure tensor `u₁ ⊗ ⋯ ⊗ u_ℓ` of elements of `U_q(𝔤)` sends
`x₁ ⊗ ⋯ ⊗ x_ℓ` to `u₁ x₁ ⊗ ⋯ ⊗ u_ℓ x_ℓ`.

See more: webster-knot-invariants-higher-rep p.44
See more: webster-knot-invariants-higher-rep p.48
Convention: the source writes `u · v` or `Δ^(ℓ)(u) v` for the action of an element `u` of `U_q(𝔤)` on the tensor product; this is the operator of `u = E_i`, with `Δ^(ℓ)(E_i)` the element of (5.9), in the tensor power of `Uq` over `ℚ(q)` for the lattice data `W.torusDatum` of the weight lattice, the quantum group that acts on each `V(λ_m)`. -/
noncomputable def piTensorE (i : I) :
    Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) :=
  PiTensorProduct.piTensorHomMap₂
    (PiTensorProduct.tprod (RatFunc ℚ) fun m =>
      (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W (lam m) (hlam m))).toLinearMap)
    (Uq.iteratedComulE (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      W.torusDatum l i)

/-- The action of the generator `F_i` of the quantum group on the tensor product
`V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` of integrable highest weight modules over `ℚ(q)`, for dominant weights
`λ_m = lam m` of a weight lattice `W`: the operator
`v ↦ Δ^(ℓ)(F_i) v` of the iterated coproduct `Δ^(ℓ)(F_i) = QuantumGroup.Uq.iteratedComulF`, an
element of the `ℓ`-fold tensor power of `U_q(𝔤)`.  The tensor power acts on the tensor product
of the modules factor by factor: a pure tensor `u₁ ⊗ ⋯ ⊗ u_ℓ` of elements of `U_q(𝔤)` sends
`x₁ ⊗ ⋯ ⊗ x_ℓ` to `u₁ x₁ ⊗ ⋯ ⊗ u_ℓ x_ℓ`.

See more: webster-knot-invariants-higher-rep p.44
See more: webster-knot-invariants-higher-rep p.48
Convention: the source writes `u · v` or `Δ^(ℓ)(u) v` for the action of an element `u` of `U_q(𝔤)` on the tensor product; this is the operator of `u = F_i`, with `Δ^(ℓ)(F_i)` the element of (5.10), in the tensor power of `Uq` over `ℚ(q)` for the lattice data `W.torusDatum` of the weight lattice, the quantum group that acts on each `V(λ_m)`. -/
noncomputable def piTensorF (i : I) :
    Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) :=
  PiTensorProduct.piTensorHomMap₂
    (PiTensorProduct.tprod (RatFunc ℚ) fun m =>
      (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W (lam m) (hlam m))).toLinearMap)
    (Uq.iteratedComulF (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      W.torusDatum l i)

/-- The integral form `V_λ^ℤ = V_{λ₁}^ℤ ⊗ ⋯ ⊗ V_{λ_ℓ}^ℤ` of the tensor product
`V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`, for dominant weights `λ_m = lam m` of a weight lattice `W`: the submodule
over `ℤ[q, q⁻¹]` spanned by the pure tensors `x₁ ⊗ ⋯ ⊗ x_ℓ` of vectors `x_m` in Lusztig's
integral form `V_{λ_m}^ℤ` of `V(λ_m)`.

See more: webster-knot-invariants-higher-rep p.6
Convention: the tensor product of the integral forms over the ring of Laurent polynomials in `q` with integer coefficients is taken through its image in the tensor product over `ℚ(q)`, the span of the pure tensors of integral vectors. -/
noncomputable def piTensorIntegralForm :
    Submodule (laurentSubalgebra ℤ ℚ) (⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) :=
  Submodule.span (laurentSubalgebra ℤ ℚ)
    {x | ∃ y : ∀ m, IntegrableModule W (lam m) (hlam m),
      (∀ m, y m ∈ integralForm W (lam m) (hlam m)) ∧ x = PiTensorProduct.tprod (RatFunc ℚ) y}

end IntegrableModule

end QuantumGroup

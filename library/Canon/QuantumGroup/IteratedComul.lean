/-
The iterated coproducts of the Chevalley generators of a quantum group.
-/
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Canon.QuantumGroup.Basic

/-!
# Iterated coproducts of the generators of `U_q(𝔤)`

For a quantum group `U_q(𝔤) = QuantumGroup.Uq k q R` and a number `ℓ` of tensor factors, the
coproduct with `Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i` and `Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i` gives, after
`ℓ - 1` steps, the elements

`Δ^(ℓ)(E_i) = ∑ K_i ⊗ ⋯ ⊗ K_i ⊗ E_i ⊗ 1 ⊗ ⋯ ⊗ 1`,
`Δ^(ℓ)(F_i) = ∑ 1 ⊗ ⋯ ⊗ 1 ⊗ F_i ⊗ K_i⁻¹ ⊗ ⋯ ⊗ K_i⁻¹`

of the `ℓ`-fold tensor power of `U_q(𝔤)`, Mathlib's `PiTensorProduct` of the constant family on
`Fin ℓ`.  Here `K_i = K (R.root i)` is the group-like generator in the commutator of `E_i` and
`F_i`, and `K_i⁻¹ = K (-R.root i)`.  This coproduct is the opposite of the coproduct
`Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`, `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i` of the Hopf algebra structure
`QuantumGroup.Uq.hopfAlgebra`; the elements are defined by their formulas.

## Main definitions

* `QuantumGroup.Uq.iteratedComulE k q R ℓ i`, `QuantumGroup.Uq.iteratedComulF k q R ℓ i`: the
  elements `Δ^(ℓ)(E_i)` and `Δ^(ℓ)(F_i)`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable (k : Type*) [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The iterated coproduct `Δ^(ℓ)(E_i)` of the generator `E_i` of the quantum group, an element
of the `ℓ`-fold tensor power of `U_q(𝔤)`: the sum
`E_i ⊗ 1 ⊗ ⋯ ⊗ 1 + K_i ⊗ E_i ⊗ 1 ⊗ ⋯ ⊗ 1 + ⋯ + K_i ⊗ ⋯ ⊗ K_i ⊗ E_i` over the places `m` of the
pure tensors with `E_i` in the place `m`, `K_i` in the places on its left and `1` in the places
on its right, where `K_i = K (R.root i)`.  For two factors it is `E_i ⊗ 1 + K_i ⊗ E_i`.  This
is the iterate of the coproduct of the source, the opposite of the coproduct `comul` of
`QuantumGroup.Uq.hopfAlgebra`: exchanging the two factors of `comul (E i)` gives the element
for two factors.

See more: webster-knot-invariants-higher-rep p.48
See more: webster-knot-invariants-higher-rep p.6
Convention: `K̃_i` of the source is `K_μ` at `μ = R.root i`, the group-like element in the commutator of `E_i` and `F_i`; the source has the field of rational functions in `q` and lattice data of the Kac–Moody algebra. For `ℓ = 0` the empty sum is `0`, the counit of `E_i`. -/
noncomputable def iteratedComulE (l : ℕ) (i : I) : ⨂[k] _ : Fin l, Uq k q R :=
  ∑ m : Fin l, PiTensorProduct.tprod k fun m' : Fin l =>
    if m' < m then K k q R (R.root i) else if m' = m then E k q R i else 1

/-- The iterated coproduct `Δ^(ℓ)(F_i)` of the generator `F_i` of the quantum group, an element
of the `ℓ`-fold tensor power of `U_q(𝔤)`: the sum
`F_i ⊗ K_i⁻¹ ⊗ ⋯ ⊗ K_i⁻¹ + 1 ⊗ F_i ⊗ K_i⁻¹ ⊗ ⋯ ⊗ K_i⁻¹ + ⋯ + 1 ⊗ ⋯ ⊗ 1 ⊗ F_i` over the places
`m` of the pure tensors with `F_i` in the place `m`, `1` in the places on its left and `K_i⁻¹`
in the places on its right, where `K_i⁻¹ = K (-R.root i)`.  For two factors it is
`F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`.  This is the iterate of the coproduct of the source, the opposite of
the coproduct `comul` of `QuantumGroup.Uq.hopfAlgebra`: exchanging the two factors of
`comul (F i)` gives the element for two factors.

See more: webster-knot-invariants-higher-rep p.48
See more: webster-knot-invariants-higher-rep p.6
Convention: `K̃_{-i}` of the source is `K_μ` at `μ = -R.root i`, the inverse of the group-like element in the commutator of `E_i` and `F_i`; the source has the field of rational functions in `q` and lattice data of the Kac–Moody algebra. For `ℓ = 0` the empty sum is `0`, the counit of `F_i`. -/
noncomputable def iteratedComulF (l : ℕ) (i : I) : ⨂[k] _ : Fin l, Uq k q R :=
  ∑ m : Fin l, PiTensorProduct.tprod k fun m' : Fin l =>
    if m' < m then 1 else if m' = m then F k q R i else K k q R (-R.root i)

end Uq

end QuantumGroup

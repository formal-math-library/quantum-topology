/-
Tensor products, duals and homomorphisms of weight modules of quantum `sl₂`.
-/
import Canon.Lemmas.QuantumSl2.Dual

/-!
# Tensor products, duals and homomorphisms of weight modules of quantum `sl₂`

A finite-dimensional weight module of the quantum group `U_q(sl₂)` is given in a weight basis by
the matrices of `E` and `F` (`QuantumSl2.WeightModuleB`). The Hopf algebra structure

`Δ K = K ⊗ K`, `Δ E = E ⊗ K + 1 ⊗ E`, `Δ F = F ⊗ 1 + K⁻¹ ⊗ F`,
`S K = K⁻¹`, `S E = -E K⁻¹`, `S F = -K F`

makes `U_q(sl₂)` act on the tensor product of two weight modules and on the dual of one.

## Main definitions

* `Published3.QuantumSl2.tensorProduct X Y`: the tensor product of two weight modules.
* `Published3.QuantumSl2.dual X`: the dual of a weight module.
* `Published3.QuantumSl2.IsHom X Y f`: the matrix `f` is a homomorphism from `X` to `Y`.
-/

namespace Published3.QuantumSl2

open _root_.QuantumSl2

universe u

variable {k : Type u} [Field k] {q : kˣ}

/-- The tensor product of two finite-dimensional weight modules of the quantum group `U_q(sl₂)`:
the tensor product of the vector spaces, in the product of the two weight bases, on which the
quantum group acts through its coproduct, `E` by `E ⊗ K + 1 ⊗ E` and `F` by `F ⊗ 1 + K⁻¹ ⊗ F`. As
`K` acts by `K ⊗ K`, the weights of the two factors add.

See more: egno-tensor-categories p.118
See more: egno-tensor-categories p.109
Convention: the coproduct is the one of the first source; others use the opposite coproduct or a symmetric one, which give isomorphic modules. -/
abbrev tensorProduct (X Y : WeightModuleB q) : WeightModuleB q :=
  X.tensorObj Y

/-- The dual of a finite-dimensional weight module `X` of the quantum group `U_q(sl₂)`: the dual
space, in the basis dual to the weight basis, on which an element `a` of the quantum group acts by
the transpose of the action of its antipode `S a` on `X`. So `E` acts by the transpose of
`-E K⁻¹`, `F` by the transpose of `-K F`, and the weights change sign.

See more: egno-tensor-categories p.118
See more: egno-tensor-categories p.112
Convention: this is the left dual of the second source, defined by the antipode `S` and not by its inverse. -/
abbrev dual (X : WeightModuleB q) : WeightModuleB q :=
  X.dual

/-- The matrix `f`, with rows indexed by the weight basis of `Y` and columns by that of `X`, is a
homomorphism of weight modules of quantum `sl₂` from `X` to `Y`: it preserves weights and commutes
with the actions of `E` and `F`.

See more: standard textbooks
Convention: `f` preserves weights, which implies that it commutes with `K` and is equivalent to it when `q` is not a root of unity. -/
def IsHom (X Y : WeightModuleB q) (f : Matrix Y.ι X.ι k) : Prop :=
  f ∈ WeightModuleB.homSubmodule X Y

end Published3.QuantumSl2

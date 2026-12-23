/-
Diagonal operators on the tensor product of two weight modules.
-/
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.LinearAlgebra.DirectSum.TensorProduct

/-!
# The Cartan factor of an R-matrix

Let `V` and `W` be modules that are direct sums of weight spaces.  A function `f` of two weights
gives an operator on `V ⊗ W`, which multiplies `v ⊗ w` by `f (μ, ν)` for vectors `v` and `w` of the
weights `μ` and `ν`.  For the values `q ^ (μ, ν)` of an invariant form this is the Cartan factor `κ`
of the universal R-matrix of a quantum group.

## Main definitions

* `Published3.weightOperator hV hW f`: the operator on `V ⊗ W` attached to `f`.
-/

namespace Published3

open TensorProduct

variable {R : Type*} [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
variable {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- The operator on `V ⊗ W` that multiplies `v ⊗ w` by `f μ ν` for `v` of weight `μ` and `w` of
weight `ν`: `V` and `W` are the direct sums of submodules `𝒱 μ` and `𝒲 ν`, their weight spaces, and
the operator acts as `f μ ν` on the summand `𝒱 μ ⊗ 𝒲 ν` of `V ⊗ W`.

See more: Martin and Tsymbaliuk, Two-parameter quantum groups and R-matrices: classical types,
arXiv:2407.01450, Section 4.1 (before Theorem 4.1) (the map of a function f o`f` two weights);
Costantino, Geer and Patureau-Mirand, Some remarks on the unrolled quantum group of sl(2),
arXiv:1406.0410
See more: balagovic-kolb-universal-k-matrix p.16
Convention: for any scalars `f μ ν`, also zero, and any two modules with a direct sum decomposition, where the sources take weight modules of a quantum group; the second source has `f μ ν = q ^ (μ, ν)`. -/
noncomputable def weightOperator {𝒱 : ι → Submodule R V} (hV : DirectSum.IsInternal 𝒱)
    {𝒲 : κ → Submodule R W} (hW : DirectSum.IsInternal 𝒲) (f : ι → κ → R) :
    Module.End R (V ⊗[R] W) :=
  let e := TensorProduct.congr (LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝒱) hV).symm
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝒲) hW).symm ≪≫ₗ
    TensorProduct.directSum R R (fun μ => 𝒱 μ) fun ν => 𝒲 ν
  e.symm.toLinearMap ∘ₗ DFinsupp.mapRange.linearMap (fun p => f p.1 p.2 • LinearMap.id) ∘ₗ
    e.toLinearMap

end Published3

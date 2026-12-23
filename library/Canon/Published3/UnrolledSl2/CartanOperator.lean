/-
The operator `q ^ (H ⊗ H / 2)` on a tensor product of weight modules.
-/
import Canon.RepresentationTheory.QuantumGroup.Unrolled.BraidingTwist

/-!
# The operator `q ^ (H ⊗ H / 2)`

## Main definitions

* `Published3.UnrolledSl2.cartanOperator M N`: the operator `q ^ (H ⊗ H / 2)` on the tensor product
  of two weight modules of the unrolled quantum group of `sl(2)`.
-/

universe u

open QuantumSl2
open scoped TensorProduct

namespace Published3

namespace UnrolledSl2

/-- The operator `q ^ (H ⊗ H / 2)` on the tensor product of two weight modules `M` and `N` of the
restricted unrolled quantum group of `sl(2)` at `q = exp (π i / r)`: it multiplies `v ⊗ w` by
`q ^ (μ ν / 2) = exp (π i μ ν / (2 r))` for a vector `v` of weight `μ` and a vector `w` of weight
`ν`. It is one of the two factors of the R-matrix.

See more: costantino-geer-patureau-surgery-non-semisimple p.38
Convention: `r = 0`, outside the source's range, is allowed; the weight modules are then zero. -/
noncomputable def cartanOperator {r : ℕ} (M N : WeightModule.{u} r) : Module.End ℂ (M ⊗[ℂ] N) :=
  WeightModule.qHH M N

end UnrolledSl2

end Published3

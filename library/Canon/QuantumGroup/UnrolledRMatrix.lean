/-
The R-matrix of the unrolled quantum group of `sl(2)` on a tensor product of two weight modules.
-/
import Canon.QuantumGroup.UnrolledWeight
import Canon.CGP.Scalars
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Lagrange

/-!
# The R-matrix on weight modules of `U_q^H sl(2)`

For two weight modules `V`, `W` of the unrolled quantum group at `q = exp (π i / r)` the operator

`R = q ^ (H ⊗ H / 2) ∑_{n < r} ({1} ^ (2 n) / {n}!) q ^ (n (n - 1) / 2) E ^ n ⊗ F ^ n`

acts on `V ⊗ W`; here `q ^ (H ⊗ H / 2)` multiplies `v ⊗ w` by `q ^ (μ ν / 2)` when `v` and `w`
are weight vectors of weights `μ` and `ν`.  Followed by the flip of the two factors it is the
braiding of the category of weight modules.

## Main definitions

* `QuantumGroup.UnrolledSl2.WeightModuleB.rMatrix V W`: the operator `R` on `V ⊗ W`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace UnrolledSl2

namespace WeightModuleB

/-- The R-matrix of the unrolled quantum group at `q = exp (π i / r)` on the tensor product of
two weight modules `V` and `W`: the operator

`q ^ (H ⊗ H / 2) ∘ ∑_{n = 0}^{r - 1} ({1} ^ (2 n) / {n}!) q ^ (n (n - 1) / 2) • (E ^ n ⊗ F ^ n)`

on `V ⊗ W`, where `{x} = q ^ x - q ^ (-x)` and `{n}! = {1} ⋯ {n}`.  The factor
`q ^ (H ⊗ H / 2)` is the sum over the weights `μ` of `V` and `ν` of `W` of `q ^ (μ ν / 2)` times
the tensor product of the projections onto the two weight spaces, so that it multiplies `v ⊗ w`
by `q ^ (μ ν / 2)` for weight vectors `v`, `w` of weights `μ`, `ν`.  The projection onto the
weight space of a weight is written as a polynomial in `H`: the Lagrange basis polynomial of
that weight among the weights of the module.  The source takes `r ≥ 2`; for `r = 0` the sum is
empty and the operator is zero.

See more: costantino-geer-patureau-surgery-non-semisimple p.38
Convention: for `r ≤ 1`, outside the source's range `r ≥ 2`, the same formula is kept: for `r = 0` the sum is empty and the value is `0`; for `r = 1` only the term `n = 0` is left and the value is `q ^ (H ⊗ H / 2)`. -/
noncomputable def rMatrix {r : ℕ} (V W : WeightModuleB r) :
    Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) :=
  (∑ μ : (V.obj.ρ H).Eigenvalues, ∑ ν : (W.obj.ρ H).Eigenvalues,
      CGP.qPow r (μ * ν / 2) •
        TensorProduct.map
          (Polynomial.aeval (V.obj.ρ H)
            (Lagrange.basis Finset.univ (fun κ : (V.obj.ρ H).Eigenvalues => (κ : ℂ)) μ))
          (Polynomial.aeval (W.obj.ρ H)
            (Lagrange.basis Finset.univ (fun κ : (W.obj.ρ H).Eigenvalues => (κ : ℂ)) ν))) *
    ∑ n ∈ Finset.range r,
      (CGP.qBrace r 1 ^ (2 * n) / CGP.qBraceFactorial r n * CGP.qPow r (n * (n - 1) / 2)) •
        TensorProduct.map (V.obj.ρ E ^ n) (W.obj.ρ F ^ n)

end WeightModuleB

end UnrolledSl2

end QuantumGroup

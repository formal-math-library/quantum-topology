/-
The ribbon operator of the unrolled quantum group of `sl(2)` on a weight module.
-/
import Canon.QuantumGroup.UnrolledWeight
import Canon.QuantumGroup.UnrolledHopf
import Canon.CGP.Scalars
import Canon.Lemmas.LinearAlgebra.SpectralProjection

/-!
# The ribbon operator on weight modules of `U_q^H sl(2)`

On a weight module `V` of the unrolled quantum group at `q = exp (π i / r)` the operator

`θ = K ^ (r - 1) ∑_{n < r} ({1} ^ (2 n) / {n}!) q ^ (n (n - 1) / 2) S(F ^ n) q ^ (-H² / 2) E ^ n`

acts; here `S` is the antipode and `q ^ (-H² / 2)` multiplies a weight vector of weight `μ` by
`q ^ (-μ² / 2)`.  It commutes with the action of the algebra and is invertible, and the twist of
the category of weight modules is the action of its inverse.

## Main definitions

* `QuantumGroup.UnrolledSl2.WeightModuleB.ribbonOperator V`: the operator `θ` on `V`.
-/

namespace QuantumGroup

namespace UnrolledSl2

namespace WeightModuleB

/-- The operator `θ` of the unrolled quantum group at `q = exp (π i / r)` on a weight module `V`:

`K ^ (r - 1) ∘ ∑_{n = 0}^{r - 1} ({1} ^ (2 n) / {n}!) q ^ (n (n - 1) / 2) •
  (S(F ^ n) ∘ q ^ (-H² / 2) ∘ E ^ n)`,

where `{x} = q ^ x - q ^ (-x)`, `{n}! = {1} ⋯ {n}`, `S` is the antipode of the Hopf algebra, and
each element of the algebra stands for its action on `V`.  The factor `q ^ (-H² / 2)` is the sum
over the weights `μ` of `V` of `q ^ (-μ² / 2)` times the projection onto the weight space, so
that it multiplies a weight vector of weight `μ` by `q ^ (-μ² / 2)`.

Convention: for `r ≤ 1`, outside the source's range `r ≥ 2`, the same formula is kept: for `r = 0` the sum is empty and the value is `0`; for `r = 1` only the term `n = 0` is left and the value is `q ^ (-H² / 2)`.

See more: costantino-geer-patureau-surgery-non-semisimple p.38 -/
noncomputable def ribbonOperator {r : ℕ} (V : WeightModuleB r) : Module.End ℂ V.obj.V :=
  V.obj.ρ K ^ (r - 1) * ∑ n ∈ Finset.range r,
    (CGP.qBrace r 1 ^ (2 * n) / CGP.qBraceFactorial r n * CGP.qPow r (n * (n - 1) / 2)) •
      (V.obj.ρ (HopfAlgebra.antipode ℂ (F ^ n)) *
        Module.End.spectralFun (V.obj.ρ H) (fun μ => CGP.qPow r (-μ ^ 2 / 2)) * V.obj.ρ E ^ n)

end WeightModuleB

end UnrolledSl2

end QuantumGroup

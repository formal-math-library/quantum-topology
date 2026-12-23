/-
The quasi-R-matrix of the restricted unrolled quantum group of `sl(2)`.
-/
import Canon.RepresentationTheory.QuantumGroup.Unrolled.WeightModule

/-!
# The quasi-R-matrix of the restricted unrolled quantum group of `sl(2)`

Ohtsuki's R-matrix of the restricted unrolled quantum group `U` of `sl(2)` at `q = exp (π i / r)`
is the product of the operator `q ^ (H ⊗ H / 2)`, which makes sense on weight modules only, and of
a sum that is an element of the algebra `U ⊗ U`. This file defines the second factor.

## Main definitions

* `Published3.UnrolledSl2.quasiRMatrix r`: the sum, an element of `U ⊗ U`.
-/

open QuantumSl2
open scoped TensorProduct

namespace Published3

namespace UnrolledSl2

/-- The *quasi-R-matrix* of the restricted unrolled quantum group `U` of `sl(2)` at
`q = exp (π i / r)`: the element

`∑_{n = 0}^{r - 1} ({1} ^ (2 n) / {n}!) q ^ (n (n - 1) / 2) E ^ n ⊗ F ^ n`

of `U ⊗ U`, where `{x} = q ^ x - q ^ (-x)` and `{n}! = {1} {2} ⋯ {n}`. It is the factor of
Ohtsuki's R-matrix that acts first; the other factor is the operator `q ^ (H ⊗ H / 2)` on a tensor
product of weight modules.

See more: costantino-geer-patureau-surgery-non-semisimple p.38
See more: standard notion (quasi-R-matrix: Costantino–Geer–Patureau-Mirand, Some remarks on the unrolled
quantum group of sl(2), arXiv:1406.0410, Section 2, (5))
Convention: for `r ≤ 1`, outside the source's range `r ≥ 2`, the same formula is kept: `U` is the zero ring for `r = 0`, and for `r = 1` the sum is `1`. -/
noncomputable def quasiRMatrix (r : ℕ) :
    Restricted ℂ (qRootUnit r) r ⊗[ℂ] Restricted ℂ (qRootUnit r) r :=
  ∑ n ∈ Finset.range r,
    (qBracket r 1 ^ (2 * n) / (∏ j ∈ Finset.Icc 1 n, qBracket r j) * qPow r (n * (n - 1) / 2)) •
      ((Restricted.gen .E ^ n) ⊗ₜ[ℂ] (Restricted.gen .F ^ n))

end UnrolledSl2

end Published3

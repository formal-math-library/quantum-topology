import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.DualNumber

/-!
# Khovanov's graded Frobenius algebra `V`

The two-dimensional graded algebra that Khovanov homology attaches to a circle, realised on the
dual numbers `k[ε]`: the basis vector `v₊` is the unit `1`, placed in degree `1`, and `v₋` is `ε`,
placed in degree `-1`. `Khovanov.gradedFrobeniusV` lists the unit map, the multiplication, the
comultiplication, the counit and the grading.
-/

open scoped TensorProduct

namespace Khovanov

/-- Khovanov's Frobenius algebra `V` over a field `k`, on the dual numbers `k[ε]` with `v₊ = 1`
and `v₋ = ε`. The value lists, in this order,

* the unit map `k → V`, which sends `1` to `v₊`;
* the multiplication `V ⊗ V → V`, that of `k[ε]`, for which `v₊` is the unit and `v₋ * v₋ = 0`;
* the comultiplication `V → V ⊗ V`, which sends `v₊` to `v₊ ⊗ v₋ + v₋ ⊗ v₊` and `v₋` to
  `v₋ ⊗ v₋`;
* the counit `V → k`, which reads off the coefficient of `v₋`;
* the grading, in which the line through `v₊` is the piece of degree `1`, the line through `v₋`
  the piece of degree `-1`, and every other piece is zero.

See more: bar-natan-khovanov-2002 p.34
See more: bar-natan-khovanov-2002 p.2
-/
def gradedFrobeniusV (k : Type*) [Field k] :
    (k →ₗ[k] DualNumber k) × (DualNumber k ⊗[k] DualNumber k →ₗ[k] DualNumber k) ×
      (DualNumber k →ₗ[k] DualNumber k ⊗[k] DualNumber k) × (DualNumber k →ₗ[k] k) ×
      (ℤ → Submodule k (DualNumber k)) :=
  (Algebra.linearMap k (DualNumber k),
  LinearMap.mul' k (DualNumber k),
  (TrivSqZeroExt.fstHom k k k).toLinearMap.smulRight
      ((1 : DualNumber k) ⊗ₜ[k] DualNumber.eps + DualNumber.eps ⊗ₜ[k] (1 : DualNumber k)) +
    (TrivSqZeroExt.sndHom k k).smulRight (DualNumber.eps ⊗ₜ[k] (DualNumber.eps : DualNumber k)),
  TrivSqZeroExt.sndHom k k,
  fun m =>
    if m = 1 then Submodule.span k {1}
    else if m = -1 then Submodule.span k {DualNumber.eps}
    else ⊥)

end Khovanov

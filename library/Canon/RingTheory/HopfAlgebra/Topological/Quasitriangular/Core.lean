import Canon.RingTheory.HopfAlgebra.Topological.Basic.Core
import Mathlib.LinearAlgebra.Trace

open TensorProduct CompletedTensorProduct

universe u v

noncomputable section

variable {k : Type u} [Field k]

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries k)}
local notation "ι" => AdicCompletion.of 𝔥

namespace CompletedTensorProduct

variable (A : Type*) [Ring A] [Algebra (PowerSeries k) A]

/-- The product `Â × Â → Â` of the `h`-adic completion `Â` of a `k⟦h⟧`-algebra `A` (for `A = H ⊗ H`, the
product of `H ⊗̂ H`): the unique `k⟦h⟧`-bilinear map that restricts along `ι` to the product of `A`
(`completedMul_of`, `completedMul_unique` in the file of checks). Being `k⟦h⟧`-bilinear, it sends
`hⁿ Â` in either argument into `hⁿ Â`, so it is `h`-adically continuous (`completedMul_mem_pow`).
The source names no such map: it multiplies in `H ⊗̂ H` and `H^{⊗̂ 3}` (§2.2) without comment, and
this is the module's device for those products. Regime: any field `k` (the source: `ℂ`) and any
`k⟦h⟧`-algebra `A`, commutative or not.
Not claimed: a ring structure on `Â`. Associativity and the unit `ι 1` are not part of this
declaration, and no `Mul` or `Ring` instance is declared.
See more: none printed; it serves Habiro–Lê §2.2.
Catalogue: qt-aux-product-of-the-completion-of-an-algebra-over-formal-power-series. -/
def completedMul :
    AdicCompletion 𝔥 A →ₗ[PowerSeries k] AdicCompletion 𝔥 A →ₗ[PowerSeries k] AdicCompletion 𝔥 A :=
  TensorProduct.curry (map (LinearMap.mul' _ A) ∘ₗ tensor A A)

end CompletedTensorProduct

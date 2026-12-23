/-
The growth filtration of a module over an algebra.
-/
import Mathlib.Algebra.Algebra.Operations

/-!
# The growth filtration of a module over an algebra

How fast a module `M` over an algebra `A` grows is measured by the dimensions of the subspaces
`V ^ m F`, where `V` is a finite-dimensional space of generators of `A` and `F` one of generators
of `M`. The order of growth is the Gelfand–Kirillov dimension of `M`.

## Main definitions

* `Published3.growthFiltration V F m`: the subspace `V ^ m F` of `M`.
-/

namespace Published3

variable {K A M : Type*} [CommRing K] [Ring A] [Algebra K A] [AddCommGroup M] [Module K M]
  [Module A M] [IsScalarTower K A M]

/-- The step `V ^ m F` of the **growth filtration** of a module `M` over a `K`-algebra `A`, for a
subspace `V` of `A` and a subspace `F` of `M`: the span of the products `v₁ ⋯ v_m x` with `m`
factors `v₁, …, v_m` from `V` and a vector `x` from `F`.

Original citation: Krause, Lenagan, Growth of Algebras and Gelfand–Kirillov Dimension.
See more: standard notion (Bavula, Filter Dimension, arXiv:math/0506066, §2)
Convention: `K` is any commutative ring and `V`, `F` are any submodules; the literature takes a field and finite-dimensional spaces that generate `A` and `M`, with `1` in `V`, so that the steps increase and exhaust `M`. -/
def growthFiltration (V : Submodule K A) (F : Submodule K M) (m : ℕ) : Submodule K M :=
  V ^ m • F

end Published3

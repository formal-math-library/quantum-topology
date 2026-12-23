/-
The square of the Weyl denominator.
-/
import Canon.RootSystem.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# The square of the Weyl denominator

The Weyl denominator `∏ (e^(β/2) - e^(-β/2))`, a product over the positive roots `β` of a root
system, lies in the group ring of the weight lattice.  Its square lies in the group ring of the root
lattice.

## Main definition

* `Published3.weylDenominatorSquare`: the square of the Weyl denominator.
-/

namespace Published3

open QuantumGroup

/-- The **square of the Weyl denominator** of a Cartan datum of finite type, in the group ring
`k[Y]` of the root lattice `Y`: the product of `e^β - 2 + e^(-β)` over the positive roots `β`.  The
factor is the square of `e^(β/2) - e^(-β/2)`.  The denominator itself, the product of these
differences, need not lie in `k[Y]`.

See more: habiro-le-unified-simple-lie p.104
See more: standard notion (up to the sign `(-1)^N`, for `N` positive roots, the density in Weyl's integration formula)
Convention: the source has the denominator `D` itself, the product of `K_β⁻¹ - K_β`; this is `D ^ 2`, with `e^β` for `K_(2β)` and over any commutative ring; a root is given by its coefficients on the simple roots; if there are infinitely many positive roots, which is outside finite type, the product is `1`. -/
noncomputable def weylDenominatorSquare (k : Type*) [CommRing k] {I : Type*} [Fintype I]
    (C : CartanDatum I) : AddMonoidAlgebra k (I → ℤ) :=
  ∏ᶠ β ∈ C.positiveRoots, (AddMonoidAlgebra.single β 1 - 2 + AddMonoidAlgebra.single (-β) 1)

end Published3

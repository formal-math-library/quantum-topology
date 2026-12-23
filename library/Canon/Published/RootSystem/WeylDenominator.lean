/-
The Weyl denominator of a Cartan datum.
-/
import Canon.RootSystem.Highest
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# The Weyl denominator

Let `C` be a Cartan datum of finite type.  Its *Weyl denominator* is the denominator of Weyl's
character formula in product form, `e^ρ ∏ (1 - e^(-β))`, the product over the positive roots `β`.
It lies in the group ring `ℤ[P]` of the weight lattice `P`, with basis the `e^x`.

As in `Canon.RootSystem.Basic`, a weight is the integer vector of its coordinates in the
fundamental weights, and a root that of its coefficients on the simple roots.

## Main definition

* `Published.RootSystem.weylDenominator`: the Weyl denominator of a Cartan datum.
-/

namespace Published.RootSystem

open QuantumGroup

variable {I : Type*} [Fintype I]

/-- The *Weyl denominator* `e^ρ ∏_{β > 0} (1 - e^(-β))` of a Cartan datum of finite type, an
element of the group ring `ℤ[I → ℤ]` of the weight lattice.  The product is over the positive
roots, and `ρ` is half their sum.

See more: habiro-le-unified-simple-lie p.104
Convention: the basis element `e^x` of the group ring stands for the source's `K_{-2x}`, so that the factor `K_β⁻¹ - K_β` is `e^(β/2) - e^(-β/2)` and the factors `e^(β/2)` multiply to `e^ρ`; for a datum that is not of finite type, which has infinitely many positive roots, the product over them is read as `1`. -/
noncomputable def weylDenominator (C : CartanDatum I) : AddMonoidAlgebra ℤ (I → ℤ) :=
  AddMonoidAlgebra.single C.rho 1 *
    ∏ᶠ β ∈ C.positiveRoots, (1 - AddMonoidAlgebra.single (-C.toWeight β) 1)

end Published.RootSystem

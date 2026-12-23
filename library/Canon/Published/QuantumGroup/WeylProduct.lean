/-
The Weyl product of a Cartan datum at a parameter of the quantum group.
-/
import Canon.RootSystem.Basic
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The quantum Weyl product

Let `𝔤` be a semisimple Lie algebra with Cartan datum `C` and let `ζ` be an invertible element of
a commutative ring, the value of the parameter of the quantum group `U_ζ(𝔤)`. The *quantum Weyl
product* at a weight `y` is the product of the differences `ζ^(β, y) - ζ^(-(β, y))` over the
positive roots `β`. By Weyl's formula the quotient of its values at `x + ρ` and at `ρ` is the
quantum dimension of the Weyl module of highest weight `x`, where this quotient makes sense.

* `Published.QuantumGroup.weylProduct`: the quantum Weyl product.
-/

namespace Published.QuantumGroup

open _root_.QuantumGroup

/-- The *quantum Weyl product* of a Cartan datum `C` at a weight `y`: the product
`∏_{β > 0} (ζ^(β, y) - ζ^(-(β, y)))` over the positive roots `β`, for an invertible element `ζ` of a
commutative ring. It is the numerator, for `y = x + ρ`, and the denominator, for `y = ρ`, of Weyl's
formula for the quantum dimension of the Weyl module of highest weight `x`.

See more: sawin-roots-of-unity p.19
Convention: `y` is given in the fundamental weights and the form is that of the datum, `(α_i, y) = d i * y i`, the source's when the short roots have `d i = 1`; the parameter may be any unit of a commutative ring; meant for finite type: infinitely many positive roots give an infinite product's default value. -/
noncomputable def weylProduct {I R : Type*} [Fintype I] [CommRing R] (C : CartanDatum I) (ζ : Rˣ)
    (y : I → ℤ) : R :=
  ∏ᶠ β ∈ C.positiveRoots, (↑(ζ ^ C.form β y) - ↑(ζ ^ (-C.form β y)))

end Published.QuantumGroup

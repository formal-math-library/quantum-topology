/-
The value of beads on closed curves.
-/
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Beads on closed curves

In the construction of link invariants from a Hopf algebra `H` a diagram puts elements of `H`, the
beads, on the components of a link.  The beads of each component are multiplied, in the order which
they have along the component, and a linear form is applied to the product.  The values of the
components are multiplied, and the result is extended linearly to sums of beads.

## Main definitions

* `Published2.ClosedBeads.value φ`: the value of a tensor of beads.
-/

open TensorProduct

namespace Published2.ClosedBeads

variable {k H C : Type*} [CommSemiring k] [Semiring H] [Algebra k H] [Fintype C] {n : C → ℕ}

/-- The **value of beads on closed curves**: the curves are the members of the finite type `C`, and
the curve `c` carries `n c` beads, numbered in the order in which they stand in their product.
The value of the beads `x (c, j)` is the product over all curves `c` of
`φ (x (c, 0) * x (c, 1) * ⋯ * x (c, n c - 1))`, and it is extended linearly to the tensor power of
`H`.

See more: lyubashenko-invariants-mcg p.60
Convention: for any linear form `φ` on any algebra `H`; the source has a left integral of a Hopf algebra. The beads `x₁, …, xₙ`, as read there from the base point, have the product `xₙ ⋯ x₁`, so the bead with the number `0` is the last one read. -/
noncomputable def value (φ : H →ₗ[k] k) : (⨂[k] _ : Σ c : C, Fin (n c), H) →ₗ[k] k :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k C k).compMultilinearMap fun c =>
    φ.compMultilinearMap (MultilinearMap.mkPiAlgebraFin k (n c) H))

end Published2.ClosedBeads

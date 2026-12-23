/-
The dual Weyl vector of a root pairing with a base.
-/
import Mathlib.LinearAlgebra.RootSystem.Base

/-!
# The dual Weyl vector

Half the sum of the positive coroots.  It pairs to one with every simple root, so that its pairing
with a root is the height of the root.

## Main definitions

* `Published2.RootSystem.dualWeylVector`: the dual Weyl vector `ρ^∨ = ½ ∑_{α > 0} α^∨`.
-/

namespace Published2.RootSystem

variable {ι R M N : Type*} [Fintype ι] [Field R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

open Classical in
/-- The **dual Weyl vector** `ρ^∨` of a root pairing `P` with respect to a base `b`: half the sum of
the coroots `α^∨` of the positive roots `α`. For the root system of a semisimple Lie algebra with
respect to a Cartan subalgebra `𝔥` it is an element of `𝔥`.

See more: balagovic-kolb-universal-k-matrix p.24
See more: lusztig-asterisque-101-q-analog p.3
See more: berenstein-zelevinsky-quantum-cluster p.32 -/
noncomputable def dualWeylVector (P : RootPairing ι R M N) (b : P.Base) : N :=
  (2 : R)⁻¹ • ∑ i with b.IsPos i, P.coroot i

end Published2.RootSystem

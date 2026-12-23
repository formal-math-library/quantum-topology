import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Tensor product and unit of representations of a bialgebra

For a bialgebra `H` over `k`, with representations given by their action maps
`ρ : H →ₐ[k] Module.End k X`:

* `Bialgebra.tensorRep ρX ρY` is the action of `H` on `X ⊗[k] Y` through the comultiplication;
* `Bialgebra.unitRep k H` is the action of `H` on `k` through the counit.

These are the tensor product and the unit object of the monoidal category `Rep(H)`.
-/

noncomputable section

open TensorProduct

namespace Bialgebra

variable {k H X Y : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H] [AddCommMonoid X]
  [Module k X] [AddCommMonoid Y] [Module k Y]

/-- The tensor product in `Rep(H)` of representations `ρ_X`, `ρ_Y` of a bialgebra `H`: the action
`ρ_{X ⊗ Y}(a) = (ρ_X ⊗ ρ_Y)(Δ a)` on `X ⊗ Y`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, unnumbered, p. 92.
Catalogue: qt-con-rep-h-as-a-monoidal-category-for-h-a-bialgebra. -/
def tensorRep (ρX : H →ₐ[k] Module.End k X) (ρY : H →ₐ[k] Module.End k Y) :
    H →ₐ[k] Module.End k (X ⊗[k] Y) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
    ((Algebra.TensorProduct.map ρX ρY).comp (comulAlgHom k H))

variable (k H) in
/-- The unit object `1 = k` of `Rep(H)`: `H` acts on `k` through the counit, `ρ_1(a) = ε(a)`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, unnumbered, p. 92.
Catalogue: qt-con-rep-h-as-a-monoidal-category-for-h-a-bialgebra. -/
def unitRep : H →ₐ[k] Module.End k k :=
  (Algebra.ofId k (Module.End k k)).comp (counitAlgHom k H)

end Bialgebra

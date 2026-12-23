/-
Right coideal subalgebras of bialgebras.
-/
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Right coideal subalgebras

## Main definitions

* `Bialgebra.IsRightCoideal`: a subalgebra `B` of a bialgebra `H` with `Δ B ⊆ B ⊗ H`.
-/

open scoped TensorProduct

namespace Bialgebra

variable {k H : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]

/-- A subalgebra `B` of a bialgebra `H` is a **right coideal subalgebra** when the comultiplication
maps it into the image of `B ⊗ H` in `H ⊗ H`.

See more: kolb-quantum-symmetric-kac p.21
See more: balagovic-kolb-universal-k-matrix p.27
Convention: `B ⊗ H` is read as its image in `H ⊗ H`, which over a field is a copy of it; the ground ring may be any commutative semiring. -/
def IsRightCoideal (B : Subalgebra k H) : Prop :=
  ∀ b ∈ B, Coalgebra.comul (R := k) b ∈
    (Algebra.TensorProduct.map B.val (AlgHom.id k H)).range

end Bialgebra

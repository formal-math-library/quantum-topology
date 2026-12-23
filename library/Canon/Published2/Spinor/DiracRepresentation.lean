import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The Dirac representation of `SL(2, ℂ)`

The group `SL(2, ℂ)` is the spin group `Spin⁺(1, 3)` of Minkowski space.  A Dirac spinor is a pair
of two Weyl spinors; the matrices of `SL(2, ℂ)` act on the first, and the inverses of their
conjugate transposes on the second.  With this action the group lies in the Clifford algebra of
Minkowski space, given by the gamma matrices in chiral form.

## Main definition

* `Published2.Spinor.diracRepresentation`: the action of `SL(2, ℂ)` on Dirac spinors.
-/

open Matrix

open scoped MatrixGroups

namespace Published2.Spinor

/-- The **Dirac representation** of the group `SL(2, ℂ) = Spin⁺(1, 3)` on the spinors of Minkowski
space with four components: a matrix `M` acts on the first two components by `M`, and on the last
two by the inverse of the conjugate transpose of `M`.

See more: standard textbooks
Convention: the gamma matrices are in chiral form, so that the first two and the last two components are Weyl spinors. -/
def diracRepresentation : SL(2, ℂ) →* Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ where
  toFun M := fromBlocks M 0 0 (M⁻¹).1ᴴ
  map_one' := by simp
  map_mul' M N := by simp [fromBlocks_multiply]

end Published2.Spinor

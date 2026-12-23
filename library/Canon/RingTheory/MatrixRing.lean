import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Data.Matrix.Mul

/-!
# The matrix ring `M_n(C)`

For a commutative ring `C`, the ring of square matrices of size `n` with entries in `C`, as an
object of the category of rings.
-/

universe u

/-- The ring `M_n(C)` of `n × n` matrices with entries in a commutative ring `C`: the square arrays
indexed by `Fin n`, with entrywise addition and the matrix product, as an object of the category
of rings. For `n = 0`, which the source leaves out, this is the zero ring.

See more: fkl-unicity p.4; fkl-unicity p.4 -/
def RingCat.matrix (n : ℕ) (C : Type u) [CommRing C] : RingCat.{u} :=
  RingCat.of (Matrix (Fin n) (Fin n) C)

import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic

/-!
# The endomorphism algebra of a corepresentation matrix

The complex matrices that commute with a square matrix over a complex algebra.  For the matrix of a
finite-dimensional corepresentation they are its intertwiners with itself.

## Main definitions

* `endAlgebra v`: the algebra `End(v)`.
-/

namespace Published.CompactQuantumGroup

/-- The algebra `End(v)` of a corepresentation matrix `v` over `A`: the complex matrices `T` which,
read as matrices over `A`, commute with `v`.

See more: banica-principles-operator-algebras p.168
Convention: the condition does not mention the comultiplication, so `v` may be any square matrix over a complex algebra. -/
def endAlgebra {ι A : Type*} [Fintype ι] [DecidableEq ι] [Ring A] [Algebra ℂ A]
    (v : Matrix ι ι A) : Subalgebra ℂ (Matrix ι ι ℂ) :=
  (Subalgebra.centralizer ℂ {v}).comap (Algebra.ofId ℂ A).mapMatrix

end Published.CompactQuantumGroup

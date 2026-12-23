import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Group.Units.Basic

/-!
# Colours of punctures in the skein-theoretic quantum theories

The colours that the SU(2) and SO(3) theories of level parameter `r` allow at a puncture, and the
scalar by which a small loop around a puncture of a given colour acts.
-/

namespace Canon.QuantumRep

/-- The colours of the SU(2) theory with parameter `r`: the integers `0, 1, …, r - 2`.


-/
def suTwoColours (r : ℕ) : Finset ℕ := Finset.range (r - 1)

/-- The colours of the SO(3) theory with parameter `r`: the even integers among `0, 1, …, r - 2`,
so for odd `r` the integers `0, 2, …, r - 3`.


-/
def soThreeColours (r : ℕ) : Finset ℕ := (suTwoColours r).filter fun c => Even c

variable {R : Type*} [CommRing R]

/-- The scalar by which a small loop around a puncture of colour `c` acts when the bracket
variable is `A`: minus the sum of `A^(2(c+1))` and its inverse.


-/
def meridianEigenvalue (A : Rˣ) (c : ℕ) : R :=
  -((A ^ (2 * (c + 1)) : Rˣ) : R) - (((A ^ (2 * (c + 1)))⁻¹ : Rˣ) : R)

end Canon.QuantumRep

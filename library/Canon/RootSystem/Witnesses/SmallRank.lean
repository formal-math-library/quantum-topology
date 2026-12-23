/-
Cartan data of small rank, used as test objects.
-/
import Canon.QuantumGroup.CartanDatum
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.FinCases

/-!
# Cartan data of small rank

Explicit Cartan data used by the tests of the root system files: the types `A₂` and `B₂`, the
decomposable type `A₁ × A₁`, the affine type `A₁⁽¹⁾`, which is not of finite type, and the types
`B₃` and `C₃`, which are dual to each other.  In `B₂` the first simple root is the long one; in
`B₃` the last simple root is the short one, in `C₃` it is the long one.
-/

namespace QuantumGroup

namespace CartanDatum

namespace Witness

/-- The Cartan datum of type `A₂`, the datum of `sl₃`. -/
def typeA2 : CartanDatum (Fin 2) where
  cartan := !![2, -1; -1, 2]
  d := fun _ => 1
  cartan_diag := by decide
  cartan_nonpos := by intro i j; fin_cases i <;> fin_cases j <;> decide
  d_pos := by decide
  symm := by decide

/-- The Cartan datum of type `B₂`: the first simple root is long (`d 0 = 2`), the second is
short (`d 1 = 1`). -/
def typeB2 : CartanDatum (Fin 2) where
  cartan := !![2, -1; -2, 2]
  d := ![2, 1]
  cartan_diag := by decide
  cartan_nonpos := by intro i j; fin_cases i <;> fin_cases j <;> decide
  d_pos := by decide
  symm := by decide

/-- The decomposable Cartan datum of type `A₁ × A₁`. -/
def typeA1A1 : CartanDatum (Fin 2) where
  cartan := !![2, 0; 0, 2]
  d := fun _ => 1
  cartan_diag := by decide
  cartan_nonpos := by intro i j; fin_cases i <;> fin_cases j <;> decide
  d_pos := by decide
  symm := by decide

/-- The Cartan datum of affine type `A₁⁽¹⁾`, which is not of finite type. -/
def typeAffineA1 : CartanDatum (Fin 2) where
  cartan := !![2, -2; -2, 2]
  d := fun _ => 1
  cartan_diag := by decide
  cartan_nonpos := by intro i j; fin_cases i <;> fin_cases j <;> decide
  d_pos := by decide
  symm := by decide

/-- The Cartan datum of type `B₃`, the datum of `so₇`: the first two simple roots are long
(`d = 2`), the third is short (`d = 1`). -/
def typeB3 : CartanDatum (Fin 3) where
  cartan := !![2, -1, 0; -1, 2, -1; 0, -2, 2]
  d := ![2, 2, 1]
  cartan_diag := by decide
  cartan_nonpos := by intro i j; fin_cases i <;> fin_cases j <;> decide
  d_pos := by decide
  symm := by decide

/-- The Cartan datum of type `C₃`, the datum of `sp₆`: the first two simple roots are short
(`d = 1`), the third is long (`d = 2`). -/
def typeC3 : CartanDatum (Fin 3) where
  cartan := !![2, -1, 0; -1, 2, -2; 0, -1, 2]
  d := ![1, 1, 2]
  cartan_diag := by decide
  cartan_nonpos := by intro i j; fin_cases i <;> fin_cases j <;> decide
  d_pos := by decide
  symm := by decide

end Witness

end CartanDatum

end QuantumGroup

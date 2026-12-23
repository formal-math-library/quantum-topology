/-
The exponent of a triangular semisimple Hopf algebra in characteristic zero: statement.
-/
import Canon.Hopf.Quasitriangular
import Canon.RingTheory.HopfAlgebra.SweedlerPower
import Mathlib.Algebra.CharZero.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# The exponent of a triangular semisimple Hopf algebra

* `StandardForms.HopfExponent.exists_sweedlerPower_eq_counit_and_exponent_dvd_finrank`: the
  theorem of Etingof and Gelaki over any field of characteristic zero.
-/

open Coalgebra
open scoped TensorProduct

namespace StandardForms.HopfExponent

/-- Over a field of characteristic zero, a finite-dimensional semisimple Hopf algebra with a
triangular universal R-matrix has a positive Sweedler power map equal to `h ↦ ε h • 1`, and the
least such index, the exponent, divides the dimension.

Catalogue: qt-thm-w-std-exponent-divides-dimension-for-triangular-semisi -/
theorem exists_sweedlerPower_eq_counit_and_exponent_dvd_finrank
    {k H : Type*} [Field k] [CharZero k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    [IsSemisimpleRing H] (R : H ⊗[k] H) (hR : Hopf.IsTriangular k R) :
    (∃ n : ℕ, 1 ≤ n ∧
        ∀ h : H, Hopf.sweedlerPower k H n h = counit (R := k) h • (1 : H)) ∧
      Hopf.exponent k H ∣ Module.finrank k H := sorry

end StandardForms.HopfExponent

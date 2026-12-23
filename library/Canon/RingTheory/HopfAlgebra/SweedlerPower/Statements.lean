/-
Divisibility of the exponent of a semisimple Hopf algebra: statements.
-/
import Canon.Hopf.Quasitriangular
import Canon.RingTheory.HopfAlgebra.SweedlerPower
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# The exponent of a semisimple complex Hopf algebra

* `Hopf.exists_sweedlerPower_eq_counit_and_exponent_dvd_finrank`: the conjecture of Kashina
  that the exponent of a semisimple Hopf algebra is finite and divides its dimension.
* `Hopf.exists_sweedlerPower_eq_counit_and_exponent_dvd_finrank_of_isTriangular`: the same in
  the triangular case, a theorem of Etingof and Gelaki.
* `Hopf.exists_sweedlerPower_eq_counit_and_exponent_dvd_finrank_cube`: their bound by the cube
  of the dimension in the general case.

The base field is `ℂ`, where semisimple implies cosemisimple and involutory, so the exponent is
the least `n > 0` whose Sweedler power map is the unit composed with the counit.
-/

open Coalgebra TensorProduct

namespace Hopf

/-- Kashina's conjecture: for a finite-dimensional semisimple complex Hopf algebra some
positive Sweedler power map is `h ↦ ε h • 1`, and the least such index divides the dimension.

Catalogue: qt-thm-w-kashina-s-exponent-conjecture-for-semisimple-hop
First proved or stated (we believe): Kashina (1999), On the order of the antipode of Hopf algebras in H^H YD. -/
theorem exists_sweedlerPower_eq_counit_and_exponent_dvd_finrank
    {H : Type*} [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H] :
    (∃ n : ℕ, 1 ≤ n ∧ ∀ h : H, sweedlerPower ℂ H n h = counit (R := ℂ) h • (1 : H)) ∧
      exponent ℂ H ∣ Module.finrank ℂ H := sorry

/-- The exponent of a triangular semisimple complex Hopf algebra of finite dimension is finite
and divides the dimension.

Catalogue: qt-thm-w-exponent-divides-dimension-for-triangular-semisi
First proved or stated (we believe): Etingof, Gelaki (1999), On the exponent of finite-dimensional Hopf algebras. -/
theorem exists_sweedlerPower_eq_counit_and_exponent_dvd_finrank_of_isTriangular
    {H : Type*} [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H]
    (R : H ⊗[ℂ] H) (hR : IsTriangular ℂ R) :
    (∃ n : ℕ, 1 ≤ n ∧ ∀ h : H, sweedlerPower ℂ H n h = counit (R := ℂ) h • (1 : H)) ∧
      exponent ℂ H ∣ Module.finrank ℂ H := sorry

/-- The exponent of a semisimple complex Hopf algebra of finite dimension is finite and divides
the cube of the dimension.

Catalogue: qt-thm-w-cube-bound-on-the-exponent-of-a-semisimple-hopf
First proved or stated (we believe): Etingof, Gelaki (1999), On the exponent of finite-dimensional Hopf algebras. -/
theorem exists_sweedlerPower_eq_counit_and_exponent_dvd_finrank_cube
    {H : Type*} [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H] :
    (∃ n : ℕ, 1 ≤ n ∧ ∀ h : H, sweedlerPower ℂ H n h = counit (R := ℂ) h • (1 : H)) ∧
      exponent ℂ H ∣ Module.finrank ℂ H ^ 3 := sorry

end Hopf

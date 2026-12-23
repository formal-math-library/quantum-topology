import Canon.RingTheory.HopfAlgebra.Quasitriangular.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Ring.Int.Field
import Mathlib.RingTheory.Bialgebra.TensorProduct
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

open TensorProduct MonoidAlgebra HopfAlgebra

namespace QuasitriangularWidening.DrinfeldElementAnyR

/-- THE WITNESS. For `R = 2 (g ⊗ 1)` in `ℤ[ℤˣ] ⊗ ℤ[ℤˣ]` (`g = -1`), written out here, the
Drinfeld element is `2 g`; `(ℤ[ℤˣ], R)` is not quasitriangular; and the base ring `ℤ` is not a
field. Both of the sources' standing assumptions fail at this instance.
Catalogue: qt-def-drinfeld-element. -/
theorem drinfeldElement_two_smul_and_not_isQuasitriangular :
    drinfeldElement ((2 : ℤ) • (single (-1 : ℤˣ) (1 : ℤ) ⊗ₜ[ℤ] (1 : MonoidAlgebra ℤ ℤˣ))) =
      (2 : ℤ) • single (-1 : ℤˣ) (1 : ℤ) ∧
    ¬ IsQuasitriangular
      ((2 : ℤ) • (single (-1 : ℤˣ) (1 : ℤ) ⊗ₜ[ℤ] (1 : MonoidAlgebra ℤ ℤˣ))) ∧
    ¬ IsField ℤ := by
  refine ⟨?_, ?_, Int.not_isField⟩
  · simp only [drinfeldElement, TensorProduct.smul_tmul', TensorProduct.comm_tmul,
      TensorProduct.map_tmul, HopfAlgebra.antipode_one, LinearMap.id_apply, LinearMap.mul'_apply,
      one_mul]
  · intro h
    have h2 := h.isUnit.map
      (Bialgebra.counitAlgHom ℤ (MonoidAlgebra ℤ ℤˣ ⊗[ℤ] MonoidAlgebra ℤ ℤˣ))
    rw [map_smul, Bialgebra.counitAlgHom_apply, TensorProduct.counit_tmul, Bialgebra.counit_one,
      MonoidAlgebra.counit_single] at h2
    norm_num [Int.isUnit_iff] at h2

end QuasitriangularWidening.DrinfeldElementAnyR

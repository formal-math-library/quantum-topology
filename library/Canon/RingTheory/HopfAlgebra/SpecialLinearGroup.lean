/-
The Hopf algebra of functions on the special linear group.
-/
import Canon.RingTheory.HopfAlgebra.SpecialLinearGroup.Functions
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The special linear group as an affine group scheme

The coordinate ring `HopfAlgebra.SpecialLinearFunctions k n` of `SL_n` is a commutative Hopf
algebra: the comultiplication is dual to the product of matrices, the counit to the identity and
the antipode to the inverse.
-/

noncomputable section

open Matrix TensorProduct

universe u

namespace HopfAlgebra.SpecialLinearFunctions

variable (k : Type u) [CommRing k] (n : ℕ)

/-- The comultiplication. -/
def comulAlg :
    SpecialLinearFunctions k n →ₐ[k] SpecialLinearFunctions k n ⊗[k] SpecialLinearFunctions k n :=
  lift ((Algebra.TensorProduct.includeLeft : SpecialLinearFunctions k n →ₐ[k]
        SpecialLinearFunctions k n ⊗[k] SpecialLinearFunctions k n).mapMatrix (generic k n) *
      (Algebra.TensorProduct.includeRight : SpecialLinearFunctions k n →ₐ[k]
        SpecialLinearFunctions k n ⊗[k] SpecialLinearFunctions k n).mapMatrix (generic k n))
    (by rw [det_mul, ← AlgHom.map_det, ← AlgHom.map_det, det_generic, map_one, map_one, mul_one])

/-- The comultiplication of an entry. -/
theorem comulAlg_entry (i j : Fin n) :
    comulAlg k n (entry k n i j) = ∑ l, entry k n i l ⊗ₜ[k] entry k n l j := by
  simp [comulAlg, Matrix.mul_apply, generic]

/-- The counit. -/
def counitAlg : SpecialLinearFunctions k n →ₐ[k] k :=
  lift (1 : Matrix (Fin n) (Fin n) k) det_one

/-- The counit of an entry. -/
theorem counitAlg_entry (i j : Fin n) :
    counitAlg k n (entry k n i j) = (1 : Matrix (Fin n) (Fin n) k) i j :=
  lift_entry 1 det_one i j

instance : Bialgebra k (SpecialLinearFunctions k n) :=
  Bialgebra.ofAlgHom (comulAlg k n) (counitAlg k n)
    (algHom_ext fun i j ↦ by
      simp [comulAlg_entry, map_sum, sum_tmul, tmul_sum]
      rw [Finset.sum_comm])
    (algHom_ext fun i j ↦ by
      simp [comulAlg_entry, map_sum, counitAlg_entry, Matrix.one_apply, ite_tmul])
    (algHom_ext fun i j ↦ by
      simp [comulAlg_entry, map_sum, counitAlg_entry, Matrix.one_apply, apply_ite])

/-- The antipode. -/
def antipodeAlg : SpecialLinearFunctions k n →ₐ[k] SpecialLinearFunctions k n :=
  lift (adjugate (generic k n)) (by rw [det_adjugate, det_generic, one_pow])

/-- The antipode of an entry. -/
theorem antipodeAlg_entry (i j : Fin n) :
    antipodeAlg k n (entry k n i j) = adjugate (generic k n) i j :=
  lift_entry _ _ i j

instance : HopfAlgebra k (SpecialLinearFunctions k n) :=
  HopfAlgebra.ofAlgHom (antipodeAlg k n)
    (algHom_ext fun i j ↦ by
      have h := congrFun (congrFun (adjugate_mul (generic k n)) i) j
      rw [det_generic, one_smul, Matrix.mul_apply] at h
      calc _ = ∑ l, (Algebra.TensorProduct.lift (antipodeAlg k n)
            (AlgHom.id k (SpecialLinearFunctions k n)) fun _ _ ↦ Commute.all _ _)
              (entry k n i l ⊗ₜ[k] entry k n l j) := by
            rw [← map_sum, ← comulAlg_entry]; rfl
        _ = ∑ l, adjugate (generic k n) i l * generic k n l j := Finset.sum_congr rfl fun l _ ↦ by
            erw [Algebra.TensorProduct.lift_tmul]
            rw [antipodeAlg_entry]
            rfl
        _ = algebraMap k _ (counitAlg k n (entry k n i j)) := by
            rw [h, counitAlg_entry]
            rcases eq_or_ne i j with rfl | hij
            · simp
            · simp [hij]
        _ = _ := rfl)
    (algHom_ext fun i j ↦ by
      have h := congrFun (congrFun (mul_adjugate (generic k n)) i) j
      rw [det_generic, one_smul, Matrix.mul_apply] at h
      calc _ = ∑ l, (Algebra.TensorProduct.lift (AlgHom.id k (SpecialLinearFunctions k n))
            (antipodeAlg k n) fun _ _ ↦ Commute.all _ _)
              (entry k n i l ⊗ₜ[k] entry k n l j) := by
            rw [← map_sum, ← comulAlg_entry]; rfl
        _ = ∑ l, generic k n i l * adjugate (generic k n) l j := Finset.sum_congr rfl fun l _ ↦ by
            erw [Algebra.TensorProduct.lift_tmul]
            rw [antipodeAlg_entry]
            rfl
        _ = algebraMap k _ (counitAlg k n (entry k n i j)) := by
            rw [h, counitAlg_entry]
            rcases eq_or_ne i j with rfl | hij
            · simp
            · simp [hij]
        _ = _ := rfl)

end HopfAlgebra.SpecialLinearFunctions

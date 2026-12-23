import Canon.RingTheory.HopfAlgebra.SpecialLinearGroup.Functions
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Tests for the coordinate ring of the special linear group

Its points with values in a commutative algebra are the matrices of determinant one, the entries
are the coordinate functions, rows first, and none of them is constant.
-/

noncomputable section

namespace HopfAlgebra.SpecialLinearFunctionsSanity

open Matrix HopfAlgebra

variable {k : Type} [CommRing k] {n : ℕ} {R : Type} [CommRing R] [Algebra k R]

/-- The matrix of the values of a point. -/
def valueMatrix (f : SpecialLinearFunctions k n →ₐ[k] R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ f (SpecialLinearFunctions.entry k n i j)

/-- The values of a point at the entries have determinant one. -/
theorem det_valueMatrix (f : SpecialLinearFunctions k n →ₐ[k] R) : (valueMatrix f).det = 1 := by
  have h := congrArg f (SpecialLinearFunctions.det_generic k n)
  rw [map_one, AlgHom.map_det] at h
  exact h

/-- The points are in bijection with the matrices of determinant one. -/
theorem bijective_valueMatrix :
    Function.Bijective (fun f : SpecialLinearFunctions k n →ₐ[k] R ↦
      (⟨valueMatrix f, det_valueMatrix f⟩ : Matrix.SpecialLinearGroup (Fin n) R)) := by
  refine ⟨fun f g h ↦ SpecialLinearFunctions.algHom_ext fun i j ↦ ?_, fun N ↦ ?_⟩
  · exact congrFun (congrFun (congrArg Subtype.val h) i) j
  · exact ⟨SpecialLinearFunctions.lift N.1 N.2,
      Subtype.ext (Matrix.ext fun i j ↦ SpecialLinearFunctions.lift_entry N.1 N.2 i j)⟩

/-- For `SL₂` the upper right entry is not constant. -/
theorem entry_not_scalar (c : ℚ) :
    SpecialLinearFunctions.entry ℚ 2 0 1 ≠ algebraMap ℚ _ c := by
  intro h
  have h1 := congrArg (SpecialLinearFunctions.lift (k := ℚ) (R := ℚ) !![1, c + 1; 0, 1]
    (by simp [Matrix.det_fin_two])) h
  rw [SpecialLinearFunctions.lift_entry, AlgHom.commutes] at h1
  simp at h1

/-- The entries are the coordinates: rows first. -/
theorem lift_entry_upper :
    (SpecialLinearFunctions.lift (k := ℚ) (R := ℚ) !![1, 5; 0, 1]
      (by simp [Matrix.det_fin_two])) (SpecialLinearFunctions.entry ℚ 2 0 1) = 5 := by
  rw [SpecialLinearFunctions.lift_entry]
  rfl

/-- The one-by-one special linear group is trivial. -/
theorem entry_one : SpecialLinearFunctions.entry ℚ 1 0 0 = 1 := by
  have h := SpecialLinearFunctions.det_generic ℚ 1
  rwa [Matrix.det_fin_one] at h

/-- The only rational point of the one-by-one group takes the entry to one. -/
theorem value_one (f : SpecialLinearFunctions ℚ 1 →ₐ[ℚ] ℚ) :
    f (SpecialLinearFunctions.entry ℚ 1 0 0) = 1 := by
  rw [entry_one, map_one]

/-- For `SL₂` the point of `!![1, 5; 0, 1]` exists: some point has upper right value five, lower
left value zero and lower right value one. -/
theorem exists_upper :
    ∃ f : SpecialLinearFunctions ℚ 2 →ₐ[ℚ] ℚ, f (SpecialLinearFunctions.entry ℚ 2 0 1) = 5 ∧
      f (SpecialLinearFunctions.entry ℚ 2 1 0) = 0 ∧
        f (SpecialLinearFunctions.entry ℚ 2 1 1) = 1 :=
  ⟨SpecialLinearFunctions.lift !![1, 5; 0, 1] (by simp [Matrix.det_fin_two]), by simp, by simp,
    by simp⟩

end HopfAlgebra.SpecialLinearFunctionsSanity

end

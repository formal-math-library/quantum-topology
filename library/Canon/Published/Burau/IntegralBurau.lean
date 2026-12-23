import Canon.Burau.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The integral Burau representation

At `t = -1` the reduced Burau representation of the braid group on `m` strands takes its values in
the integral matrices of determinant one. On three strands this is a homomorphism to `SL(2, ℤ)`.

## Main definitions

* `Published.Burau.integralBurau m`: the integral Burau representation on `m` strands.
-/

open LaurentPolynomial Matrix

namespace Published.Burau

/-- At `t = -1` the reduced Burau matrix of a generator has determinant one. -/
theorem det_map_reducedGeneratorMatrix (m : ℕ) (i : Fin (m - 1)) :
    ((Burau.reducedGeneratorMatrix m i).map (eval₂ (RingHom.id ℤ) (-1))).det = 1 := by
  have h : (Burau.reducedGeneratorMatrix m i).map (eval₂ (RingHom.id ℤ) (-1)) =
      (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℤ).updateCol i fun k =>
        eval₂ (RingHom.id ℤ) (-1) (Burau.reducedGeneratorMatrix m i k i) := by
    ext k l
    rcases eq_or_ne l i with rfl | hl
    · simp
    · rcases eq_or_ne k l with rfl | hk
      · simp [Burau.reducedGeneratorMatrix, hl]
      · simp [Burau.reducedGeneratorMatrix, hl, hk]
  rw [h, ← Matrix.cramer_apply, Matrix.cramer_one]
  simp [Burau.reducedGeneratorMatrix]

/-- At `t = -1` the reduced Burau matrices have determinant one. -/
theorem det_map_reducedBurau (m : ℕ) (g : Braid.BraidGroup m) :
    ((Burau.reducedBurau m g).val.map (eval₂ (RingHom.id ℤ) (-1))).det = 1 := by
  have h : (GeneralLinearGroup.det.comp (GeneralLinearGroup.map (eval₂ (RingHom.id ℤ) (-1)))).comp
      (Burau.reducedBurau m) = 1 := by
    ext i
    simpa [Burau.reducedBurau] using det_map_reducedGeneratorMatrix m i
  exact congrArg Units.val (DFunLike.congr_fun h g)

/-- The *integral Burau representation* of the braid group on `m` strands: the reduced Burau
representation at `t = -1`. On three strands it sends `σ 0` and `σ 1` to the matrices
`!![1, 0; -1, 1]` and `!![1, 1; 0, 1]`.

See more: margalit-winarski-birman-hilden-theory p.8 -/
noncomputable def integralBurau (m : ℕ) :
    Braid.BraidGroup m →* SpecialLinearGroup (Fin (m - 1)) ℤ where
  toFun g := ⟨(Burau.reducedBurau m g).val.map (eval₂ (RingHom.id ℤ) (-1)),
    det_map_reducedBurau m g⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g h := Subtype.ext <|
    (congrArg (fun M => M.val.map (eval₂ (RingHom.id ℤ) (-1)))
      (map_mul (Burau.reducedBurau m) g h)).trans Matrix.map_mul

end Published.Burau

/-
Tests of the Gram matrix of the dihedral angles.
-/
import Canon.Geometry.Hyperbolic.TruncatedTetrahedron.Volume
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Normals
import Canon.Published3.Hyperbolic.DihedralGram

/-!
# Tests of the Gram matrix of the dihedral angles

* Comparison: for a truncated tetrahedron in hyperbolic space its entries are, up to the sign of the
  form, the scalar products of the unit normals of the faces.
* The matrix is symmetric, and for a truncated tetrahedron it has a negative determinant.
* Values: the determinant is `0` for the regular Euclidean tetrahedron and `-16` for the regular
  ideal octahedron, and two opposite acute angles are told from two adjacent ones.
-/

namespace Published3.DihedralGramSanity

open Real UpperHalfSpace Matrix

/-- The Gram matrix is symmetric. -/
theorem isSymm_dihedralGram (α : Fin 6 → ℝ) : (dihedralGram α).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The entries of the matrix of a truncated tetrahedron are the pairings of the normals of its
faces, divided by their lengths. -/
theorem dihedralGram_apply {T : TruncatedTetrahedron} {α : Fin 6 → ℝ} (h : T.HasDihedralAngles α)
    (i j : Fin 4) :
    dihedralGram α i j * (√(-minkowskiPairing (T.normal i) (T.normal i)) *
      √(-minkowskiPairing (T.normal j) (T.normal j))) =
        -minkowskiPairing (T.normal i) (T.normal j) := by
  obtain rfl : T.angles = α := h
  have hi := (T.sqrt_neg_normal_pos i).ne'
  have hj := (T.sqrt_neg_normal_pos j).ne'
  have h : dihedralGram T.angles i j = -minkowskiPairing (T.unitNormal i) (T.unitNormal j) := by
    rw [T.minkowskiPairing_unitNormal]
    fin_cases i <;> fin_cases j <;>
      simp [dihedralGram, TruncatedTetrahedron.gramMatrix, TruncatedTetrahedron.edgeIndex]
  rw [h, TruncatedTetrahedron.unitNormal, TruncatedTetrahedron.unitNormal,
    minkowskiPairing_smul_left, minkowskiPairing_smul_right]
  field_simp

/-- The matrix of a truncated tetrahedron has a negative determinant. -/
theorem det_dihedralGram_neg {T : TruncatedTetrahedron} {α : Fin 6 → ℝ}
    (h : T.HasDihedralAngles α) : (dihedralGram α).det < 0 := by
  have hn : T.normalGram = dihedralGram α := by
    ext i j
    have hi := T.sqrt_neg_normal_pos i
    have hj := T.sqrt_neg_normal_pos j
    rw [← mul_right_cancel_iff_of_pos (mul_pos hi hj), dihedralGram_apply h,
      TruncatedTetrahedron.normalGram, of_apply, TruncatedTetrahedron.unitNormal,
      TruncatedTetrahedron.unitNormal, minkowskiPairing_smul_left, minkowskiPairing_smul_right]
    field_simp
  exact hn ▸ T.det_normalGram_neg

/-- The determinant when all angles are equal. -/
theorem det_dihedralGram_const (t : ℝ) :
    (dihedralGram fun _ => t).det = (1 - 3 * cos t) * (1 + cos t) ^ 3 := by
  simp [dihedralGram, det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- The regular ideal octahedron, whose faces of one kind are tangent. -/
theorem det_dihedralGram_zero : (dihedralGram 0).det = -16 := by
  have h := det_dihedralGram_const 0
  norm_num at h
  exact h

/-- The regular Euclidean tetrahedron, in which the sum of the unit normals is zero. -/
theorem det_dihedralGram_arccos : (dihedralGram fun _ => arccos (1 / 3)).det = 0 := by
  rw [det_dihedralGram_const, cos_arccos (by norm_num) (by norm_num)]
  norm_num

/-- The angles `0` and `3` are those at two opposite edges. -/
theorem det_dihedralGram_opposite (s t : ℝ) :
    (dihedralGram ![s, π / 2, π / 2, t, π / 2, π / 2]).det = sin s ^ 2 * sin t ^ 2 := by
  simp [dihedralGram, det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, sin_sq]
  ring

end Published3.DihedralGramSanity

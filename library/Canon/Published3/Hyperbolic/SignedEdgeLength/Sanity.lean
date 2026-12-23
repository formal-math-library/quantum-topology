import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Edges
import Canon.Published3.Hyperbolic.DihedralGram.Sanity
import Canon.Published3.Hyperbolic.EdgeLength.Sanity
import Canon.Published3.Hyperbolic.SignedEdgeLength

/-!
# Tests for the signed edge lengths of a hyperbolic tetrahedron

For a truncated tetrahedron the signed length is the length of the edge. It changes its sign with
the angle at the edge. A regular tetrahedron with vertices in the hyperbolic space is an example.
-/

namespace Published3.SignedEdgeLengthSanity

open Real UpperHalfSpace

/-- The Gram matrix of the dihedral angles is that of the unit normals. -/
theorem dihedralGram_angles (T : UpperHalfSpace.TruncatedTetrahedron) :
    dihedralGram T.angles = T.normalGram := by
  ext i j
  have hi := T.sqrt_neg_normal_pos i
  have hj := T.sqrt_neg_normal_pos j
  rw [← mul_right_cancel_iff_of_pos (mul_pos hi hj), DihedralGramSanity.dihedralGram_apply rfl,
    TruncatedTetrahedron.normalGram, Matrix.of_apply, TruncatedTetrahedron.unitNormal,
    TruncatedTetrahedron.unitNormal, minkowskiPairing_smul_left, minkowskiPairing_smul_right]
  field_simp

/-- The exponential of the length of an edge of a truncated tetrahedron. -/
theorem exp_edgeLength (T : UpperHalfSpace.TruncatedTetrahedron) (e : Equiv.Perm (Fin 4)) :
    exp (TruncatedTetrahedron.edgeLength T (e 0) (e 1)) =
      ((dihedralGram T.angles).adjugate (e 2) (e 3) +
        √(1 - dihedralGram T.angles (e 0) (e 1) ^ 2) * √(-(dihedralGram T.angles).det)) /
        √((dihedralGram T.angles).adjugate (e 2) (e 2) *
          (dihedralGram T.angles).adjugate (e 3) (e 3)) := by
  have hcosh := TruncatedTetrahedron.cosh_edgeLength_dualVertex T e
  have hG := T.one_sub_normalGram_sq e
  have hA := T.minkowskiPairing_dualVertex_self_neg (e 2)
  have hB := T.minkowskiPairing_dualVertex_self_neg (e 3)
  have hD := neg_pos.2 T.det_normalGram_neg
  rw [dihedralGram_angles, T.adjugate_normalGram, T.adjugate_normalGram, T.adjugate_normalGram, hG]
  set L := TruncatedTetrahedron.edgeLength T (e 0) (e 1) with hL
  set A := minkowskiPairing (T.dualVertex (e 2)) (T.dualVertex (e 2))
  set B := minkowskiPairing (T.dualVertex (e 3)) (T.dualVertex (e 3))
  set C := minkowskiPairing (T.dualVertex (e 2)) (T.dualVertex (e 3))
  set D := -T.normalGram.det
  have hAB : 0 < A * B := mul_pos_of_neg_of_neg hA hB
  have hs := Real.sqrt_pos.2 hAB
  have h1 : √(-A) * √(-B) = √(A * B) := by rw [← Real.sqrt_mul (neg_pos.2 hA).le, neg_mul_neg]
  rw [h1, eq_div_iff hs.ne'] at hcosh
  have h2 : sinh L * √(A * B) = √(C ^ 2 - A * B) := by
    have h := mul_nonneg (sinh_nonneg_iff.2 (TruncatedTetrahedron.edgeLength_nonneg T (e 0) (e 1)))
      hs.le
    rw [← Real.sqrt_sq h, mul_pow, sinh_sq, Real.sq_sqrt hAB.le, sub_mul, one_mul, ← hcosh, mul_pow,
      Real.sq_sqrt hAB.le]
  have h3 : √(D * (C ^ 2 - A * B)) * √D = D * √(C ^ 2 - A * B) := by
    rw [Real.sqrt_mul hD.le, mul_right_comm, Real.mul_self_sqrt hD.le]
  have h4 : √(D * A * (D * B)) = D * √(A * B) := by
    rw [show D * A * (D * B) = D ^ 2 * (A * B) by ring, Real.sqrt_mul (sq_nonneg D),
      Real.sqrt_sq hD.le]
  rw [h3, h4, ← mul_add, mul_div_mul_left _ _ hD.ne', ← h2, ← hcosh, ← add_mul,
    mul_div_cancel_right₀ _ hs.ne', cosh_add_sinh]

/-- **For a truncated tetrahedron the signed length is the length of the edge** in which the two
faces meet that contain both vertices. -/
theorem signedEdgeLength_eq {T : UpperHalfSpace.TruncatedTetrahedron} {α : Fin 6 → ℝ}
    (h : T.HasDihedralAngles α) (k : Fin 6) : signedEdgeLength α k =
      TruncatedTetrahedron.edgeLength T (![0, 0, 1, 2, 1, 0] k) (![1, 2, 2, 3, 3, 3] k) := by
  obtain rfl : T.angles = α := h
  obtain ⟨e, h0, h1, h2, h3⟩ : ∃ e : Equiv.Perm (Fin 4), e 0 = ![0, 0, 1, 2, 1, 0] k ∧
      e 1 = ![1, 2, 2, 3, 3, 3] k ∧ e 2 = ![2, 1, 0, 0, 0, 1] k ∧ e 3 = ![3, 3, 3, 1, 2, 2] k := by
    revert k
    decide
  have hsin : 0 ≤ sin (T.angles k) := by
    fin_cases k <;> exact sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _)
  have hcos : dihedralGram T.angles (e 0) (e 1) = -cos (T.angles k) := by
    rw [h0, h1]
    fin_cases k <;> rfl
  rw [← h0, ← h1, ← log_exp (TruncatedTetrahedron.edgeLength _ _ _), exp_edgeLength, hcos, neg_sq,
    ← abs_sin_eq_sqrt_one_sub_cos_sq, abs_of_nonneg hsin, h2, h3, signedEdgeLength]

/-- **The signed length changes its sign with the angle at the edge.** -/
theorem signedEdgeLength_update_neg {T : UpperHalfSpace.TruncatedTetrahedron} {α : Fin 6 → ℝ}
    (h : T.HasDihedralAngles α) (k : Fin 6) :
    signedEdgeLength (Function.update α k (-α k)) k = -signedEdgeLength α k := by
  obtain rfl : T.angles = α := h
  have hG : dihedralGram (Function.update T.angles k (-T.angles k)) = dihedralGram T.angles := by
    ext i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [dihedralGram, Function.update]
  obtain ⟨e, h0, h2, h3⟩ : ∃ e : Equiv.Perm (Fin 4),
      TruncatedTetrahedron.edgeIndex (e 0) (e 1) = k ∧ e 2 = ![2, 1, 0, 0, 0, 1] k ∧
        e 3 = ![3, 3, 3, 1, 2, 2] k := by
    clear hG
    revert k
    decide
  have hid := TruncatedTetrahedron.adjugate_sq_sub_mul T.angles e
  have hD := neg_pos.2 T.det_normalGram_neg
  have hq := mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg hD (T.minkowskiPairing_dualVertex_self_neg (e 2)))
    (mul_neg_of_pos_of_neg hD (T.minkowskiPairing_dualVertex_self_neg (e 3)))
  rw [← T.adjugate_normalGram, ← T.adjugate_normalGram] at hq
  rw [TruncatedTetrahedron.gramMatrix_angles, h0] at hid
  rw [signedEdgeLength, signedEdgeLength, hG, dihedralGram_angles, ← log_inv, inv_div,
    Function.update_self, sin_neg, ← h2, ← h3]
  have hprod : (T.normalGram.adjugate (e 2) (e 3) + -sin (T.angles k) * √(-T.normalGram.det)) *
      (T.normalGram.adjugate (e 2) (e 3) + sin (T.angles k) * √(-T.normalGram.det)) =
        T.normalGram.adjugate (e 2) (e 2) * T.normalGram.adjugate (e 3) (e 3) := by
    linear_combination hid - sin (T.angles k) ^ 2 * Real.sq_sqrt hD.le
  exact congrArg log ((div_eq_div_iff (Real.sqrt_pos.2 hq).ne'
    (right_ne_zero_of_mul (hprod.trans_ne hq.ne'))).2
      (hprod.trans (Real.mul_self_sqrt hq.le).symm))

/-- The cofactors if all angles are equal. -/
theorem adjugate_const (t : ℝ) (i j : Fin 4) : (dihedralGram fun _ => t).adjugate i j =
    (if i = j then 1 - 2 * cos t else cos t) * (1 + cos t) ^ 2 := by
  fin_cases i <;> fin_cases j <;>
  · simp [dihedralGram, Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_succ_row_zero,
      Fin.sum_univ_succ, Fin.succAbove]
    ring

/-- The regular tetrahedron with the dihedral angle `arccos (2 / 5)`, whose vertices are in the
hyperbolic space, has edges of the length `arcosh 2`. -/
theorem signedEdgeLength_regular (k : Fin 6) :
    signedEdgeLength (fun _ => arccos (2 / 5)) k = arcosh 2 := by
  have hij : (![2, 1, 0, 0, 0, 1] k : Fin 4) ≠ ![3, 3, 3, 1, 2, 2] k := by
    revert k
    decide
  simp only [signedEdgeLength, adjugate_const, if_neg hij, if_true,
    DihedralGramSanity.det_dihedralGram_const, sin_arccos,
    cos_arccos (x := 2 / 5) (by norm_num) (by norm_num)]
  have h1 : √(1 - (2 / 5) ^ 2) * √(-((1 - 3 * (2 / 5)) * (1 + 2 / 5) ^ 3)) = 49 / 125 * √3 := by
    rw [← Real.sqrt_mul (by norm_num), show (1 - (2 / 5) ^ 2 : ℝ) *
      -((1 - 3 * (2 / 5)) * (1 + 2 / 5) ^ 3) = (49 / 125) ^ 2 * 3 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [h1, Real.sqrt_mul_self (by norm_num), arcosh]
  congr 1
  norm_num
  ring

end Published3.SignedEdgeLengthSanity

/-
Tests for `Canon.Published2.HermitianModel`: the model of hyperbolic 3-space by Hermitian matrices.
-/
import Canon.Hyperbolic.UpperHalfSpace
import Canon.Published2.HermitianModel

/-!
# Tests for the Hermitian-matrix model of hyperbolic 3-space

* The matrix of a point is positive definite and of determinant one, and every matrix with these
  two properties is the matrix of exactly one point (`existsUnique_toHermitian_eq`).
* The two maps are inverse to each other; positive multiples of a matrix represent the same point.
* A matrix `g` of `SL(2, ℂ)` acts by `H ↦ g H gᴴ` (`toHermitian_smul`, `ofHermitian_congr`).
* Hyperbolic 3-space is `SL(2, ℂ)/SU(2)`: the matrices `g` and `h` move the point `(0, 1)` to the
  same point exactly when `h⁻¹ g` is unitary, and every point is reached.
* The hyperbolic distance is read off the trace: `2 cosh d(p, q)` is the trace of `H⁻¹ K` for the
  matrices `H` of `p` and `K` of `q`.
* Values: the point `(0, 1)` has the identity matrix, and `(i, 2)` the matrix with rows
  `5/2, i/2` and `-i/2, 1/2`.
-/

namespace Published2.HermitianModel.Sanity

open ComplexConjugate Hyperbolic Matrix
open scoped ComplexOrder MatrixGroups

/-- The point `(0, 1)`. -/
noncomputable def base : UpperHalfSpace := UpperHalfSpace.mk 0 1 one_pos

/-- The matrix of a point is the one by which the library computes with the Poincaré extension. -/
theorem toHermitian_eq_herm (p : UpperHalfSpace) : toHermitian p = HalfSpaceAux.herm p.z p.t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toHermitian, HalfSpaceAux.herm, div_eq_inv_mul]

/-- The matrix of a point has determinant one. -/
theorem det_toHermitian (p : UpperHalfSpace) : (toHermitian p).det = 1 := by
  have : (p.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p.t_pos.ne'
  simp [toHermitian, Matrix.det_fin_two, Complex.normSq_eq_conj_mul_self]
  field_simp
  ring

/-- The matrix of the image of a point under `g` is `g H gᴴ`, for `H` the matrix of the point. -/
theorem toHermitian_smul (g : SL(2, ℂ)) (p : UpperHalfSpace) :
    toHermitian (g • p) = g.1 * toHermitian p * g.1ᴴ := by
  rw [toHermitian_eq_herm, toHermitian_eq_herm]
  exact HalfSpaceAux.herm_mob g p.z p.t_pos

/-- The point `(0, 1)` has the identity matrix. -/
theorem toHermitian_base : toHermitian base = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toHermitian, base]

/-- The matrix of the point `g (0, 1)` is `g gᴴ`. -/
theorem toHermitian_smul_base (g : SL(2, ℂ)) : toHermitian (g • base) = g.1 * g.1ᴴ := by
  rw [toHermitian_smul, toHermitian_base, mul_one]

/-- Different points have different matrices. -/
theorem toHermitian_injective : Function.Injective toHermitian := fun p q h => by
  rw [toHermitian_eq_herm, toHermitian_eq_herm] at h
  obtain ⟨h1, h2⟩ := HalfSpaceAux.herm_inj p.t_pos.ne' q.t_pos.ne' h
  exact UpperHalfSpace.ext h1 h2

/-- Every point is the image of `(0, 1)` under a matrix of `SL(2, ℂ)`. -/
theorem exists_smul_base (p : UpperHalfSpace) : ∃ g : SL(2, ℂ), g • base = p := by
  have hs : ((√p.t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 p.t_pos).ne'
  have hsq : (p.t : ℂ) = ((√p.t : ℝ) : ℂ) * ((√p.t : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt p.t_pos.le]
  obtain ⟨g, hg⟩ : ∃ g : SL(2, ℂ),
      g.1 = !![((√p.t : ℝ) : ℂ), p.z / (√p.t : ℝ); 0, ((√p.t : ℝ) : ℂ)⁻¹] :=
    ⟨⟨_, by simp [Matrix.det_fin_two, hs]⟩, rfl⟩
  refine ⟨g, toHermitian_injective ?_⟩
  rw [toHermitian_smul_base, hg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toHermitian, Matrix.mul_apply, Fin.sum_univ_two, Complex.normSq_eq_conj_mul_self,
      hsq] <;> field_simp
  ring

/-- The matrix of a point is positive definite. -/
theorem posDef_toHermitian (p : UpperHalfSpace) : (toHermitian p).PosDef := by
  obtain ⟨g, rfl⟩ := exists_smul_base p
  rw [toHermitian_smul_base]
  refine Matrix.PosDef.mul_conjTranspose_self _ (Matrix.vecMul_injective_of_isUnit ?_)
  exact (Matrix.isUnit_iff_isUnit_det _).2 (by rw [g.2]; exact isUnit_one)

/-- The point of the matrix of a point is this point. -/
theorem ofHermitian_toHermitian (p : UpperHalfSpace) :
    ofHermitian (toHermitian p) (posDef_toHermitian p) = p := by
  have ht : (p.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p.t_pos.ne'
  refine UpperHalfSpace.ext ?_ ?_
  · simp only [ofHermitian, toHermitian, UpperHalfSpace.mk_z]
    simp
    field_simp
  · simp [ofHermitian, det_toHermitian]
    simp [toHermitian]

/-- A positive definite Hermitian matrix of size two has the entry `|b|² + det H`, divided by the
entry `d`, in its first place. -/
theorem mul_eq_of_posDef {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.PosDef) :
    H 0 0 * H 1 1 = Complex.normSq (H 0 1) + H.det := by
  have h10 : H 1 0 = conj (H 0 1) := (hH.1.apply 1 0).symm
  rw [Matrix.det_fin_two, h10, Complex.mul_conj]
  ring

/-- The matrix of the point of a positive definite Hermitian matrix of determinant one is this
matrix. -/
theorem toHermitian_ofHermitian {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.PosDef) (hdet : H.det = 1) :
    toHermitian (ofHermitian H hH) = H := by
  have h10 : H 1 0 = conj (H 0 1) := (hH.1.apply 1 0).symm
  have hd : ((H 1 1).re : ℂ) = H 1 1 := hH.1.coe_re_apply_self 1
  have hc : conj (H 1 1) = H 1 1 := hH.1.apply 1 1
  have hn : (Complex.normSq (H 1 1) : ℂ) = H 1 1 * H 1 1 := by rw [← Complex.mul_conj, hc]
  have hne : H 1 1 ≠ 0 := hH.diag_pos.ne'
  have hm := mul_eq_of_posDef hH
  rw [hdet] at hm
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toHermitian, ofHermitian, hdet, hd, h10, hn, hc]
  · field_simp
    linear_combination -hm
  · field_simp
  · field_simp

/-- **The Hermitian model.** Every positive definite Hermitian matrix of determinant one is the
matrix of exactly one point. -/
theorem existsUnique_toHermitian_eq {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.PosDef)
    (hdet : H.det = 1) : ∃! p : UpperHalfSpace, toHermitian p = H :=
  ⟨ofHermitian H hH, toHermitian_ofHermitian hH hdet, fun _ hp =>
    toHermitian_injective (hp.trans (toHermitian_ofHermitian hH hdet).symm)⟩

/-- The point of a positive definite Hermitian matrix depends on it only up to positive
multiples. -/
theorem ofHermitian_smul {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.PosDef) {r : ℝ} (hr : 0 < r)
    (hrH : ((r : ℂ) • H).PosDef) : ofHermitian ((r : ℂ) • H) hrH = ofHermitian H hH := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  refine UpperHalfSpace.ext ?_ ?_
  · simp [ofHermitian, mul_div_mul_left _ _ hrc]
  · have h1 : (((r : ℂ) • H).det).re = r ^ 2 * H.det.re := by
      rw [Matrix.det_smul, Fintype.card_fin, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    simp only [ofHermitian, UpperHalfSpace.mk_t]
    rw [h1, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le, Matrix.smul_apply, smul_eq_mul,
      Complex.re_ofReal_mul, mul_div_mul_left _ _ hr.ne']

/-- Every positive definite Hermitian matrix is a positive multiple of the matrix of its point. -/
theorem exists_eq_smul_toHermitian {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.PosDef) :
    ∃ r : ℝ, 0 < r ∧ H = (r : ℂ) • toHermitian (ofHermitian H hH) := by
  obtain ⟨hpos, him⟩ := Complex.pos_iff.1 hH.det_pos
  have hdet : (H.det.re : ℂ) = H.det := Complex.ext (Complex.ofReal_re _) (by simp [← him])
  have hr : 0 < √H.det.re := Real.sqrt_pos.2 hpos
  have hr' : ((√H.det.re : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hK : (((√H.det.re)⁻¹ : ℝ) : ℂ) • H |>.PosDef := hH.smul (by simpa using hr)
  refine ⟨√H.det.re, hr, ?_⟩
  rw [← ofHermitian_smul hH (inv_pos.2 hr) hK, toHermitian_ofHermitian hK, smul_smul]
  · simp [hr']
  · rw [Matrix.det_smul, Fintype.card_fin, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt hpos.le,
      Complex.ofReal_inv, hdet, inv_mul_cancel₀ hH.det_pos.ne']

/-- A matrix `g` of `SL(2, ℂ)` carries the point of `H` to the point of `g H gᴴ`. -/
theorem ofHermitian_congr (g : SL(2, ℂ)) {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.PosDef)
    (hg : (g.1 * H * g.1ᴴ).PosDef) : ofHermitian (g.1 * H * g.1ᴴ) hg = g • ofHermitian H hH := by
  obtain ⟨r, hr, h⟩ := exists_eq_smul_toHermitian hH
  obtain ⟨s, hs, h'⟩ := exists_eq_smul_toHermitian hg
  have h1 : (s : ℂ) • toHermitian (ofHermitian _ hg) =
      (r : ℂ) • toHermitian (g • ofHermitian H hH) := by
    rw [← h', toHermitian_smul, ← Matrix.smul_mul, ← Matrix.mul_smul, ← h]
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_smul, Matrix.det_smul, det_toHermitian, det_toHermitian, mul_one, mul_one,
    Fintype.card_fin] at h2
  have h3 : s = r := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow] at h2
    exact (pow_left_inj₀ hs.le hr.le two_ne_zero).1 (Complex.ofReal_injective h2)
  rw [h3] at h1
  exact toHermitian_injective (smul_right_injective _ (Complex.ofReal_ne_zero.2 hr.ne') h1)

/-- The matrices `g` and `h` move the point `(0, 1)` to the same point exactly when `h⁻¹ g` is
unitary: hyperbolic 3-space is `SL(2, ℂ)/SU(2)`. -/
theorem smul_base_eq_iff (g h : SL(2, ℂ)) :
    g • base = h • base ↔ (h⁻¹ * g).1 ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [← inv_smul_eq_iff, ← mul_smul, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    ← toHermitian_smul_base, ← toHermitian_base, toHermitian_injective.eq_iff]

/-- The trace of `H⁻¹ K`, for the matrices `H` and `K` of two points, is twice the hyperbolic cosine
of their distance. -/
theorem trace_inv_mul (p q : UpperHalfSpace) :
    ((toHermitian p)⁻¹ * toHermitian q).trace = ((2 * Real.cosh (dist p q) : ℝ) : ℂ) := by
  have h1 : (toHermitian p)⁻¹ = (toHermitian p).adjugate := by
    rw [Matrix.inv_def, det_toHermitian, Ring.inverse_one, one_smul]
  have h2 : Real.cosh (dist p q) = _ := HalfSpaceAux.cosh_rawDist p.z q.z p.t_pos q.t_pos
  rw [h1, toHermitian_eq_herm, toHermitian_eq_herm,
    HalfSpaceAux.trace_adjugate_herm p.z q.z p.t_pos q.t_pos, h2]
  have := p.t_pos.ne'
  have := q.t_pos.ne'
  congr 1
  field_simp
  ring

/-- The matrix of the point `(i, 2)`. -/
theorem toHermitian_I_two :
    toHermitian (UpperHalfSpace.mk Complex.I 2 two_pos) =
      !![5 / 2, Complex.I / 2; -Complex.I / 2, 1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toHermitian] <;> ring

end Published2.HermitianModel.Sanity

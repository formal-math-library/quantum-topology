/-
Tests for the hyperboloid model of hyperbolic 3-space.
-/
import Canon.Lemmas.Hyperbolic.IsometryExtension
import Canon.Published2.LorentzModel.Hyperboloid
import Canon.Published3.Hyperbolic.HyperboloidModel

/-!
# Tests for `Canon.Published3.Hyperbolic.HyperboloidModel`

* The map to the hyperboloid keeps distances; the base point, a vertical line and two horizontal
  neighbours have the expected vectors.
* The determinant of the Hermitian matrix of a vector is minus its Minkowski form; the coordinate
  vectors are the identity and the Pauli matrices.  The matrix of a point is the one by which the
  library places the upper half-space in the space of Hermitian matrices.
-/

namespace Published3.HyperboloidModelSanity

open Complex Matrix Hyperboloid HyperboloidModel

/-- Value. The point `(0, 1)` is the base point `(1, 0, 0, 0)` of the hyperboloid. -/
theorem ofHalfSpace_base : (ofHalfSpace (.mk 0 1 one_pos)).1 = ![1, 0, 0, 0] := by
  ext i
  fin_cases i <;> simp [ofHalfSpace]

/-- Value. The vertical line over `0` is the hyperbola in the directions of the first and the last
coordinate, and runs up to the ray of `(1, 0, 0, 1)`. -/
theorem ofHalfSpace_vertical (s : ℝ) :
    (ofHalfSpace (.mk 0 (Real.exp s) (Real.exp_pos s))).1 = ![Real.cosh s, 0, 0, Real.sinh s] := by
  have h : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
  ext i
  fin_cases i
  · simp [ofHalfSpace, Real.cosh_eq, Real.exp_neg]
    field_simp
  · simp [ofHalfSpace]
  · simp [ofHalfSpace]
  · simp [ofHalfSpace, Real.sinh_eq, Real.exp_neg]
    field_simp

/-- Value. The vectors of the points `(1, 1)` and `(i, 1)`. -/
theorem ofHalfSpace_horizontal :
    (ofHalfSpace (.mk 1 1 one_pos)).1 = ![3 / 2, 1, 0, 1 / 2] ∧
      (ofHalfSpace (.mk I 1 one_pos)).1 = ![3 / 2, 0, 1, 1 / 2] := by
  constructor <;> ext i <;> fin_cases i <;> simp [ofHalfSpace] <;> norm_num

/-- Property. The vector of a point is the one by which the library places the upper half-space in
the hyperboloid elsewhere. -/
theorem ofHalfSpace_eq_toHyperboloid (p : Hyperbolic.UpperHalfSpace) :
    (ofHalfSpace p).1 = p.toHyperboloid := by
  ext i
  fin_cases i <;> simp [ofHalfSpace, Hyperbolic.UpperHalfSpace.toHyperboloid, add_comm]

/-- Comparison. The points and the Hermitian matrices are those of `Published2.LorentzModel`. -/
theorem lorentzModel_eq :
    (∀ p, (ofHalfSpace p).1 = Published2.LorentzModel.hyperboloidPoint p) ∧
      hermitian = Published2.LorentzModel.hermitianMatrix := by
  refine ⟨fun p => rfl, LinearEquiv.ext fun x => Subtype.ext ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hermitian, Published2.LorentzModel.hermitianMatrix, Complex.ext_iff]

/-- Property. The distance of the upper half-space is the distance of the hyperboloid. -/
theorem hyperbolicDist_ofHalfSpace (p q : Hyperbolic.UpperHalfSpace) :
    hyperbolicDist (ofHalfSpace p).1 (ofHalfSpace q).1 = dist p q := by
  have h := Hyperbolic.UpperHalfSpace.lorentz_toHyperboloid p q
  rw [Hyperbolic.UpperHalfSpace.lorentz_apply] at h
  rw [hyperbolicDist, ofHalfSpace_eq_toHyperboloid, ofHalfSpace_eq_toHyperboloid, minkowskiForm_four,
    ← add_assoc, ← add_assoc, h, neg_neg, Real.arcosh_cosh dist_nonneg]

/-- Property. The determinant of the Hermitian matrix of a vector is minus its Minkowski form. -/
theorem det_hermitian (x : Fin 4 → ℝ) : (hermitian x).1.det = (-minkowskiForm x x : ℝ) := by
  rw [minkowskiForm_four, det_fin_two]
  simp [hermitian]
  linear_combination (x 2 : ℂ) ^ 2 * I_sq

/-- Value. The matrices of the coordinate vectors: the identity and, up to one sign, the Pauli
matrices. -/
theorem hermitian_basis :
    (hermitian ![1, 0, 0, 0]).1 = 1 ∧ (hermitian ![0, 1, 0, 0]).1 = !![0, 1; 1, 0] ∧
      (hermitian ![0, 0, 1, 0]).1 = !![0, I; -I, 0] ∧
      (hermitian ![0, 0, 0, 1]).1 = !![1, 0; 0, -1] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [hermitian]

/-- Property. The matrix of the point `(z, t)` of the upper half-space is
`t⁻¹ (|z|² + t², z; conj z, 1)`. -/
theorem hermitian_ofHalfSpace (p : Hyperbolic.UpperHalfSpace) :
    (hermitian (ofHalfSpace p).1).1 = Hyperbolic.HalfSpaceAux.herm p.z p.t := by
  have h : p.t ≠ 0 := p.t_pos.ne'
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [hermitian, ofHalfSpace, Hyperbolic.HalfSpaceAux.herm, ← ofReal_add, ← ofReal_div] <;>
    field_simp <;> ring

end Published3.HyperboloidModelSanity

import Canon.Lemmas.Links2.LorentzModel
import Canon.Published2.HermitianModel.Sanity
import Canon.Published2.LorentzModel.Hyperboloid

/-!
# Tests of the hyperboloid model of hyperbolic 3-space
-/

noncomputable section

open Hyperbolic Matrix UpperHalfSpace

open scoped MatrixGroups

namespace Published2.LorentzModelTests

open LorentzModel

/-! ### The points of the hyperboloid -/

/-- The product of two points of the hyperboloid is the hyperbolic cosine of the distance of the
two points of hyperbolic space. -/
theorem form_hyperboloidPoint (p q : Hyperbolic.UpperHalfSpace) :
    MinkowskiSpace.form 4 (hyperboloidPoint p) (hyperboloidPoint q) = Real.cosh (dist p q) := by
  rw [form_eq, hyperboloidPoint_eq, hyperboloidPoint_eq, lorentz_toHyperboloid, neg_neg]

/-- The points of the hyperboloid are exactly the vectors of square one with positive time
coordinate. -/
theorem exists_hyperboloidPoint_eq_iff (x : Fin 4 → ℝ) :
    (∃ p, hyperboloidPoint p = x) ↔ MinkowskiSpace.form 4 x x = 1 ∧ 0 < x 0 := by
  simp only [hyperboloidPoint_eq, form_eq]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨by rw [lorentz_toHyperboloid_self, neg_neg], toHyperboloid_zero_pos p⟩
  · rintro ⟨h, h0⟩
    exact exists_toHyperboloid_eq (by linarith) h0

/-- The point `(0, 1)` is the vector `(1, 0, 0, 0)`. -/
theorem hyperboloidPoint_zero_one : hyperboloidPoint (mk 0 1 one_pos) = ![1, 0, 0, 0] := by
  norm_num [hyperboloidPoint]

/-- The point `(1 + 2i, 2)` is the vector `(5/2, 1/2, 1, 2)`. -/
theorem hyperboloidPoint_value :
    hyperboloidPoint (mk ⟨1, 2⟩ 2 two_pos) = ![5 / 2, 1 / 2, 1, 2] := by
  norm_num [hyperboloidPoint, Complex.normSq_apply]

/-! ### Hermitian matrices -/

/-- The determinant of the Hermitian matrix of a vector is the square of the vector. -/
theorem det_hermitianMatrix (x : Fin 4 → ℝ) :
    (hermitianMatrix x).1.det = (MinkowskiSpace.form 4 x x : ℂ) := by
  rw [form_eq, lorentz_apply, det_fin_two]
  refine Complex.ext ?_ ?_ <;> simp [hermitianMatrix] <;> ring

/-- The Hermitian matrix of a point of the hyperboloid is the matrix of determinant one of the
point of hyperbolic space. -/
theorem hermitianMatrix_hyperboloidPoint (p : Hyperbolic.UpperHalfSpace) :
    (hermitianMatrix (hyperboloidPoint p)).1 = HermitianModel.toHermitian p := by
  have ht := p.t_pos.ne'
  have e₀ : hyperboloidPoint p 0 + hyperboloidPoint p 3 =
      p.t⁻¹ * (Complex.normSq p.z + p.t ^ 2) := by
    simp [hyperboloidPoint]
    field_simp
    ring
  have e₃ : hyperboloidPoint p 0 - hyperboloidPoint p 3 = p.t⁻¹ := by
    simp [hyperboloidPoint]
    field_simp
    ring
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [hermitianMatrix, HermitianModel.toHermitian] using congrArg Complex.ofReal e₀
  · simp [hermitianMatrix, HermitianModel.toHermitian, hyperboloidPoint, Complex.ext_iff,
      ← Complex.ofReal_inv, div_eq_inv_mul]
  · simp [hermitianMatrix, HermitianModel.toHermitian, hyperboloidPoint, Complex.ext_iff,
      ← Complex.ofReal_inv, div_eq_inv_mul]
  · simpa [hermitianMatrix, HermitianModel.toHermitian] using congrArg Complex.ofReal e₃

/-- The Hermitian matrix of a unit vector in the direction of the third coordinate. -/
theorem hermitianMatrix_value :
    (hermitianMatrix ![0, 0, 1, 0]).1 = !![0, Complex.I; -Complex.I, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hermitianMatrix, Complex.ext_iff]

/-! ### The action of complex matrices -/

/-- The identity matrix acts as the identity. -/
theorem hermitianAction_one (H : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) :
    hermitianAction 1 H = H :=
  Subtype.ext (by simp [hermitianAction])

/-- A product of matrices acts as the composite. -/
theorem hermitianAction_mul (g h : Matrix (Fin 2) (Fin 2) ℂ)
    (H : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) :
    hermitianAction (g * h) H = hermitianAction g (hermitianAction h H) :=
  Subtype.ext (by simp [hermitianAction, Matrix.mul_assoc])

/-- The determinant is multiplied by the square of the absolute value of the determinant of the
matrix that acts. -/
theorem det_hermitianAction (g : Matrix (Fin 2) (Fin 2) ℂ)
    (H : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) :
    (hermitianAction g H).1.det = Complex.normSq g.det * H.1.det := by
  change (g * H.1 * gᴴ).det = _
  rw [det_mul, det_mul, det_conjTranspose, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

/-- A matrix of `SL(2, ℂ)` moves the matrices of the points of hyperbolic space by its Möbius
transformation. -/
theorem hermitianAction_hyperboloidPoint (g : SL(2, ℂ)) (p : Hyperbolic.UpperHalfSpace) :
    hermitianAction g.1 (hermitianMatrix (hyperboloidPoint p)) =
      hermitianMatrix (hyperboloidPoint (g • p)) := by
  refine Subtype.ext ?_
  rw [hermitianMatrix_hyperboloidPoint, HermitianModel.Sanity.toHermitian_smul,
    ← hermitianMatrix_hyperboloidPoint]
  rfl

end Published2.LorentzModelTests

end

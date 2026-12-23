/-
Tests for the frames of the sphere.
-/
import Canon.Published2.SphereFrames

/-!
# Tests for the frames of the sphere

The standard basis is a frame of the sphere.  The frames at one point are the matrices with positive
determinant, and those of the circle are the points with a positive multiple of the tangent vector
that runs counterclockwise.  Vectors that are not tangent, that are negatively oriented or that
stand at a point off the sphere do not form a frame.
-/

namespace Published2.SphereFramesSanity

open Module

/-- Example. The standard basis of `ℝⁿ⁺¹` is a frame of the sphere `Sⁿ`. -/
theorem single_mem (n : ℕ) : (fun i => EuclideanSpace.single i (1 : ℝ)) ∈ sphereFrames n := by
  refine ⟨by simp, fun i => by simp [EuclideanSpace.inner_single_left], ?_⟩
  have h : (fun i => EuclideanSpace.single i (1 : ℝ)) =
      ⇑(EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis := funext fun i => by simp
  rw [h, Basis.det_self]
  exact one_pos

/-- Value. Vectors `u₁, …, uₙ` with first coordinate `0` form a frame of `Sⁿ` at the point `e₀` if
and only if the matrix of their other coordinates has positive determinant. -/
theorem cons_mem_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Fin.cons (EuclideanSpace.single 0 1) (fun i => WithLp.toLp 2 (Fin.cons 0 (A i))) ∈
      sphereFrames n ↔ 0 < A.det := by
  let v : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) :=
    Fin.cons (EuclideanSpace.single 0 1) fun i => WithLp.toLp 2 (Fin.cons 0 (A i))
  let b := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  have h1 : (b.toMatrix v).submatrix Fin.succ Fin.succ = A.transpose := by
    ext i j
    simp [Basis.toMatrix_apply, b, v]
  have h : b.det v = A.det := by
    rw [Basis.det_apply, Matrix.det_succ_column_zero, Fin.sum_univ_succ,
      Finset.sum_eq_zero fun i _ => by simp [Basis.toMatrix_apply, b, v], add_zero,
      Fin.succAbove_zero, h1, Matrix.det_transpose]
    simp [Basis.toMatrix_apply, b, v]
  refine ⟨fun hv => h ▸ hv.2.2, fun hA => ⟨by simp, fun i => ?_, h.symm ▸ hA⟩⟩
  simp [EuclideanSpace.inner_single_left]

/-- Example. In space the vectors `e₀, e₁, e₁ + 2 e₂` form a frame of the sphere: the tangent
vectors of a frame need not be orthogonal to each other or of length `1`. -/
theorem not_orthogonal_mem : ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 1, 2]] ∈ sphereFrames 2 := by
  convert (cons_mem_iff !![1, 0; 1, 2]).2 (by simp [Matrix.det_fin_two]) using 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> ext j
  · fin_cases j <;> simp
  · refine Fin.cases ?_ (fun j => ?_) j <;> fin_cases i
    · rfl
    · rfl
    · fin_cases j <;> rfl
    · fin_cases j <;> rfl

/-- Property. The vectors of a frame are linearly independent. -/
theorem linearIndependent {n : ℕ} {v : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))}
    (hv : v ∈ sphereFrames n) : LinearIndependent ℝ v :=
  ((Basis.is_basis_iff_det (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis).2
    (isUnit_iff_ne_zero.2 hv.2.2.ne')).1

/-- The determinant of two vectors of the plane. -/
private theorem det_two (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det v = v 0 0 * v 1 1 - v 1 0 * v 0 1 := by
  rw [Basis.det_apply, Matrix.det_fin_two]
  simp [Basis.toMatrix_apply]

/-- Value. The frames of the circle are the pairs of a point `(a, b)` with `a² + b² = 1` and a
positive multiple of `(-b, a)`. -/
theorem mem_one_iff (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    v ∈ sphereFrames 1 ↔ v 0 0 ^ 2 + v 0 1 ^ 2 = 1 ∧
      ∃ t > 0, v 1 0 = -(t * v 0 1) ∧ v 1 1 = t * v 0 0 := by
  have hn : ‖v 0‖ = 1 ↔ v 0 0 ^ 2 + v 0 1 ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]
    simp
  have hi : inner ℝ (v 0) (v 1) = v 0 0 * v 1 0 + v 0 1 * v 1 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h4 := hn.1 h1
    have h5 := hi.symm.trans (h2 0)
    rw [det_two] at h3
    refine ⟨h4, _, h3, ?_, ?_⟩
    · linear_combination (-(v 1 0)) * h4 + v 0 0 * h5
    · linear_combination (-(v 1 1)) * h4 + v 0 1 * h5
  · rintro ⟨h1, t, ht, h2, h3⟩
    refine ⟨hn.2 h1, fun i => ?_, ?_⟩
    · rw [Subsingleton.elim i 0]
      refine hi.trans ?_
      rw [h2, h3]
      ring
    · rw [det_two, h2, h3]
      nlinarith

/-- Non-example. In the plane the vectors `e₀, -e₁` are no frame of the circle, as they are
negatively oriented. -/
theorem not_mem_of_negative : ![!₂[1, 0], !₂[0, -1]] ∉ sphereFrames 1 := by
  rintro ⟨-, -, h⟩
  rw [det_two] at h
  norm_num at h

/-- Non-example. In the plane the vectors `e₀, e₀ + e₁` are no frame of the circle, as the second is
not tangent. -/
theorem not_mem_of_not_tangent : ![!₂[1, 0], !₂[1, 1]] ∉ sphereFrames 1 := by
  rintro ⟨-, h, -⟩
  have h1 := h 0
  rw [PiLp.inner_apply, Fin.sum_univ_two] at h1
  simp at h1

/-- Non-example. In the plane the vectors `2 e₀, e₁` are no frame of the circle, as the first is no
point of it. -/
theorem not_mem_of_off_sphere : ![!₂[2, 0], !₂[0, 1]] ∉ sphereFrames 1 := by
  rintro ⟨h, -, -⟩
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two] at h
  norm_num at h

end Published2.SphereFramesSanity

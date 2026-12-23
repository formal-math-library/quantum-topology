import Canon.Knot.AlgebraicConcordance
import Canon.Published2.AlgebraicConcordance.Admissible
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Tests for admissible forms

* For the matrix `A` of a form they are given by `det ((A - Aᵀ) * (A + Aᵀ)) ≠ 0`.
* An integral matrix `A` is admissible over `ℚ` if `A - Aᵀ` or `A + Aᵀ` is unimodular, and so are
  the abstract Seifert forms.
* A nonsingular matrix `A` is admissible exactly when the isometry `-A⁻¹ Aᵀ` of its symmetric part
  has neither of the eigenvalues `1` and `-1`.
* The forms of the trefoil and of the figure eight knot are admissible.  Forms over `ℚ` with a
  singular symmetric part or a singular skew part are not.
-/

namespace Published2.AlgebraicConcordance.AdmissibleSanity

open Module Matrix TensorProduct

/-- A form is nonsingular exactly when its Gram determinant is not zero. -/
theorem isPerfPair_iff {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype ι]
    [DecidableEq ι] (b : Basis ι F V) (B : LinearMap.BilinForm F V) :
    B.IsPerfPair ↔ (LinearMap.BilinForm.toMatrix b B).det ≠ 0 := by
  have h : LinearMap.toMatrix b b.dualBasis B = (LinearMap.BilinForm.toMatrix b B)ᵀ := by
    ext i j
    simp [LinearMap.toMatrix_apply]
  have := Module.Finite.of_basis b
  rw [← det_transpose, ← h, ← isUnit_iff_ne_zero]
  refine ⟨fun hB => ?_, fun hB => ?_⟩
  · exact LinearEquiv.isUnit_det B.toPerfPair b b.dualBasis
  · exact LinearMap.IsPerfPair.of_bijective B (LinearEquiv.ofIsUnitDet hB).bijective

/-- **Matrices.** A form with the matrix `A` is admissible exactly when `(A - Aᵀ) (A + Aᵀ)` is
nonsingular. -/
theorem isAdmissible_iff {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype ι]
    [DecidableEq ι] (b : Basis ι F V) (B : LinearMap.BilinForm F V) {A : Matrix ι ι F}
    (hA : LinearMap.BilinForm.toMatrix b B = A) :
    IsAdmissible B ↔ ((A - Aᵀ) * (A + Aᵀ)).det ≠ 0 := by
  have h1 : LinearMap.BilinForm.toMatrix b (B - B.flip) = A - Aᵀ := by
    ext i j
    simp [← hA, LinearMap.BilinForm.toMatrix_apply]
  have h2 : LinearMap.BilinForm.toMatrix b (B + B.flip) = A + Aᵀ := by
    ext i j
    simp [← hA, LinearMap.BilinForm.toMatrix_apply]
  rw [IsAdmissible, isPerfPair_iff b, isPerfPair_iff b, h1, h2, det_mul, mul_ne_zero_iff]

/-- The form of a matrix. -/
theorem isAdmissible_toBilin'_iff {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι F) : IsAdmissible A.toBilin' ↔ ((A - Aᵀ) * (A + Aᵀ)).det ≠ 0 :=
  isAdmissible_iff (Pi.basisFun F ι) _ (by ext i j; simp [LinearMap.BilinForm.toMatrix_apply])

/-- **Both signs.** An integral matrix `A` for which `A - Aᵀ` or `A + Aᵀ` is unimodular is
admissible over the rational numbers. -/
theorem isAdmissible_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
    (hA : IsUnit (A - Aᵀ).det ∨ IsUnit (A + Aᵀ).det) :
    IsAdmissible (A.map (Int.castRingHom ℚ)).toBilin' := by
  -- the two determinants agree modulo two
  have h2 : ((A - Aᵀ).det : ZMod 2) = (A + Aᵀ).det := by
    have e : (Int.castRingHom (ZMod 2)).mapMatrix (A - Aᵀ) =
        (Int.castRingHom (ZMod 2)).mapMatrix (A + Aᵀ) := by
      ext i j
      simp [CharTwo.sub_eq_add]
    have := congrArg det e
    rwa [← RingHom.map_det, ← RingHom.map_det] at this
  have h0 (d e : ℤ) (hd : IsUnit d) (h : (d : ZMod 2) = e) : d * e ≠ 0 := by
    refine mul_ne_zero hd.ne_zero fun h0 => ?_
    rw [h0, Int.cast_zero] at h
    exact (hd.map (Int.castRingHom (ZMod 2))).ne_zero h
  have h3 : (A - Aᵀ).det * (A + Aᵀ).det ≠ 0 := by
    rcases hA with hA | hA
    · exact h0 _ _ hA h2
    · rw [mul_comm]
      exact h0 _ _ hA h2.symm
  rw [isAdmissible_toBilin'_iff]
  have h4 : (A.map (Int.castRingHom ℚ) - (A.map (Int.castRingHom ℚ))ᵀ) *
      (A.map (Int.castRingHom ℚ) + (A.map (Int.castRingHom ℚ))ᵀ) =
      (Int.castRingHom ℚ).mapMatrix ((A - Aᵀ) * (A + Aᵀ)) := by
    rw [map_mul, map_sub, map_add]
    rfl
  rw [h4, ← RingHom.map_det, det_mul]
  exact Int.cast_ne_zero.2 h3

/-- **Seifert forms.** The rational form of an abstract Seifert form is admissible. -/
theorem isAdmissible_of_isSeifertForm {M : Type*} [AddCommGroup M] (V : LinearMap.BilinForm ℤ M)
    (hV : V.IsSeifertForm) : IsAdmissible (V.baseChange ℚ) := by
  obtain ⟨n, b, h⟩ := hV
  have h1 := (isAdmissible_toBilin'_iff _).1 (isAdmissible_of_isUnit
    (LinearMap.BilinForm.toMatrix b V) (.inl (by
      convert h using 2
      ext i j
      simp [LinearMap.BilinForm.toMatrix_apply])))
  refine (isAdmissible_iff (Algebra.TensorProduct.basis ℚ b) _ ?_).2 h1
  ext i j
  simp [LinearMap.BilinForm.toMatrix_apply]

/-- **Isometric structures.** For a nonsingular matrix `A` the matrix `T = -A⁻¹ Aᵀ` is an isometry
of the symmetric part of `A`.  The form is admissible exactly when neither `1` nor `-1` is a root of
the characteristic polynomial of `T`. -/
theorem isAdmissible_iff_charpoly {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    {A T : Matrix ι ι F} (hA : A.det ≠ 0) (hT : T = -(A⁻¹ * Aᵀ)) :
    Tᵀ * (A + Aᵀ) * T = A + Aᵀ ∧
      (IsAdmissible A.toBilin' ↔ T.charpoly.eval 1 * T.charpoly.eval (-1) ≠ 0) := by
  have h0 : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  have hAT : A * T = -Aᵀ := by rw [hT, mul_neg, mul_nonsing_inv_cancel_left _ _ h0]
  have hTA : Tᵀ * Aᵀ = -A := by
    rw [← transpose_mul, hAT, transpose_neg, transpose_transpose]
  constructor
  · rw [mul_add, add_mul, Matrix.mul_assoc, hAT, hTA, mul_neg, hTA, neg_neg, neg_mul, hAT, neg_neg]
  · have h1 : A * (scalar ι (1 : F) - T) = A + Aᵀ := by
      rw [mul_sub, hAT, map_one, mul_one, sub_neg_eq_add]
    have h2 : A * (scalar ι (-1 : F) - T) = -(A - Aᵀ) := by
      rw [mul_sub, hAT, map_neg, map_one, mul_neg, mul_one]
      abel
    have h3 := congrArg det h1
    have h4 := congrArg det h2
    rw [det_mul, ← eval_charpoly] at h3 h4
    rw [det_neg] at h4
    have h5 : (-1 : F) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
    have h6 : T.charpoly.eval (-1) ≠ 0 ↔ (A - Aᵀ).det ≠ 0 := by
      rw [← mul_ne_zero_iff_left hA, h4, mul_ne_zero_iff_left h5]
    rw [isAdmissible_toBilin'_iff, det_mul, ← h3, mul_ne_zero_iff, mul_ne_zero_iff,
      mul_ne_zero_iff, h6]
    tauto

/-- **The trefoil** and **the figure eight knot.** -/
theorem isAdmissible_trefoil :
    IsAdmissible (!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℚ).toBilin' ∧
      IsAdmissible (!![-1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ).toBilin' := by
  constructor <;>
  · simp [isAdmissible_toBilin'_iff, det_fin_two]
    norm_num

/-- **A singular symmetric part.** This form over `ℚ` is not admissible, although the form and its
skew part are nonsingular. -/
theorem not_isAdmissible_of_symm :
    ¬IsAdmissible (!![1, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℚ).toBilin' := by
  simp [isAdmissible_toBilin'_iff, det_fin_two]

/-- **A singular skew part.** Symmetric forms are not admissible. -/
theorem not_isAdmissible_of_skew :
    ¬IsAdmissible (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ).toBilin' := by
  simp [isAdmissible_toBilin'_iff, det_fin_two]

end Published2.AlgebraicConcordance.AdmissibleSanity

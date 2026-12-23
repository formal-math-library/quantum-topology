/-
Tests for the isotropy representation of hyperbolic 3-space.
-/
import Canon.Published2.Isotropy

/-!
# Tests for the isotropy representation

The representation is conjugation of traceless Hermitian matrices.  Its values are rotations, and
two matrices give the same rotation exactly when they agree up to sign.
-/

noncomputable section

namespace Published2.IsotropySanity

open Hyperbolic Isotropy Matrix UpperHalfSpace
open scoped MatrixGroups

/-- Value. The tangent vector `(ζ, τ)` is the Hermitian matrix with rows `τ, ζ` and `conj ζ, -τ`,
and a matrix `U` sends the Hermitian matrix `X` to `U X Uᴴ`. -/
theorem isotropy_eq (U : specialUnitaryGroup (Fin 2) ℂ) (v : ℂ × ℝ) :
    !![((isotropy U v).2 : ℂ), (isotropy U v).1; (starRingEnd ℂ) (isotropy U v).1,
      -(isotropy U v).2] =
      (U : Matrix (Fin 2) (Fin 2) ℂ) * !![(v.2 : ℂ), v.1; (starRingEnd ℂ) v.1, -v.2] *
        (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ :=
  tangentMatrix_fderiv U v

/-- Property. The matrices of `SU(2)` are those whose isometry fixes the point `(0, 1)`. -/
theorem moebius_eq_iff (A : SL(2, ℂ)) :
    moebius A (UpperHalfSpace.mk 0 1 one_pos) = UpperHalfSpace.mk 0 1 one_pos ↔
      (A : Matrix (Fin 2) (Fin 2) ℂ) ∈ specialUnitaryGroup (Fin 2) ℂ := by
  refine ⟨fun h => ?_, fun h => moebius_toSL ⟨A, h⟩⟩
  have h1 := HalfSpaceAux.herm_mob A 0 one_pos
  have h2 : HalfSpaceAux.herm 0 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [HalfSpaceAux.herm]
  have h3 : HalfSpaceAux.herm (moebius A basePoint).z (moebius A basePoint).t =
      (A : Matrix (Fin 2) (Fin 2) ℂ) * HalfSpaceAux.herm 0 1 * (A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := h1
  have h4 : moebius A basePoint = basePoint := h
  rw [h4] at h3
  have h5 : HalfSpaceAux.herm 0 1 =
      (A : Matrix (Fin 2) (Fin 2) ℂ) * HalfSpaceAux.herm 0 1 * (A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := h3
  rw [h2, mul_one] at h5
  exact mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 h5.symm, A.2⟩

/-- Property. The values are rotations: they preserve lengths and the orientation. -/
theorem isotropy_rotation (U : specialUnitaryGroup (Fin 2) ℂ) :
    (∀ v, Complex.normSq (isotropy U v).1 + (isotropy U v).2 ^ 2 = Complex.normSq v.1 + v.2 ^ 2) ∧
      0 < (isotropy U).det := by
  refine ⟨fun v => ?_, det_fderiv_moebius_pos (toSL U) basePoint⟩
  have h := normSq_fderiv_coordinateMap (moebius (toSL U)) basePoint v
  rw [moebius_toSL, basePoint_t, one_pow, mul_one, mul_one] at h
  exact h

/-- Property. Two matrices give the same rotation exactly when they agree up to sign. -/
theorem isotropy_eq_iff (U V : specialUnitaryGroup (Fin 2) ℂ) :
    isotropy U = isotropy V ↔
      (U : Matrix (Fin 2) (Fin 2) ℂ) = V ∨ (U : Matrix (Fin 2) (Fin 2) ℂ) = -V := by
  constructor
  · intro h
    exact (eq_or_eq_neg_of_fderiv_moebius_eq ((moebius_toSL U).trans (moebius_toSL V).symm) h).imp
      (congrArg fun A : SL(2, ℂ) => (A : Matrix (Fin 2) (Fin 2) ℂ))
      (congrArg fun A : SL(2, ℂ) => (A : Matrix (Fin 2) (Fin 2) ℂ))
  · rintro (h | h)
    · rw [Subtype.ext h]
    · refine ContinuousLinearMap.ext fun v => ?_
      have h1 := (isotropy_eq U v).trans ((by rw [h, conjTranspose_neg, neg_mul, neg_mul_neg]) :
        _ = (V : Matrix (Fin 2) (Fin 2) ℂ) * !![(v.2 : ℂ), v.1; (starRingEnd ℂ) v.1, -v.2] *
          (V : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)
      have h2 := h1.trans (isotropy_eq V v).symm
      exact Prod.ext (congrFun (congrFun h2 0) 1)
        (Complex.ofReal_injective (congrFun (congrFun h2 0) 0))

/-- Example. A diagonal matrix turns the horizontal plane by twice the angle of its entry. -/
theorem isotropy_diagonal (a : ℂ)
    (h : !![a, 0; 0, (starRingEnd ℂ) a] ∈ specialUnitaryGroup (Fin 2) ℂ)
    (v : ℂ × ℝ) : isotropy ⟨_, h⟩ v = (a ^ 2 * v.1, v.2) := by
  have h1 := isotropy_eq ⟨_, h⟩ v
  have h2 : a * (starRingEnd ℂ) a = 1 := by
    simpa [det_fin_two] using (mem_specialUnitaryGroup_iff.1 h).2
  refine Prod.ext ((congrFun (congrFun h1 0) 1).trans ?_)
    (Complex.ofReal_injective ((congrFun (congrFun h1 0) 0).trans ?_))
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (v.2 : ℂ) * h2

end Published2.IsotropySanity

end

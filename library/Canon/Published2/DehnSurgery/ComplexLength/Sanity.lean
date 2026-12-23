/-
Tests of the complex length of a matrix in triangular form.
-/
import Canon.Published2.ComplexLength
import Canon.Published2.DehnSurgery.ComplexLength
import Canon.Published2.FigureEightGroup

/-!
# The complex length of a matrix in triangular form: tests

* Values for an upper triangular matrix (`complexLength_one`) and for the half turn
  (`complexLength_halfTurn`).
* A matrix and its negative have the same complex length (`complexLength_neg`).
* At a cusp the complex length is zero; for the holonomy of the figure-eight knot, where the
  longitude has the trace `-2`, both complex lengths are zero (`complexLength_figureEight`).
* The complex length is that of the isometry of hyperbolic 3-space along its axis
  (`smul_smul_eq_smul_axial`, `isComplexLength_complexLength`).
* It is invariant under conjugation and depends on the eigenvector alone (`complexLength_conj`,
  `complexLength_mul`).
-/

namespace Published2.DehnSurgery.ComplexLengthTests

open Hyperbolic
open scoped MatrixGroups OnePoint

/-- The complex length of an upper triangular matrix with the diagonal entry `exp (u / 2)`. -/
theorem complexLength_one {A : SL(2, ℂ)} {u : ℂ} (hA : A 0 0 = Complex.exp (u / 2))
    (h1 : -Real.pi < u.im) (h2 : u.im ≤ Real.pi) : complexLength 1 A = u := by
  rw [complexLength, inv_one, one_mul, mul_one, hA, ← Complex.exp_nat_mul, Nat.cast_ofNat,
    mul_div_cancel₀ _ two_ne_zero, Complex.log_exp h1 h2]

/-- The matrix of the half turn about the vertical geodesic. -/
noncomputable def halfTurn : SL(2, ℂ) :=
  ⟨!![Complex.I, 0; 0, -Complex.I], by rw [Matrix.det_fin_two_of]; simp⟩

/-- The half turn has the complex length `π i`. -/
theorem complexLength_halfTurn : complexLength 1 halfTurn = Real.pi * Complex.I := by
  have h : (1⁻¹ * halfTurn * 1 : SL(2, ℂ)) 0 0 = Complex.I := by
    rw [inv_one, one_mul, mul_one]
    rfl
  rw [complexLength, h, Complex.I_sq, Complex.log_neg_one]

/-- The matrices `A` and `-A`, which act in the same way, have the same complex length. -/
theorem complexLength_neg (g A : SL(2, ℂ)) : complexLength g (-A) = complexLength g A := by
  have h : (g⁻¹ * -A * g : SL(2, ℂ)) 0 0 = -(g⁻¹ * A * g) 0 0 := by
    rw [mul_neg, neg_mul, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
  rw [complexLength, complexLength, h, neg_sq]

section FigureEight

/-- The number `e^{iπ/3}`, the shape of the ideal tetrahedra of the figure-eight knot complement. -/
noncomputable def shape : ℂ := ⟨1 / 2, √3 / 2⟩

theorem shape_sq : shape ^ 2 = shape - 1 := by
  have h : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [shape, pow_two] <;> nlinarith

/-- The parabolic matrix of the first generator. -/
noncomputable def matA : SL(2, ℂ) := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The parabolic matrix of the second generator. -/
noncomputable def matB : SL(2, ℂ) := ⟨!![1, 0; shape, 1], by simp [Matrix.det_fin_two]⟩

theorem coe_matA : (matA : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 1; 0, 1] := rfl

theorem coe_matB : (matB : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; shape, 1] := rfl

theorem coe_matA_inv : ((matA⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = !![1, -1; 0, 1] := by
  rw [Matrix.SpecialLinearGroup.coe_inv, coe_matA, Matrix.adjugate_fin_two]
  simp

theorem coe_matB_inv :
    ((matB⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; -shape, 1] := by
  rw [Matrix.SpecialLinearGroup.coe_inv, coe_matB, Matrix.adjugate_fin_two]
  simp

/-- The holonomy of the complete hyperbolic structure on the figure-eight knot complement, lifted to
matrices. -/
noncomputable def holonomy : FigureEightGroup →* SL(2, ℂ) :=
  PresentedGroup.toGroup (f := ![matA, matB]) (by
    rintro _ rfl
    simp only [FigureEightGroup.relator, map_mul, map_inv, FreeGroup.lift_apply_of,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_inv_eq_one]
    have h := shape_sq
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul, coe_matA, coe_matB, coe_matA_inv, coe_matB_inv,
      Matrix.mul_fin_two]
    congr! 3 <;> grind)

/-- The holonomies of the meridian and of the longitude are upper triangular, with the diagonal
entries `1` and `-1`. -/
theorem holonomy_cusp : holonomy FigureEightGroup.a 0 0 = 1 ∧ holonomy FigureEightGroup.a 1 0 = 0 ∧
    holonomy FigureEightGroup.longitude 0 0 = -1 ∧
    holonomy FigureEightGroup.longitude 1 0 = 0 := by
  have h := shape_sq
  have ha : holonomy FigureEightGroup.a = matA := PresentedGroup.toGroup.of _
  have hb : holonomy FigureEightGroup.b = matB := PresentedGroup.toGroup.of _
  simp only [FigureEightGroup.longitude, map_mul, map_inv, ha, hb, pow_two,
    Matrix.SpecialLinearGroup.coe_mul, coe_matA, coe_matB, coe_matA_inv, coe_matB_inv,
    Matrix.mul_fin_two]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> grind

/-- The end of the figure-eight knot complement is a cusp: the meridian and the longitude have the
complex length zero, though the matrix of the longitude has the diagonal entries `-1`. -/
theorem complexLength_figureEight : complexLength 1 (holonomy FigureEightGroup.a) = 0 ∧
    complexLength 1 (holonomy FigureEightGroup.longitude) = 0 := by
  rw [complexLength, complexLength, inv_one, one_mul, mul_one, one_mul, mul_one, holonomy_cusp.1,
    holonomy_cusp.2.2.1]
  simp

end FigureEight

/-- A diagonal matrix acts along the vertical geodesic by the logarithm of the square of its entry. -/
theorem smul_eq_axial {D : SL(2, ℂ)} (h1 : D 0 1 = 0) (h2 : D 1 0 = 0) (p : UpperHalfSpace) :
    D • p = UpperHalfSpace.axial (Complex.log (D 0 0 ^ 2)) p := by
  have h3 := D.det_coe
  rw [Matrix.det_fin_two, h1, zero_mul, sub_zero] at h3
  have h4 : D 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one h3
  have h5 : Complex.exp (Complex.log (D 0 0 ^ 2)) = D 0 0 ^ 2 := Complex.exp_log (pow_ne_zero 2 h4)
  have h6 : D 1 1 = (D 0 0)⁻¹ := eq_inv_of_mul_eq_one_right h3
  refine UpperHalfSpace.ext ?_ ?_
  · change (poincareExtension D p).z = Complex.exp (Complex.log (D 0 0 ^ 2)) * p.z
    have h7 : (starRingEnd ℂ) (D 0 0) ≠ 0 := (map_ne_zero _).2 h4
    rw [h5]
    simp [poincareExtension, h1, h2, h6, Complex.normSq_eq_conj_mul_self]
    field_simp
  · change (poincareExtension D p).t = Real.exp (Complex.log (D 0 0 ^ 2)).re * p.t
    rw [← Complex.norm_exp, h5]
    simp [poincareExtension, h2, h6, Complex.normSq_eq_norm_sq, mul_comm]

/-- If `g` carries the vertical geodesic to the axis of `A`, then `A` acts along the axis by its
complex length. -/
theorem smul_smul_eq_smul_axial {g A : SL(2, ℂ)} (h1 : (g⁻¹ * A * g) 0 1 = 0)
    (h2 : (g⁻¹ * A * g) 1 0 = 0) (p : UpperHalfSpace) :
    A • g • p = g • UpperHalfSpace.axial (complexLength g A) p := by
  rw [complexLength, ← smul_eq_axial h1 h2, smul_smul, smul_smul, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel, one_mul]

/-- The complex length of the matrix `A` is the complex length of the isometry of `A` along the
geodesic that `g` carries the vertical one to. -/
theorem isComplexLength_complexLength {g A : SL(2, ℂ)} (h1 : (g⁻¹ * A * g) 0 1 = 0)
    (h2 : (g⁻¹ * A * g) 1 0 = 0) : ComplexLength.IsComplexLength (moebius A)
      (moebiusAtInfinity g (0 : ℂ)) (moebiusAtInfinity g ∞) (complexLength g A) :=
  ⟨g, rfl, rfl, smul_smul_eq_smul_axial h1 h2⟩

/-- The complex length is invariant under conjugation. -/
theorem complexLength_conj (g h A : SL(2, ℂ)) :
    complexLength (h * g) (h * A * h⁻¹) = complexLength g A := by
  have h1 : (h * g)⁻¹ * (h * A * h⁻¹) * (h * g) = g⁻¹ * A * g := by group
  rw [complexLength, complexLength, h1]

/-- The complex length depends only on the eigenvector to which `g` carries `(1, 0)`. -/
theorem complexLength_mul {g h A : SL(2, ℂ)} (hA : (g⁻¹ * A * g) 1 0 = 0) (hh : h 1 0 = 0) :
    complexLength (g * h) A = complexLength g A := by
  have h1 : (g * h)⁻¹ * A * (g * h) = h⁻¹ * (g⁻¹ * A * g) * h := by group
  have h2 := h.det_coe
  rw [Matrix.det_fin_two, hh, mul_zero, sub_zero] at h2
  have h3 : ∀ D : SL(2, ℂ), D 1 0 = 0 → (h⁻¹ * D * h) 0 0 = D 0 0 := fun D hD => by
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.adjugate_fin_two,
      hD, hh]
    linear_combination D 0 0 * h2
  rw [complexLength, complexLength, h1, h3 _ hA]

end Published2.DehnSurgery.ComplexLengthTests

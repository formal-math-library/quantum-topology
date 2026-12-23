import Canon.Other.Proofs.Lemmas.Skein.PretzelTwoThree.LatticeValues
import Mathlib.Tactic.LinearCombination

/-!
# The base rows of the band relation

At the parameters `-1` and `0` the band relation beside `1`, `z ^ 3 - c₃ * z` and `z ^ 4 - c₄`,
multiplied by a power of `A`, is a combination of the meridian relations and of explicit columns.
All values are multiplied by powers of `A` high enough that no inverse occurs.

## Main results

* `Canon.PretzelTwoThree.bandRelation_row_zero_negOne` and the five other rows.
-/

noncomputable section

open Polynomial

namespace Canon.PretzelTwoThree

variable {R : Type*} [CommRing R] {A : Rˣ} {x₀ : R}

/-- The scalar `A` as a polynomial in the two variables. -/
private abbrev α (A : Rˣ) : R[X][X] := C (C (A : R))

/-- The scalar `x₀` as a polynomial in the two variables. -/
private abbrev ξ (x₀ : R) : R[X][X] := C (C x₀)

/-- The inner variable. -/
private abbrev η : R[X][X] := C X

private theorem a_mul_inv : α A * C (C (↑A⁻¹ : R)) = 1 := by simp [← map_mul]

private theorem stepY (i j : ℤ) : α A * (η * graphValue A x₀ i j) = graphValue A x₀ (i + 1) j +
    α A ^ 2 * graphValue A x₀ (i - 1) j := by
  linear_combination α A * graphValue_succ (A := A) (x := x₀) i j +
    graphValue A x₀ (i + 1) j * a_mul_inv (A := A)

private theorem stepZ (i j : ℤ) : α A * (X * graphValue A x₀ i j) = graphValue A x₀ i (j + 1) +
    α A ^ 2 * graphValue A x₀ i (j - 1) := by
  linear_combination α A * graphValue_succ_right (A := A) (x := x₀) i j +
    graphValue A x₀ i (j + 1) * a_mul_inv (A := A)

private theorem stepBeside (v : ℤ × ℤ) (f : R[X][X]) :
    α A * graphBeside A x₀ v (X * f) = α A ^ 2 * graphBeside A x₀ (v + (0, 1)) f +
    graphBeside A x₀ (v + (0, -1)) f := by
  rw [graphBeside_X_mul_right, Algebra.smul_def, Algebra.smul_def]
  simp only [Polynomial.algebraMap_apply, Polynomial.algebraMap_eq]
  linear_combination graphBeside A x₀ (v + (0, -1)) f * a_mul_inv (A := A)

private theorem graphValue_one_zero :
    graphValue A x₀ 1 0 =
      -α A ^ 3 * η := by
  simp [graphValue, latticeSeq_zero, latticeSeq_one, map_mul]

private theorem graphValue_zero_zero :
    α A ^ 2 * graphValue A x₀ 0 0 =
      (-α A ^ 4 - 1) := by
  simp only [graphValue, latticeSeq_zero, loopValue, map_sub, map_neg, map_pow, map_mul]
  linear_combination (-(α A * C (C (↑A⁻¹ : R)) + 1)) * a_mul_inv (A := A)

private theorem graphValue_negOne_zero :
    α A ^ 4 * graphValue A x₀ (-1) 0 =
      -α A * η := by
  have h := stepY (A := A) (x₀ := x₀) 0 0
  norm_num at h
  linear_combination (-α A ^ 2) * h + (α A * η) * graphValue_zero_zero (A := A) (x₀ := x₀) -
    (α A ^ 2) * graphValue_one_zero (A := A) (x₀ := x₀)

private theorem graphValue_negTwo_zero :
    α A ^ 6 * graphValue A x₀ (-2) 0 =
      (α A ^ 6 + α A ^ 2) - α A ^ 2 * η ^ 2 := by
  have h := stepY (A := A) (x₀ := x₀) (-1) 0
  norm_num at h
  linear_combination (-α A ^ 4) * h + (α A * η) * graphValue_negOne_zero (A := A) (x₀ := x₀) -
    (α A ^ 2) * graphValue_zero_zero (A := A) (x₀ := x₀)

private theorem graphValue_negThree_zero :
    α A ^ 8 * graphValue A x₀ (-3) 0 =
      (α A ^ 7 + 2 * α A ^ 3) * η - α A ^ 3 * η ^ 3 := by
  have h := stepY (A := A) (x₀ := x₀) (-2) 0
  norm_num at h
  linear_combination (-α A ^ 6) * h + (α A * η) * graphValue_negTwo_zero (A := A) (x₀ := x₀) -
    (α A ^ 2) * graphValue_negOne_zero (A := A) (x₀ := x₀)

private theorem graphValue_negFour_zero :
    α A ^ 10 * graphValue A x₀ (-4) 0 =
      (-α A ^ 8 - α A ^ 4) + (α A ^ 8 + 3 * α A ^ 4) * η ^ 2 - α A ^ 4 * η ^ 4 := by
  have h := stepY (A := A) (x₀ := x₀) (-3) 0
  norm_num at h
  linear_combination (-α A ^ 8) * h + (α A * η) * graphValue_negThree_zero (A := A) (x₀ := x₀) -
    (α A ^ 2) * graphValue_negTwo_zero (A := A) (x₀ := x₀)

private theorem graphValue_one_one :
    graphValue A x₀ 1 1 =
      -α A ^ 4 * η * X - α A ^ 2 * ξ x₀ := by
  simp [graphValue, latticeSeq_one, map_mul]
  ring

private theorem graphValue_zero_one :
    graphValue A x₀ 0 1 =
      -α A ^ 3 * X := by
  simp [graphValue, latticeSeq_zero, latticeSeq_one, map_mul]

private theorem graphValue_negOne_one :
    α A ^ 2 * graphValue A x₀ (-1) 1 =
      α A ^ 2 * ξ x₀ := by
  have h := stepY (A := A) (x₀ := x₀) 0 1
  norm_num at h
  linear_combination (-1) * h + (α A * η) * graphValue_zero_one (A := A) (x₀ := x₀) -
    (1) * graphValue_one_one (A := A) (x₀ := x₀)

private theorem graphValue_negTwo_one :
    α A ^ 4 * graphValue A x₀ (-2) 1 =
      α A ^ 5 * X + α A ^ 3 * ξ x₀ * η := by
  have h := stepY (A := A) (x₀ := x₀) (-1) 1
  norm_num at h
  linear_combination (-α A ^ 2) * h + (α A * η) * graphValue_negOne_one (A := A) (x₀ := x₀) -
    (α A ^ 2) * graphValue_zero_one (A := A) (x₀ := x₀)

private theorem graphValue_negThree_one :
    α A ^ 6 * graphValue A x₀ (-3) 1 =
      α A ^ 6 * η * X - α A ^ 4 * ξ x₀ + α A ^ 4 * ξ x₀ * η ^ 2 := by
  have h := stepY (A := A) (x₀ := x₀) (-2) 1
  norm_num at h
  linear_combination (-α A ^ 4) * h + (α A * η) * graphValue_negTwo_one (A := A) (x₀ := x₀) -
    (α A ^ 2) * graphValue_negOne_one (A := A) (x₀ := x₀)

private theorem graphValue_negFour_one :
    α A ^ 8 * graphValue A x₀ (-4) 1 =
      -α A ^ 7 * X + α A ^ 7 * η ^ 2 * X - 2 * α A ^ 5 * ξ x₀ * η + α A ^ 5 * ξ x₀ * η ^ 3 := by
  have h := stepY (A := A) (x₀ := x₀) (-3) 1
  norm_num at h
  linear_combination (-α A ^ 6) * h + (α A * η) * graphValue_negThree_one (A := A) (x₀ := x₀) -
    (α A ^ 2) * graphValue_negTwo_one (A := A) (x₀ := x₀)

private theorem column_two (i : ℤ) :
    graphValue A x₀ i 2 = (-α A ^ 2) * graphValue A x₀ i 0 +
      (α A * X) * graphValue A x₀ i 1 := by
  have h := stepZ (A := A) (x₀ := x₀) i 1
  norm_num at h
  linear_combination (-1) * h

private theorem column_three (i : ℤ) :
    graphValue A x₀ i 3 = (-α A ^ 3 * X) * graphValue A x₀ i 0 +
      (-α A ^ 2 + α A ^ 2 * X ^ 2) * graphValue A x₀ i 1 := by
  have h := stepZ (A := A) (x₀ := x₀) i 2
  norm_num at h
  linear_combination (-1) * h +
    α A * X * column_two (A := A) (x₀ := x₀) i

private theorem column_four (i : ℤ) :
    graphValue A x₀ i 4 = (α A ^ 4 - α A ^ 4 * X ^ 2) * graphValue A x₀ i 0 +
      (-2 * α A ^ 3 * X + α A ^ 3 * X ^ 3) * graphValue A x₀ i 1 := by
  have h := stepZ (A := A) (x₀ := x₀) i 3
  norm_num at h
  linear_combination (-1) * h +
    α A * X * column_three (A := A) (x₀ := x₀) i +
    (-α A ^ 2) * column_two (A := A) (x₀ := x₀) i

private theorem column_five (i : ℤ) :
    graphValue A x₀ i 5 = (2 * α A ^ 5 * X - α A ^ 5 * X ^ 3) * graphValue A x₀ i 0 +
      (α A ^ 4 - 3 * α A ^ 4 * X ^ 2 + α A ^ 4 * X ^ 4) * graphValue A x₀ i 1 := by
  have h := stepZ (A := A) (x₀ := x₀) i 4
  norm_num at h
  linear_combination (-1) * h +
    α A * X * column_four (A := A) (x₀ := x₀) i +
    (-α A ^ 2) * column_three (A := A) (x₀ := x₀) i

private theorem column_six (i : ℤ) :
    graphValue A x₀ i 6 = (-α A ^ 6 + 3 * α A ^ 6 * X ^ 2 - α A ^ 6 * X ^ 4) * graphValue A x₀ i 0 +
      (3 * α A ^ 5 * X - 4 * α A ^ 5 * X ^ 3 + α A ^ 5 * X ^ 5) * graphValue A x₀ i 1 := by
  have h := stepZ (A := A) (x₀ := x₀) i 5
  norm_num at h
  linear_combination (-1) * h +
    α A * X * column_five (A := A) (x₀ := x₀) i +
    (-α A ^ 2) * column_four (A := A) (x₀ := x₀) i

private theorem column_negOne (i : ℤ) :
    α A ^ 2 * graphValue A x₀ i (-1) = (α A * X) * graphValue A x₀ i 0 +
      (-1) * graphValue A x₀ i 1 := by
  have h := stepZ (A := A) (x₀ := x₀) i 0
  norm_num at h
  linear_combination (-1) * h

private theorem column_negTwo (i : ℤ) :
    α A ^ 4 * graphValue A x₀ i (-2) = (-α A ^ 2 + α A ^ 2 * X ^ 2) * graphValue A x₀ i 0 +
      (-α A * X) * graphValue A x₀ i 1 := by
  have h := stepZ (A := A) (x₀ := x₀) i (-1)
  norm_num at h
  linear_combination (-α A ^ 2) * h +
    α A * X * column_negOne (A := A) (x₀ := x₀) i

private theorem column_negThree (i : ℤ) :
    α A ^ 6 * graphValue A x₀ i (-3) = (-2 * α A ^ 3 * X + α A ^ 3 * X ^ 3) * graphValue A x₀ i 0 +
      (α A ^ 2 - α A ^ 2 * X ^ 2) * graphValue A x₀ i 1 := by
  have h := stepZ (A := A) (x₀ := x₀) i (-2)
  norm_num at h
  linear_combination (-α A ^ 4) * h +
    α A * X * column_negTwo (A := A) (x₀ := x₀) i +
    (-α A ^ 2) * column_negOne (A := A) (x₀ := x₀) i

private theorem beside_one (v : ℤ × ℤ) : graphBeside A x₀ v 1 = graphValue A x₀ v.1 v.2 :=
    graphBeside_one v

private theorem beside_X (i j : ℤ) : α A * graphBeside A x₀ (i, j) X = α A ^ 2 *
    graphValue A x₀ i (j + 1) + graphValue A x₀ i (j - 1) := by
  have h := stepBeside (A := A) (x₀ := x₀) (i, j) 1
  simpa [beside_one, sub_eq_add_neg] using h

private theorem beside_X_sq (i j : ℤ) : α A ^ 2 * graphBeside A x₀ (i, j) (X ^ 2) =
    α A ^ 4 * graphValue A x₀ i (j + 2) + 2 * α A ^ 2 * graphValue A x₀ i j +
    graphValue A x₀ i (j - 2) := by
  have h := stepBeside (A := A) (x₀ := x₀) (i, j) X
  simp only [Prod.mk_add_mk, add_zero, ← sub_eq_add_neg, ← pow_two] at h
  have h₁ := beside_X (A := A) (x₀ := x₀) i (j + 1)
  have h₂ := beside_X (A := A) (x₀ := x₀) i (j - 1)
  ring_nf at h h₁ h₂ ⊢
  linear_combination α A * h + α A ^ 2 * h₁ + h₂

private theorem beside_X_cube (i j : ℤ) : α A ^ 3 * graphBeside A x₀ (i, j) (X ^ 3) =
    α A ^ 6 * graphValue A x₀ i (j + 3) + 3 * α A ^ 4 * graphValue A x₀ i (j + 1) + 3 * α A ^ 2 *
    graphValue A x₀ i (j - 1) + graphValue A x₀ i (j - 3) := by
  have h := stepBeside (A := A) (x₀ := x₀) (i, j) (X ^ 2)
  simp only [Prod.mk_add_mk, add_zero, ← sub_eq_add_neg, ← pow_succ'] at h
  have h₁ := beside_X_sq (A := A) (x₀ := x₀) i (j + 1)
  have h₂ := beside_X_sq (A := A) (x₀ := x₀) i (j - 1)
  ring_nf at h h₁ h₂ ⊢
  linear_combination α A ^ 2 * h + α A ^ 2 * h₁ + h₂

private theorem beside_X_fourth (i j : ℤ) : α A ^ 4 * graphBeside A x₀ (i, j) (X ^ 4) =
    α A ^ 8 * graphValue A x₀ i (j + 4) + 4 * α A ^ 6 * graphValue A x₀ i (j + 2) + 6 * α A ^ 4 *
    graphValue A x₀ i j + 4 * α A ^ 2 * graphValue A x₀ i (j - 2) +
      graphValue A x₀ i (j - 4) := by
  have h := stepBeside (A := A) (x₀ := x₀) (i, j) (X ^ 3)
  simp only [Prod.mk_add_mk, add_zero, ← sub_eq_add_neg, ← pow_succ'] at h
  have h₁ := beside_X_cube (A := A) (x₀ := x₀) i (j + 1)
  have h₂ := beside_X_cube (A := A) (x₀ := x₀) i (j - 1)
  ring_nf at h h₁ h₂ ⊢
  linear_combination α A ^ 3 * h + α A ^ 2 * h₁ + h₂

private theorem band_mul (n : ℤ) (f : R[X][X]) : α A * bandRelation A x₀ n f =
    ξ x₀ * graphBeside A x₀ (n - 1, 1) f + α A ^ 2 * graphBeside A x₀ (n - 2, 2) f - α A *
    graphBeside A x₀ (n - 3, 2) f := by
  simp only [bandRelation, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply]
  simp only [Algebra.smul_def, Polynomial.algebraMap_apply, Polynomial.algebraMap_eq, map_mul]
  linear_combination (ξ x₀ * graphBeside A x₀ (n - 1, 1) f) * a_mul_inv (A := A)

private theorem band_negOne_zero :
    α A ^ 11 * bandRelation A x₀ (-1) 1 =
      (-α A ^ 11 - α A ^ 7) + α A ^ 11 * X ^ 2 + (-α A ^ 13 - 2 * α A ^ 9) * η + α A ^ 13 * η *
      X ^ 2 +
      (α A ^ 11 + 3 * α A ^ 7) * η ^ 2 - α A ^ 11 * η ^ 2 * X ^ 2 + α A ^ 9 * η ^ 3 - α A ^ 7 *
      η ^ 4
      + 2 * α A ^ 9 * ξ x₀ * η * X + α A ^ 11 * ξ x₀ * η ^ 2 * X - α A ^ 9 * ξ x₀ * η ^ 3 * X +
      α A ^ 9 *
      ξ x₀ ^ 2 * η := by
  have hb := band_mul (A := A) (x₀ := x₀) (-1) 1
  norm_num at hb
  have h2 : graphBeside A x₀ (-2, 1) 1 = graphValue A x₀ (-2) 1 := beside_one _
  have h3 : graphBeside A x₀ (-3, 2) 1 = graphValue A x₀ (-3) 2 := beside_one _
  have h4 : graphBeside A x₀ (-4, 2) 1 = graphValue A x₀ (-4) 2 := beside_one _
  linear_combination
    α A ^ 10 * hb +
    α A ^ 10 * ξ x₀ * h2 +
    α A ^ 10 * α A ^ 2 * h3 +
    (α A ^ 12) * column_two (A := A) (x₀ := x₀) (-3) +
    α A ^ 10 * (-α A) * h4 +
    (-α A ^ 11) * column_two (A := A) (x₀ := x₀) (-4) +
    (α A ^ 3) * graphValue_negFour_zero (A := A) (x₀ := x₀) +
    (-α A ^ 4 * X) * graphValue_negFour_one (A := A) (x₀ := x₀) +
    (-α A ^ 6) * graphValue_negThree_zero (A := A) (x₀ := x₀) +
    (α A ^ 7 * X) * graphValue_negThree_one (A := A) (x₀ := x₀) +
    (α A ^ 6 * ξ x₀) * graphValue_negTwo_one (A := A) (x₀ := x₀)

private theorem band_negOne_one :
    α A ^ 12 * bandRelation A x₀ (-1) X =
      -2 * α A ^ 14 * X + α A ^ 14 * X ^ 3 + (-2 * α A ^ 16 - α A ^ 12) * η * X + α A ^ 16 * η *
      X ^ 3 + (2 * α A ^ 14 + 2 * α A ^ 10) * η ^ 2 * X - α A ^ 14 * η ^ 2 * X ^ 3 + α A ^ 12 *
      η ^ 3 * X - α A ^ 10 * η ^ 4 * X + (-α A ^ 10 + α A ^ 6) * ξ x₀ + (-2 * α A ^ 12 + 2 *
      α A ^ 8) *
      ξ x₀ * η + 2 * α A ^ 12 * ξ x₀ * η * X ^ 2 + (-α A ^ 14 + 2 * α A ^ 10 - α A ^ 6) * ξ x₀ *
      η ^ 2 +
      α A ^ 14 * ξ x₀ * η ^ 2 * X ^ 2 + (α A ^ 12 - α A ^ 8) * ξ x₀ * η ^ 3 - α A ^ 12 * ξ x₀ *
      η ^ 3 *
      X ^ 2 + α A ^ 12 * ξ x₀ ^ 2 * η * X := by
  have hb := band_mul (A := A) (x₀ := x₀) (-1) X
  norm_num at hb
  have h2 := beside_X (A := A) (x₀ := x₀) (-2) 1
  norm_num at h2
  have h3 := beside_X (A := A) (x₀ := x₀) (-3) 2
  norm_num at h3
  have h4 := beside_X (A := A) (x₀ := x₀) (-4) 2
  norm_num at h4
  linear_combination
    α A ^ 11 * hb +
    α A ^ 10 * ξ x₀ * h2 +
    (α A ^ 12 * ξ x₀) * column_two (A := A) (x₀ := x₀) (-2) +
    α A ^ 10 * α A ^ 2 * h3 +
    (α A ^ 14) * column_three (A := A) (x₀ := x₀) (-3) +
    α A ^ 10 * (-α A) * h4 +
    (-α A ^ 13) * column_three (A := A) (x₀ := x₀) (-4) +
    (α A ^ 6 * X) * graphValue_negFour_zero (A := A) (x₀ := x₀) +
    ((α A ^ 7 - α A ^ 3) - α A ^ 7 * X ^ 2) * graphValue_negFour_one (A := A) (x₀ := x₀) +
    (-α A ^ 9 * X) * graphValue_negThree_zero (A := A) (x₀ := x₀) +
    ((-α A ^ 10 + α A ^ 6) + α A ^ 10 * X ^ 2) * graphValue_negThree_one (A := A) (x₀ := x₀) +
    ((-α A ^ 8 + α A ^ 4) * ξ x₀) * graphValue_negTwo_zero (A := A) (x₀ := x₀) +
    (α A ^ 9 * ξ x₀ * X) * graphValue_negTwo_one (A := A) (x₀ := x₀)

private theorem band_negOne_three :
    α A ^ 16 * bandRelation A x₀ (-1) (X ^ 3) =
      (3 * α A ^ 22 - 4 * α A ^ 18 + α A ^ 6) * X + (-4 * α A ^ 22 + 2 * α A ^ 18) * X ^ 3 +
      α A ^ 22 *
      X ^ 5 + (3 * α A ^ 24 - 2 * α A ^ 20 - 3 * α A ^ 16 + 2 * α A ^ 8) * η * X + (-4 * α A ^ 24 +
      α A ^ 20) * η * X ^ 3 + α A ^ 24 * η * X ^ 5 + (-3 * α A ^ 22 + 6 * α A ^ 14 - 3 * α A ^ 6) *
      η ^ 2 * X + 4 * α A ^ 22 * η ^ 2 * X ^ 3 - α A ^ 22 * η ^ 2 * X ^ 5 + (-2 * α A ^ 20 + 3 *
      α A ^ 16 - α A ^ 8) * η ^ 3 * X + α A ^ 20 * η ^ 3 * X ^ 3 + (2 * α A ^ 18 - 3 * α A ^ 14 +
      α A ^ 6) * η ^ 4 * X - α A ^ 18 * η ^ 4 * X ^ 3 + (α A ^ 18 - 3 * α A ^ 14 + 3 * α A ^ 10 -
      α A ^ 6) * ξ x₀ + (-α A ^ 18 + α A ^ 6) * ξ x₀ * X ^ 2 + (2 * α A ^ 20 - 6 * α A ^ 16 + 6 *
      α A ^ 12 -
      2 * α A ^ 8) * ξ x₀ * η + (-6 * α A ^ 20 + 6 * α A ^ 16) * ξ x₀ * η * X ^ 2 + 2 *
      α A ^ 20 * ξ x₀ *
      η * X ^ 4 + (α A ^ 22 - 4 * α A ^ 18 + 6 * α A ^ 14 - 4 * α A ^ 10 + α A ^ 6) * ξ x₀ * η ^ 2 +
      (-3 * α A ^ 22 + 4 * α A ^ 18 - α A ^ 6) * ξ x₀ * η ^ 2 * X ^ 2 + α A ^ 22 * ξ x₀ * η ^ 2 *
      X ^ 4 +
      (-α A ^ 20 + 3 * α A ^ 16 - 3 * α A ^ 12 + α A ^ 8) * ξ x₀ * η ^ 3 + (3 * α A ^ 20 - 3 *
      α A ^ 16) *
      ξ x₀ * η ^ 3 * X ^ 2 - α A ^ 20 * ξ x₀ * η ^ 3 * X ^ 4 + (-2 * α A ^ 20 + 3 * α A ^ 16 -
      α A ^ 8) *
      ξ x₀ ^ 2 * η * X + α A ^ 20 * ξ x₀ ^ 2 * η * X ^ 3 := by
  have hb := band_mul (A := A) (x₀ := x₀) (-1) (X ^ 3)
  norm_num at hb
  have h2 := beside_X_cube (A := A) (x₀ := x₀) (-2) 1
  norm_num at h2
  have h3 := beside_X_cube (A := A) (x₀ := x₀) (-3) 2
  norm_num at h3
  have h4 := beside_X_cube (A := A) (x₀ := x₀) (-4) 2
  norm_num at h4
  linear_combination
    α A ^ 15 * hb +
    α A ^ 12 * ξ x₀ * h2 +
    (α A ^ 18 * ξ x₀) * column_four (A := A) (x₀ := x₀) (-2) +
    (3 * α A ^ 16 * ξ x₀) * column_two (A := A) (x₀ := x₀) (-2) +
    (α A ^ 8 * ξ x₀) * column_negTwo (A := A) (x₀ := x₀) (-2) +
    α A ^ 12 * α A ^ 2 * h3 +
    (α A ^ 20) * column_five (A := A) (x₀ := x₀) (-3) +
    (3 * α A ^ 18) * column_three (A := A) (x₀ := x₀) (-3) +
    (α A ^ 12) * column_negOne (A := A) (x₀ := x₀) (-3) +
    α A ^ 12 * (-α A) * h4 +
    (-α A ^ 19) * column_five (A := A) (x₀ := x₀) (-4) +
    (-3 * α A ^ 17) * column_three (A := A) (x₀ := x₀) (-4) +
    (-α A ^ 11) * column_negOne (A := A) (x₀ := x₀) (-4) +
    ((-2 * α A ^ 14 + 3 * α A ^ 10 - α A ^ 2) * X + α A ^ 14 * X ^ 3) * graphValue_negFour_zero (A
    := A) (x₀ := x₀) +
    ((-α A ^ 15 + 3 * α A ^ 11 - 3 * α A ^ 7 + α A ^ 3) + (3 * α A ^ 15 - 3 * α A ^ 11) * X ^ 2 -
    α A ^ 15 * X ^ 4) * graphValue_negFour_one (A := A) (x₀ := x₀) +
    ((2 * α A ^ 17 - 3 * α A ^ 13 + α A ^ 5) * X - α A ^ 17 * X ^ 3) * graphValue_negThree_zero (A
    := A) (x₀ := x₀) +
    ((α A ^ 18 - 3 * α A ^ 14 + 3 * α A ^ 10 - α A ^ 6) + (-3 * α A ^ 18 + 3 * α A ^ 14) * X ^ 2 +
    α A ^ 18 * X ^ 4) * graphValue_negThree_one (A := A) (x₀ := x₀) +
    ((α A ^ 16 - 3 * α A ^ 12 + 3 * α A ^ 8 - α A ^ 4) * ξ x₀ + (-α A ^ 16 + α A ^ 4) * ξ x₀ *
    X ^ 2) *
    graphValue_negTwo_zero (A := A) (x₀ := x₀) +
    ((-2 * α A ^ 17 + 3 * α A ^ 13 - α A ^ 5) * ξ x₀ * X + α A ^ 17 * ξ x₀ * X ^ 3) *
    graphValue_negTwo_one (A := A) (x₀ := x₀)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
private theorem band_negOne_four :
    α A ^ 19 * bandRelation A x₀ (-1) (X ^ 4) =
      (-α A ^ 27 + 3 * α A ^ 23 - 2 * α A ^ 19 - 2 * α A ^ 15 + 3 * α A ^ 11 - α A ^ 7) + (6 *
      α A ^ 27 -
      9 * α A ^ 23 + 2 * α A ^ 19 + α A ^ 7) * X ^ 2 + (-5 * α A ^ 27 + 3 * α A ^ 23) * X ^ 4 +
      α A ^ 27 * X ^ 6 + (-α A ^ 29 + 2 * α A ^ 25 + 2 * α A ^ 21 - 8 * α A ^ 17 + 7 * α A ^ 13 -
      2 *
      α A ^ 9) * η + (6 * α A ^ 29 - 6 * α A ^ 25 - 2 * α A ^ 21 + 2 * α A ^ 9) * η * X ^ 2 + (-5 *
      α A ^ 29 + 2 * α A ^ 25) * η * X ^ 4 + α A ^ 29 * η * X ^ 6 + (α A ^ 27 - α A ^ 23 - 6 *
      α A ^ 19
      + 14 * α A ^ 15 - 11 * α A ^ 11 + 3 * α A ^ 7) * η ^ 2 + (-6 * α A ^ 27 + 3 * α A ^ 23 + 6 *
      α A ^ 19 - 3 * α A ^ 7) * η ^ 2 * X ^ 2 + (5 * α A ^ 27 - α A ^ 23) * η ^ 2 * X ^ 4 -
      α A ^ 27 * η ^ 2 * X ^ 6 + (α A ^ 25 - 4 * α A ^ 21 + 6 * α A ^ 17 - 4 * α A ^ 13 + α A ^ 9) *
      η ^ 3 + (-3 * α A ^ 25 + 4 * α A ^ 21 - α A ^ 9) * η ^ 3 * X ^ 2 + α A ^ 25 * η ^ 3 * X ^ 4 +
      (-α A ^ 23 + 4 * α A ^ 19 - 6 * α A ^ 15 + 4 * α A ^ 11 - α A ^ 7) * η ^ 4 + (3 *
      α A ^ 23 - 4 *
      α A ^ 19 + α A ^ 7) * η ^ 4 * X ^ 2 - α A ^ 23 * η ^ 4 * X ^ 4 + (2 * α A ^ 23 - 4 *
      α A ^ 19 +
      4 * α A ^ 11 - 2 * α A ^ 7) * ξ x₀ * X + (-α A ^ 23 + α A ^ 7) * ξ x₀ * X ^ 3 + (6 *
      α A ^ 25 - 16 *
      α A ^ 21 + 12 * α A ^ 17 - 2 * α A ^ 9) * ξ x₀ * η * X + (-8 * α A ^ 25 + 8 * α A ^ 21) *
      ξ x₀ * η *
      X ^ 3 + 2 * α A ^ 25 * ξ x₀ * η * X ^ 5 + (3 * α A ^ 27 - 10 * α A ^ 23 + 10 * α A ^ 19 - 5 *
      α A ^ 11 + 2 * α A ^ 7) * ξ x₀ * η ^ 2 * X + (-4 * α A ^ 27 + 5 * α A ^ 23 - α A ^ 7) * ξ x₀ *
      η ^ 2 * X ^ 3 + α A ^ 27 * ξ x₀ * η ^ 2 * X ^ 5 + (-3 * α A ^ 25 + 8 * α A ^ 21 - 6 *
      α A ^ 17 +
      α A ^ 9) * ξ x₀ * η ^ 3 * X + (4 * α A ^ 25 - 4 * α A ^ 21) * ξ x₀ * η ^ 3 * X ^ 3 -
      α A ^ 25 * ξ x₀ *
      η ^ 3 * X ^ 5 + (α A ^ 25 - 4 * α A ^ 21 + 6 * α A ^ 17 - 4 * α A ^ 13 + α A ^ 9) *
      ξ x₀ ^ 2 * η +
      (-3 * α A ^ 25 + 4 * α A ^ 21 - α A ^ 9) * ξ x₀ ^ 2 * η * X ^ 2 + α A ^ 25 * ξ x₀ ^ 2 * η *
      X ^ 4 := by
  have hb := band_mul (A := A) (x₀ := x₀) (-1) (X ^ 4)
  norm_num at hb
  have h2 := beside_X_fourth (A := A) (x₀ := x₀) (-2) 1
  norm_num at h2
  have h3 := beside_X_fourth (A := A) (x₀ := x₀) (-3) 2
  norm_num at h3
  have h4 := beside_X_fourth (A := A) (x₀ := x₀) (-4) 2
  norm_num at h4
  linear_combination
    α A ^ 18 * hb +
    α A ^ 14 * ξ x₀ * h2 +
    (α A ^ 22 * ξ x₀) * column_five (A := A) (x₀ := x₀) (-2) +
    (4 * α A ^ 20 * ξ x₀) * column_three (A := A) (x₀ := x₀) (-2) +
    (4 * α A ^ 14 * ξ x₀) * column_negOne (A := A) (x₀ := x₀) (-2) +
    (α A ^ 8 * ξ x₀) * column_negThree (A := A) (x₀ := x₀) (-2) +
    α A ^ 14 * α A ^ 2 * h3 +
    (α A ^ 24) * column_six (A := A) (x₀ := x₀) (-3) +
    (4 * α A ^ 22) * column_four (A := A) (x₀ := x₀) (-3) +
    (6 * α A ^ 20) * column_two (A := A) (x₀ := x₀) (-3) +
    (α A ^ 12) * column_negTwo (A := A) (x₀ := x₀) (-3) +
    α A ^ 14 * (-α A) * h4 +
    (-α A ^ 23) * column_six (A := A) (x₀ := x₀) (-4) +
    (-4 * α A ^ 21) * column_four (A := A) (x₀ := x₀) (-4) +
    (-6 * α A ^ 19) * column_two (A := A) (x₀ := x₀) (-4) +
    (-α A ^ 11) * column_negTwo (A := A) (x₀ := x₀) (-4) +
    ((α A ^ 19 - 4 * α A ^ 15 + 6 * α A ^ 11 - 4 * α A ^ 7 + α A ^ 3) + (-3 * α A ^ 19 + 4 *
    α A ^ 15 -
    α A ^ 3) * X ^ 2 + α A ^ 19 * X ^ 4) * graphValue_negFour_zero (A := A) (x₀ := x₀) +
    ((-3 * α A ^ 20 + 8 * α A ^ 16 - 6 * α A ^ 12 + α A ^ 4) * X + (4 * α A ^ 20 - 4 * α A ^ 16) *
    X ^ 3 - α A ^ 20 * X ^ 5) * graphValue_negFour_one (A := A) (x₀ := x₀) +
    ((-α A ^ 22 + 4 * α A ^ 18 - 6 * α A ^ 14 + 4 * α A ^ 10 - α A ^ 6) + (3 * α A ^ 22 - 4 *
    α A ^ 18 +
    α A ^ 6) * X ^ 2 - α A ^ 22 * X ^ 4) * graphValue_negThree_zero (A := A) (x₀ := x₀) +
    ((3 * α A ^ 23 - 8 * α A ^ 19 + 6 * α A ^ 15 - α A ^ 7) * X + (-4 * α A ^ 23 + 4 * α A ^ 19) *
    X ^ 3 + α A ^ 23 * X ^ 5) * graphValue_negThree_one (A := A) (x₀ := x₀) +
    ((2 * α A ^ 21 - 4 * α A ^ 17 + 4 * α A ^ 9 - 2 * α A ^ 5) * ξ x₀ * X + (-α A ^ 21 +
    α A ^ 5) * ξ x₀ *
    X ^ 3) * graphValue_negTwo_zero (A := A) (x₀ := x₀) +
    ((α A ^ 22 - 4 * α A ^ 18 + 6 * α A ^ 14 - 4 * α A ^ 10 + α A ^ 6) * ξ x₀ + (-3 * α A ^ 22 + 4 *
    α A ^ 18 - α A ^ 6) * ξ x₀ * X ^ 2 + α A ^ 22 * ξ x₀ * X ^ 4) * graphValue_negTwo_one (A :=
    A) (x₀
    := x₀)

private theorem band_zero_zero :
    α A ^ 9 * bandRelation A x₀ 0 1 =
      (-α A ^ 12 - α A ^ 8) + α A ^ 12 * X ^ 2 + (α A ^ 10 + 2 * α A ^ 6) * η - α A ^ 10 * η *
      X ^ 2 +
      α A ^ 8 * η ^ 2 - α A ^ 6 * η ^ 3 + α A ^ 8 * ξ x₀ * X + α A ^ 10 * ξ x₀ * η * X -
      α A ^ 8 * ξ x₀ *
      η ^ 2 * X + α A ^ 8 * ξ x₀ ^ 2 := by
  have hb := band_mul (A := A) (x₀ := x₀) 0 1
  norm_num at hb
  have h1 : graphBeside A x₀ (-1, 1) 1 = graphValue A x₀ (-1) 1 := beside_one _
  have h2 : graphBeside A x₀ (-2, 2) 1 = graphValue A x₀ (-2) 2 := beside_one _
  have h3 : graphBeside A x₀ (-3, 2) 1 = graphValue A x₀ (-3) 2 := beside_one _
  linear_combination
    α A ^ 8 * hb +
    α A ^ 8 * ξ x₀ * h1 +
    α A ^ 8 * α A ^ 2 * h2 +
    (α A ^ 10) * column_two (A := A) (x₀ := x₀) (-2) +
    α A ^ 8 * (-α A) * h3 +
    (-α A ^ 9) * column_two (A := A) (x₀ := x₀) (-3) +
    (α A ^ 3) * graphValue_negThree_zero (A := A) (x₀ := x₀) +
    (-α A ^ 4 * X) * graphValue_negThree_one (A := A) (x₀ := x₀) +
    (-α A ^ 6) * graphValue_negTwo_zero (A := A) (x₀ := x₀) +
    (α A ^ 7 * X) * graphValue_negTwo_one (A := A) (x₀ := x₀) +
    (α A ^ 6 * ξ x₀) * graphValue_negOne_one (A := A) (x₀ := x₀)

private theorem band_zero_one :
    α A ^ 10 * bandRelation A x₀ 0 X =
      -2 * α A ^ 15 * X + α A ^ 15 * X ^ 3 + (2 * α A ^ 13 + α A ^ 9) * η * X - α A ^ 13 * η * X ^ 3
      + α A ^ 11 * η ^ 2 * X - α A ^ 9 * η ^ 3 * X + (-α A ^ 11 + α A ^ 7) * ξ x₀ + α A ^ 11 *
      ξ x₀ * X ^ 2
      + (-α A ^ 13 + 2 * α A ^ 9 - α A ^ 5) * ξ x₀ * η + α A ^ 13 * ξ x₀ * η * X ^ 2 +
      (α A ^ 11 - α A ^ 7) *
      ξ x₀ * η ^ 2 - α A ^ 11 * ξ x₀ * η ^ 2 * X ^ 2 + α A ^ 11 * ξ x₀ ^ 2 * X := by
  have hb := band_mul (A := A) (x₀ := x₀) 0 X
  norm_num at hb
  have h1 := beside_X (A := A) (x₀ := x₀) (-1) 1
  norm_num at h1
  have h2 := beside_X (A := A) (x₀ := x₀) (-2) 2
  norm_num at h2
  have h3 := beside_X (A := A) (x₀ := x₀) (-3) 2
  norm_num at h3
  linear_combination
    α A ^ 9 * hb +
    α A ^ 8 * ξ x₀ * h1 +
    (α A ^ 10 * ξ x₀) * column_two (A := A) (x₀ := x₀) (-1) +
    α A ^ 8 * α A ^ 2 * h2 +
    (α A ^ 12) * column_three (A := A) (x₀ := x₀) (-2) +
    α A ^ 8 * (-α A) * h3 +
    (-α A ^ 11) * column_three (A := A) (x₀ := x₀) (-3) +
    (α A ^ 6 * X) * graphValue_negThree_zero (A := A) (x₀ := x₀) +
    ((α A ^ 7 - α A ^ 3) - α A ^ 7 * X ^ 2) * graphValue_negThree_one (A := A) (x₀ := x₀) +
    (-α A ^ 9 * X) * graphValue_negTwo_zero (A := A) (x₀ := x₀) +
    ((-α A ^ 10 + α A ^ 6) + α A ^ 10 * X ^ 2) * graphValue_negTwo_one (A := A) (x₀ := x₀) +
    ((-α A ^ 8 + α A ^ 4) * ξ x₀) * graphValue_negOne_zero (A := A) (x₀ := x₀) +
    (α A ^ 9 * ξ x₀ * X) * graphValue_negOne_one (A := A) (x₀ := x₀)

private theorem band_zero_three :
    α A ^ 14 * bandRelation A x₀ 0 (X ^ 3) =
      (3 * α A ^ 23 - 4 * α A ^ 19 + α A ^ 7) * X + (-4 * α A ^ 23 + 2 * α A ^ 19) * X ^ 3 +
      α A ^ 23 *
      X ^ 5 + (-3 * α A ^ 21 + 2 * α A ^ 17 + 3 * α A ^ 13 - 2 * α A ^ 5) * η * X + (4 * α A ^ 21 -
      α A ^ 17) * η * X ^ 3 - α A ^ 21 * η * X ^ 5 + (-2 * α A ^ 19 + 3 * α A ^ 15 - α A ^ 7) *
      η ^ 2 * X + α A ^ 19 * η ^ 2 * X ^ 3 + (2 * α A ^ 17 - 3 * α A ^ 13 + α A ^ 5) * η ^ 3 * X -
      α A ^ 17 * η ^ 3 * X ^ 3 + (α A ^ 19 - 3 * α A ^ 15 + 3 * α A ^ 11 - α A ^ 7) * ξ x₀ + (-3 *
      α A ^ 19 + 3 * α A ^ 15) * ξ x₀ * X ^ 2 + α A ^ 19 * ξ x₀ * X ^ 4 + (α A ^ 21 - 4 *
      α A ^ 17 + 6 *
      α A ^ 13 - 4 * α A ^ 9 + α A ^ 5) * ξ x₀ * η + (-3 * α A ^ 21 + 4 * α A ^ 17 - α A ^ 5) *
      ξ x₀ * η *
      X ^ 2 + α A ^ 21 * ξ x₀ * η * X ^ 4 + (-α A ^ 19 + 3 * α A ^ 15 - 3 * α A ^ 11 + α A ^ 7) *
      ξ x₀ *
      η ^ 2 + (3 * α A ^ 19 - 3 * α A ^ 15) * ξ x₀ * η ^ 2 * X ^ 2 - α A ^ 19 * ξ x₀ * η ^ 2 *
      X ^ 4 +
      (-2 * α A ^ 19 + 3 * α A ^ 15 - α A ^ 7) * ξ x₀ ^ 2 * X + α A ^ 19 * ξ x₀ ^ 2 * X ^ 3 := by
  have hb := band_mul (A := A) (x₀ := x₀) 0 (X ^ 3)
  norm_num at hb
  have h1 := beside_X_cube (A := A) (x₀ := x₀) (-1) 1
  norm_num at h1
  have h2 := beside_X_cube (A := A) (x₀ := x₀) (-2) 2
  norm_num at h2
  have h3 := beside_X_cube (A := A) (x₀ := x₀) (-3) 2
  norm_num at h3
  linear_combination
    α A ^ 13 * hb +
    α A ^ 10 * ξ x₀ * h1 +
    (α A ^ 16 * ξ x₀) * column_four (A := A) (x₀ := x₀) (-1) +
    (3 * α A ^ 14 * ξ x₀) * column_two (A := A) (x₀ := x₀) (-1) +
    (α A ^ 6 * ξ x₀) * column_negTwo (A := A) (x₀ := x₀) (-1) +
    α A ^ 10 * α A ^ 2 * h2 +
    (α A ^ 18) * column_five (A := A) (x₀ := x₀) (-2) +
    (3 * α A ^ 16) * column_three (A := A) (x₀ := x₀) (-2) +
    (α A ^ 10) * column_negOne (A := A) (x₀ := x₀) (-2) +
    α A ^ 10 * (-α A) * h3 +
    (-α A ^ 17) * column_five (A := A) (x₀ := x₀) (-3) +
    (-3 * α A ^ 15) * column_three (A := A) (x₀ := x₀) (-3) +
    (-α A ^ 9) * column_negOne (A := A) (x₀ := x₀) (-3) +
    ((-2 * α A ^ 14 + 3 * α A ^ 10 - α A ^ 2) * X + α A ^ 14 * X ^ 3) * graphValue_negThree_zero (A
    := A) (x₀ := x₀) +
    ((-α A ^ 15 + 3 * α A ^ 11 - 3 * α A ^ 7 + α A ^ 3) + (3 * α A ^ 15 - 3 * α A ^ 11) * X ^ 2 -
    α A ^ 15 * X ^ 4) * graphValue_negThree_one (A := A) (x₀ := x₀) +
    ((2 * α A ^ 17 - 3 * α A ^ 13 + α A ^ 5) * X - α A ^ 17 * X ^ 3) * graphValue_negTwo_zero (A :=
    A) (x₀ := x₀) +
    ((α A ^ 18 - 3 * α A ^ 14 + 3 * α A ^ 10 - α A ^ 6) + (-3 * α A ^ 18 + 3 * α A ^ 14) * X ^ 2 +
    α A ^ 18 * X ^ 4) * graphValue_negTwo_one (A := A) (x₀ := x₀) +
    ((α A ^ 16 - 3 * α A ^ 12 + 3 * α A ^ 8 - α A ^ 4) * ξ x₀ + (-α A ^ 16 + α A ^ 4) * ξ x₀ *
    X ^ 2) *
    graphValue_negOne_zero (A := A) (x₀ := x₀) +
    ((-2 * α A ^ 17 + 3 * α A ^ 13 - α A ^ 5) * ξ x₀ * X + α A ^ 17 * ξ x₀ * X ^ 3) *
    graphValue_negOne_one (A := A) (x₀ := x₀)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
private theorem band_zero_four :
    α A ^ 17 * bandRelation A x₀ 0 (X ^ 4) =
      (-α A ^ 28 + 3 * α A ^ 24 - 2 * α A ^ 20 - 2 * α A ^ 16 + 3 * α A ^ 12 - α A ^ 8) + (6 *
      α A ^ 28 -
      9 * α A ^ 24 + 2 * α A ^ 20 + α A ^ 8) * X ^ 2 + (-5 * α A ^ 28 + 3 * α A ^ 24) * X ^ 4 +
      α A ^ 28 * X ^ 6 + (α A ^ 26 - 2 * α A ^ 22 - 2 * α A ^ 18 + 8 * α A ^ 14 - 7 * α A ^ 10 + 2 *
      α A ^ 6) * η + (-6 * α A ^ 26 + 6 * α A ^ 22 + 2 * α A ^ 18 - 2 * α A ^ 6) * η * X ^ 2 + (5 *
      α A ^ 26 - 2 * α A ^ 22) * η * X ^ 4 - α A ^ 26 * η * X ^ 6 + (α A ^ 24 - 4 * α A ^ 20 + 6 *
      α A ^ 16 - 4 * α A ^ 12 + α A ^ 8) * η ^ 2 + (-3 * α A ^ 24 + 4 * α A ^ 20 - α A ^ 8) *
      η ^ 2 *
      X ^ 2 + α A ^ 24 * η ^ 2 * X ^ 4 + (-α A ^ 22 + 4 * α A ^ 18 - 6 * α A ^ 14 + 4 * α A ^ 10 -
      α A ^ 6) * η ^ 3 + (3 * α A ^ 22 - 4 * α A ^ 18 + α A ^ 6) * η ^ 3 * X ^ 2 - α A ^ 22 *
      η ^ 3 *
      X ^ 4 + (3 * α A ^ 24 - 8 * α A ^ 20 + 6 * α A ^ 16 - α A ^ 8) * ξ x₀ * X + (-4 *
      α A ^ 24 + 4 *
      α A ^ 20) * ξ x₀ * X ^ 3 + α A ^ 24 * ξ x₀ * X ^ 5 + (3 * α A ^ 26 - 10 * α A ^ 22 + 10 *
      α A ^ 18 -
      5 * α A ^ 10 + 2 * α A ^ 6) * ξ x₀ * η * X + (-4 * α A ^ 26 + 5 * α A ^ 22 - α A ^ 6) *
      ξ x₀ * η *
      X ^ 3 + α A ^ 26 * ξ x₀ * η * X ^ 5 + (-3 * α A ^ 24 + 8 * α A ^ 20 - 6 * α A ^ 16 +
      α A ^ 8) *
      ξ x₀ * η ^ 2 * X + (4 * α A ^ 24 - 4 * α A ^ 20) * ξ x₀ * η ^ 2 * X ^ 3 - α A ^ 24 * ξ x₀ *
      η ^ 2 *
      X ^ 5 + (α A ^ 24 - 4 * α A ^ 20 + 6 * α A ^ 16 - 4 * α A ^ 12 + α A ^ 8) * ξ x₀ ^ 2 + (-3 *
      α A ^ 24 + 4 * α A ^ 20 - α A ^ 8) * ξ x₀ ^ 2 * X ^ 2 + α A ^ 24 * ξ x₀ ^ 2 * X ^ 4 := by
  have hb := band_mul (A := A) (x₀ := x₀) 0 (X ^ 4)
  norm_num at hb
  have h1 := beside_X_fourth (A := A) (x₀ := x₀) (-1) 1
  norm_num at h1
  have h2 := beside_X_fourth (A := A) (x₀ := x₀) (-2) 2
  norm_num at h2
  have h3 := beside_X_fourth (A := A) (x₀ := x₀) (-3) 2
  norm_num at h3
  linear_combination
    α A ^ 16 * hb +
    α A ^ 12 * ξ x₀ * h1 +
    (α A ^ 20 * ξ x₀) * column_five (A := A) (x₀ := x₀) (-1) +
    (4 * α A ^ 18 * ξ x₀) * column_three (A := A) (x₀ := x₀) (-1) +
    (4 * α A ^ 12 * ξ x₀) * column_negOne (A := A) (x₀ := x₀) (-1) +
    (α A ^ 6 * ξ x₀) * column_negThree (A := A) (x₀ := x₀) (-1) +
    α A ^ 12 * α A ^ 2 * h2 +
    (α A ^ 22) * column_six (A := A) (x₀ := x₀) (-2) +
    (4 * α A ^ 20) * column_four (A := A) (x₀ := x₀) (-2) +
    (6 * α A ^ 18) * column_two (A := A) (x₀ := x₀) (-2) +
    (α A ^ 10) * column_negTwo (A := A) (x₀ := x₀) (-2) +
    α A ^ 12 * (-α A) * h3 +
    (-α A ^ 21) * column_six (A := A) (x₀ := x₀) (-3) +
    (-4 * α A ^ 19) * column_four (A := A) (x₀ := x₀) (-3) +
    (-6 * α A ^ 17) * column_two (A := A) (x₀ := x₀) (-3) +
    (-α A ^ 9) * column_negTwo (A := A) (x₀ := x₀) (-3) +
    ((α A ^ 19 - 4 * α A ^ 15 + 6 * α A ^ 11 - 4 * α A ^ 7 + α A ^ 3) + (-3 * α A ^ 19 + 4 *
    α A ^ 15 -
    α A ^ 3) * X ^ 2 + α A ^ 19 * X ^ 4) * graphValue_negThree_zero (A := A) (x₀ := x₀) +
    ((-3 * α A ^ 20 + 8 * α A ^ 16 - 6 * α A ^ 12 + α A ^ 4) * X + (4 * α A ^ 20 - 4 * α A ^ 16) *
    X ^ 3 - α A ^ 20 * X ^ 5) * graphValue_negThree_one (A := A) (x₀ := x₀) +
    ((-α A ^ 22 + 4 * α A ^ 18 - 6 * α A ^ 14 + 4 * α A ^ 10 - α A ^ 6) + (3 * α A ^ 22 - 4 *
    α A ^ 18 +
    α A ^ 6) * X ^ 2 - α A ^ 22 * X ^ 4) * graphValue_negTwo_zero (A := A) (x₀ := x₀) +
    ((3 * α A ^ 23 - 8 * α A ^ 19 + 6 * α A ^ 15 - α A ^ 7) * X + (-4 * α A ^ 23 + 4 * α A ^ 19) *
    X ^ 3 + α A ^ 23 * X ^ 5) * graphValue_negTwo_one (A := A) (x₀ := x₀) +
    ((2 * α A ^ 21 - 4 * α A ^ 17 + 4 * α A ^ 9 - 2 * α A ^ 5) * ξ x₀ * X + (-α A ^ 21 +
    α A ^ 5) * ξ x₀ *
    X ^ 3) * graphValue_negOne_zero (A := A) (x₀ := x₀) +
    ((α A ^ 22 - 4 * α A ^ 18 + 6 * α A ^ 14 - 4 * α A ^ 10 + α A ^ 6) * ξ x₀ + (-3 * α A ^ 22 + 4 *
    α A ^ 18 - α A ^ 6) * ξ x₀ * X ^ 2 + α A ^ 22 * ξ x₀ * X ^ 4) * graphValue_negOne_one (A :=
    A) (x₀
    := x₀)

private theorem stepMeridian (k : ℤ) : meridianValue A x₀ (k + 1) =
    α A ^ 2 * (X * meridianValue A x₀ k - α A ^ 2 * meridianValue A x₀ (k - 1) -
    pairValue x₀ k) := by
  simpa using meridianValue_succ (A := A) (x := x₀) k

private theorem stepMeridianBeside (k : ℤ) (b : ℕ) : α A ^ 2 * meridianBeside A x₀ k (b + 1) =
    α A ^ 4 * meridianBeside A x₀ (k + 1) b + meridianBeside A x₀ (k - 1) b + α A ^ 2 *
    (pairValue x₀ k * X ^ b) := by
  rw [meridianBeside, map_pow, map_pow, map_pow, map_pow]
  linear_combination (α A * C (C (↑A⁻¹ : R)) + 1) * meridianBeside A x₀ (k - 1) b *
    a_mul_inv (A := A)

private theorem pairValue_even (k : ℤ) (h : Even k) : pairValue x₀ k = ξ x₀ ^ 2 + η ^ 2 := by
  simp [pairValue, h]

private theorem pairValue_odd (k : ℤ) (h : ¬ Even k) : pairValue x₀ k = 2 * ξ x₀ * η := by
  simp [pairValue, h, map_mul, map_ofNat]

private theorem meridianValue_negThree :
    α A ^ 2 * meridianValue A x₀ (-3) =
      (-α A ^ 4 - 1) := by
  show α A ^ 2 * loopValue A = _
  simp only [loopValue, map_sub, map_neg, map_pow]
  linear_combination (-(α A * C (C (↑A⁻¹ : R)) + 1)) * a_mul_inv (A := A)

private theorem meridianValue_negTwo :
    meridianValue A x₀ (-2) =
      -α A ^ 4 * X - α A ^ 2 * ξ x₀ * η := by
  simp [meridianValue, latticeSeq_one, map_mul]
  ring

private theorem meridianValue_negOne :
    meridianValue A x₀ (-1) =
      (α A ^ 6 + α A ^ 2) - α A ^ 6 * X ^ 2 - α A ^ 2 * η ^ 2 - α A ^ 4 * ξ x₀ * η * X -
      α A ^ 2 * ξ x₀ ^ 2 := by
  have h := stepMeridian (A := A) (x₀ := x₀) (-2)
  norm_num [pairValue_even (-2) (by decide)] at h
  linear_combination h + α A ^ 2 * X * meridianValue_negTwo (A := A) (x₀ := x₀) -
    α A ^ 2 * meridianValue_negThree (A := A) (x₀ := x₀)

private theorem meridianValue_zero :
    meridianValue A x₀ 0 =
      (2 * α A ^ 8 + α A ^ 4) * X - α A ^ 8 * X ^ 3 - α A ^ 4 * η ^ 2 * X + (α A ^ 6 - 2 *
      α A ^ 2) *
      ξ x₀ * η - α A ^ 6 * ξ x₀ * η * X ^ 2 - α A ^ 4 * ξ x₀ ^ 2 * X := by
  have h := stepMeridian (A := A) (x₀ := x₀) (-1)
  norm_num [pairValue_odd (-1) (by decide)] at h
  linear_combination h + α A ^ 2 * X * meridianValue_negOne (A := A) (x₀ := x₀) -
    α A ^ 4 * meridianValue_negTwo (A := A) (x₀ := x₀)

private theorem meridianValue_one :
    meridianValue A x₀ 1 =
      (-α A ^ 10 - α A ^ 6) + (3 * α A ^ 10 + α A ^ 6) * X ^ 2 - α A ^ 10 * X ^ 4 + (α A ^ 6 -
      α A ^ 2) *
      η ^ 2 - α A ^ 6 * η ^ 2 * X ^ 2 + (2 * α A ^ 8 - 2 * α A ^ 4) * ξ x₀ * η * X - α A ^ 8 *
      ξ x₀ * η *
      X ^ 3 + (α A ^ 6 - α A ^ 2) * ξ x₀ ^ 2 - α A ^ 6 * ξ x₀ ^ 2 * X ^ 2 := by
  have h := stepMeridian (A := A) (x₀ := x₀) 0
  norm_num [pairValue_even 0 (by decide)] at h
  linear_combination h + α A ^ 2 * X * meridianValue_zero (A := A) (x₀ := x₀) -
    α A ^ 4 * meridianValue_negOne (A := A) (x₀ := x₀)

private theorem meridianValue_two :
    meridianValue A x₀ 2 =
      (-3 * α A ^ 12 - 2 * α A ^ 8) * X + (4 * α A ^ 12 + α A ^ 8) * X ^ 3 - α A ^ 12 * X ^ 5 + (2 *
      α A ^ 8 - α A ^ 4) * η ^ 2 * X - α A ^ 8 * η ^ 2 * X ^ 3 + (-α A ^ 10 + 2 * α A ^ 6 - 2 *
      α A ^ 2) * ξ x₀ * η + (3 * α A ^ 10 - 2 * α A ^ 6) * ξ x₀ * η * X ^ 2 - α A ^ 10 * ξ x₀ *
      η * X ^ 4 +
      (2 * α A ^ 8 - α A ^ 4) * ξ x₀ ^ 2 * X - α A ^ 8 * ξ x₀ ^ 2 * X ^ 3 := by
  have h := stepMeridian (A := A) (x₀ := x₀) 1
  norm_num [pairValue_odd 1 (by decide)] at h
  linear_combination h + α A ^ 2 * X * meridianValue_one (A := A) (x₀ := x₀) -
    α A ^ 4 * meridianValue_zero (A := A) (x₀ := x₀)

private theorem meridianValue_three :
    meridianValue A x₀ 3 =
      (α A ^ 14 + α A ^ 10) + (-6 * α A ^ 14 - 3 * α A ^ 10) * X ^ 2 + (5 * α A ^ 14 + α A ^ 10) *
      X ^ 4 - α A ^ 14 * X ^ 6 + (-α A ^ 10 + α A ^ 6 - α A ^ 2) * η ^ 2 + (3 * α A ^ 10 -
      α A ^ 6) *
      η ^ 2 * X ^ 2 - α A ^ 10 * η ^ 2 * X ^ 4 + (-3 * α A ^ 12 + 4 * α A ^ 8 - 2 * α A ^ 4) *
      ξ x₀ *
      η * X + (4 * α A ^ 12 - 2 * α A ^ 8) * ξ x₀ * η * X ^ 3 - α A ^ 12 * ξ x₀ * η * X ^ 5 +
      (-α A ^ 10
      + α A ^ 6 - α A ^ 2) * ξ x₀ ^ 2 + (3 * α A ^ 10 - α A ^ 6) * ξ x₀ ^ 2 * X ^ 2 - α A ^ 10 *
      ξ x₀ ^ 2 *
      X ^ 4 := by
  have h := stepMeridian (A := A) (x₀ := x₀) 2
  norm_num [pairValue_even 2 (by decide)] at h
  linear_combination h + α A ^ 2 * X * meridianValue_two (A := A) (x₀ := x₀) -
    α A ^ 4 * meridianValue_one (A := A) (x₀ := x₀)

private theorem meridianBeside_negTwo_one :
    α A ^ 4 * meridianBeside A x₀ (-2) 1 =
      (α A ^ 12 + α A ^ 8 - α A ^ 4 - 1) - α A ^ 12 * X ^ 2 + (-α A ^ 8 + α A ^ 4) * η ^ 2 -
      α A ^ 10 *
      ξ x₀ * η * X + (-α A ^ 8 + α A ^ 4) * ξ x₀ ^ 2 := by
  have h := stepMeridianBeside (A := A) (x₀ := x₀) (-2) 0
  norm_num [pairValue_even (-2) (by decide), meridianBeside.eq_1] at h
  linear_combination α A ^ 2 * h + α A ^ 6 * meridianValue_negOne (A := A) (x₀ := x₀) +
    meridianValue_negThree (A := A) (x₀ := x₀)

private theorem meridianBeside_negOne_one :
    α A ^ 2 * meridianBeside A x₀ (-1) 1 =
      (2 * α A ^ 12 + α A ^ 8 - α A ^ 4) * X - α A ^ 12 * X ^ 3 - α A ^ 8 * η ^ 2 * X +
      (α A ^ 10 - 2 *
      α A ^ 6 + α A ^ 2) * ξ x₀ * η - α A ^ 10 * ξ x₀ * η * X ^ 2 - α A ^ 8 * ξ x₀ ^ 2 * X := by
  have h := stepMeridianBeside (A := A) (x₀ := x₀) (-1) 0
  norm_num [pairValue_odd (-1) (by decide), meridianBeside.eq_1] at h
  linear_combination h + α A ^ 4 * meridianValue_zero (A := A) (x₀ := x₀) +
    meridianValue_negTwo (A := A) (x₀ := x₀)

private theorem meridianBeside_zero_one :
    α A ^ 2 * meridianBeside A x₀ 0 1 =
      (-α A ^ 14 - α A ^ 10 + α A ^ 6 + α A ^ 2) + (3 * α A ^ 14 + α A ^ 10 - α A ^ 6) * X ^ 2 -
      α A ^ 14 *
      X ^ 4 + (α A ^ 10 - α A ^ 6) * η ^ 2 - α A ^ 10 * η ^ 2 * X ^ 2 + (2 * α A ^ 12 - 2 *
      α A ^ 8 -
      α A ^ 4) * ξ x₀ * η * X - α A ^ 12 * ξ x₀ * η * X ^ 3 + (α A ^ 10 - α A ^ 6) * ξ x₀ ^ 2 -
      α A ^ 10 *
      ξ x₀ ^ 2 * X ^ 2 := by
  have h := stepMeridianBeside (A := A) (x₀ := x₀) 0 0
  norm_num [pairValue_even 0 (by decide), meridianBeside.eq_1] at h
  linear_combination h + α A ^ 4 * meridianValue_one (A := A) (x₀ := x₀) +
    meridianValue_negOne (A := A) (x₀ := x₀)

private theorem meridianBeside_one_one :
    α A ^ 2 * meridianBeside A x₀ 1 1 =
      (-3 * α A ^ 16 - 2 * α A ^ 12 + 2 * α A ^ 8 + α A ^ 4) * X + (4 * α A ^ 16 + α A ^ 12 -
      α A ^ 8) *
      X ^ 3 - α A ^ 16 * X ^ 5 + (2 * α A ^ 12 - α A ^ 8 - α A ^ 4) * η ^ 2 * X - α A ^ 12 * η ^ 2 *
      X ^ 3 + (-α A ^ 14 + 2 * α A ^ 10 - α A ^ 6) * ξ x₀ * η + (3 * α A ^ 14 - 2 * α A ^ 10 -
      α A ^ 6) *
      ξ x₀ * η * X ^ 2 - α A ^ 14 * ξ x₀ * η * X ^ 4 + (2 * α A ^ 12 - α A ^ 8 - α A ^ 4) *
      ξ x₀ ^ 2 * X -
      α A ^ 12 * ξ x₀ ^ 2 * X ^ 3 := by
  have h := stepMeridianBeside (A := A) (x₀ := x₀) 1 0
  norm_num [pairValue_odd 1 (by decide), meridianBeside.eq_1] at h
  linear_combination h + α A ^ 4 * meridianValue_two (A := A) (x₀ := x₀) +
    meridianValue_zero (A := A) (x₀ := x₀)

private theorem meridianBeside_two_one :
    α A ^ 2 * meridianBeside A x₀ 2 1 =
      (α A ^ 18 + α A ^ 14 - α A ^ 10 - α A ^ 6) + (-6 * α A ^ 18 - 3 * α A ^ 14 + 3 * α A ^ 10 +
      α A ^ 6) * X ^ 2 + (5 * α A ^ 18 + α A ^ 14 - α A ^ 10) * X ^ 4 - α A ^ 18 * X ^ 6 +
      (-α A ^ 14 +
      α A ^ 10) * η ^ 2 + (3 * α A ^ 14 - α A ^ 10 - α A ^ 6) * η ^ 2 * X ^ 2 - α A ^ 14 * η ^ 2 *
      X ^ 4 + (-3 * α A ^ 16 + 4 * α A ^ 12 - 2 * α A ^ 4) * ξ x₀ * η * X + (4 * α A ^ 16 - 2 *
      α A ^ 12
      - α A ^ 8) * ξ x₀ * η * X ^ 3 - α A ^ 16 * ξ x₀ * η * X ^ 5 + (-α A ^ 14 + α A ^ 10) *
      ξ x₀ ^ 2 + (3 *
      α A ^ 14 - α A ^ 10 - α A ^ 6) * ξ x₀ ^ 2 * X ^ 2 - α A ^ 14 * ξ x₀ ^ 2 * X ^ 4 := by
  have h := stepMeridianBeside (A := A) (x₀ := x₀) 2 0
  norm_num [pairValue_even 2 (by decide), meridianBeside.eq_1] at h
  linear_combination h + α A ^ 4 * meridianValue_three (A := A) (x₀ := x₀) +
    meridianValue_one (A := A) (x₀ := x₀)

private theorem meridianBeside_negOne_two :
    α A ^ 6 * meridianBeside A x₀ (-1) 2 =
      (-α A ^ 20 - α A ^ 16 + 2 * α A ^ 12 + 2 * α A ^ 8 - α A ^ 4 - 1) + (3 * α A ^ 20 +
      α A ^ 16 - 2 *
      α A ^ 12) * X ^ 2 - α A ^ 20 * X ^ 4 + (α A ^ 16 - α A ^ 12 - α A ^ 8 + α A ^ 4) * η ^ 2 -
      α A ^ 16 * η ^ 2 * X ^ 2 + (2 * α A ^ 18 - 2 * α A ^ 14 - 2 * α A ^ 10 + 2 * α A ^ 6) *
      ξ x₀ * η *
      X - α A ^ 18 * ξ x₀ * η * X ^ 3 + (α A ^ 16 - α A ^ 12 - α A ^ 8 + α A ^ 4) * ξ x₀ ^ 2 -
      α A ^ 16 *
      ξ x₀ ^ 2 * X ^ 2 := by
  have h := stepMeridianBeside (A := A) (x₀ := x₀) (-1) 1
  norm_num [pairValue_odd (-1) (by decide), meridianBeside.eq_1] at h
  linear_combination α A ^ 4 * h + α A ^ 6 * meridianBeside_zero_one (A := A) (x₀ := x₀) +
    meridianBeside_negTwo_one (A := A) (x₀ := x₀)

private theorem meridianBeside_zero_two :
    α A ^ 4 * meridianBeside A x₀ 0 2 =
      (-3 * α A ^ 20 - 2 * α A ^ 16 + 4 * α A ^ 12 + 2 * α A ^ 8 - α A ^ 4) * X + (4 * α A ^ 20 +
      α A ^ 16 - 2 * α A ^ 12) * X ^ 3 - α A ^ 20 * X ^ 5 + (2 * α A ^ 16 - α A ^ 12 - 2 * α A ^ 8 +
      α A ^ 4) * η ^ 2 * X - α A ^ 16 * η ^ 2 * X ^ 3 + (-α A ^ 18 + 2 * α A ^ 14 - 2 * α A ^ 6 +
      α A ^ 2) * ξ x₀ * η + (3 * α A ^ 18 - 2 * α A ^ 14 - 2 * α A ^ 10) * ξ x₀ * η * X ^ 2 -
      α A ^ 18 *
      ξ x₀ * η * X ^ 4 + (2 * α A ^ 16 - α A ^ 12 - 2 * α A ^ 8 + α A ^ 4) * ξ x₀ ^ 2 * X -
      α A ^ 16 *
      ξ x₀ ^ 2 * X ^ 3 := by
  have h := stepMeridianBeside (A := A) (x₀ := x₀) 0 1
  norm_num [pairValue_even 0 (by decide), meridianBeside.eq_1] at h
  linear_combination α A ^ 2 * h + α A ^ 4 * meridianBeside_one_one (A := A) (x₀ := x₀) +
    meridianBeside_negOne_one (A := A) (x₀ := x₀)

private theorem meridianBeside_one_two :
    α A ^ 4 * meridianBeside A x₀ 1 2 =
      (α A ^ 22 + α A ^ 18 - 2 * α A ^ 14 - 2 * α A ^ 10 + α A ^ 6 + α A ^ 2) + (-6 * α A ^ 22 - 3 *
      α A ^ 18 + 6 * α A ^ 14 + 2 * α A ^ 10 - α A ^ 6) * X ^ 2 + (5 * α A ^ 22 + α A ^ 18 - 2 *
      α A ^ 14) * X ^ 4 - α A ^ 22 * X ^ 6 + (-α A ^ 18 + α A ^ 14 + α A ^ 10 - α A ^ 6) *
      η ^ 2 + (3 *
      α A ^ 18 - α A ^ 14 - 2 * α A ^ 10) * η ^ 2 * X ^ 2 - α A ^ 18 * η ^ 2 * X ^ 4 + (-3 *
      α A ^ 20
      + 4 * α A ^ 16 + 2 * α A ^ 12 - 4 * α A ^ 8 + α A ^ 4) * ξ x₀ * η * X + (4 * α A ^ 20 - 2 *
      α A ^ 16
      - 2 * α A ^ 12) * ξ x₀ * η * X ^ 3 - α A ^ 20 * ξ x₀ * η * X ^ 5 + (-α A ^ 18 + α A ^ 14 +
      α A ^ 10 -
      α A ^ 6) * ξ x₀ ^ 2 + (3 * α A ^ 18 - α A ^ 14 - 2 * α A ^ 10) * ξ x₀ ^ 2 * X ^ 2 - α A ^ 18 *
      ξ x₀ ^ 2 * X ^ 4 := by
  have h := stepMeridianBeside (A := A) (x₀ := x₀) 1 1
  norm_num [pairValue_odd 1 (by decide), meridianBeside.eq_1] at h
  linear_combination α A ^ 2 * h + α A ^ 4 * meridianBeside_two_one (A := A) (x₀ := x₀) +
    meridianBeside_zero_one (A := A) (x₀ := x₀)

private theorem meridianBeside_zero_three :
    α A ^ 8 * meridianBeside A x₀ 0 3 =
      (α A ^ 28 + α A ^ 24 - 3 * α A ^ 20 - 3 * α A ^ 16 + 3 * α A ^ 12 + 3 * α A ^ 8 - α A ^ 4 -
      1) +
      (-6 * α A ^ 28 - 3 * α A ^ 24 + 9 * α A ^ 20 + 3 * α A ^ 16 - 3 * α A ^ 12) * X ^ 2 + (5 *
      α A ^ 28 + α A ^ 24 - 3 * α A ^ 20) * X ^ 4 - α A ^ 28 * X ^ 6 + (-α A ^ 24 + α A ^ 20 + 2 *
      α A ^ 16 - 2 * α A ^ 12 - α A ^ 8 + α A ^ 4) * η ^ 2 + (3 * α A ^ 24 - α A ^ 20 - 3 *
      α A ^ 16 +
      α A ^ 8) * η ^ 2 * X ^ 2 - α A ^ 24 * η ^ 2 * X ^ 4 + (-3 * α A ^ 26 + 4 * α A ^ 22 + 4 *
      α A ^ 18 - 6 * α A ^ 14 - α A ^ 10 + 2 * α A ^ 6) * ξ x₀ * η * X + (4 * α A ^ 26 - 2 *
      α A ^ 22 -
      3 * α A ^ 18) * ξ x₀ * η * X ^ 3 - α A ^ 26 * ξ x₀ * η * X ^ 5 + (-α A ^ 24 + α A ^ 20 +
      2 * α A ^ 16
      - 2 * α A ^ 12 - α A ^ 8 + α A ^ 4) * ξ x₀ ^ 2 + (3 * α A ^ 24 - α A ^ 20 - 3 * α A ^ 16 +
      α A ^ 8) *
      ξ x₀ ^ 2 * X ^ 2 - α A ^ 24 * ξ x₀ ^ 2 * X ^ 4 := by
  have h := stepMeridianBeside (A := A) (x₀ := x₀) 0 2
  norm_num [pairValue_even 0 (by decide), meridianBeside.eq_1] at h
  linear_combination α A ^ 6 * h + α A ^ 6 * meridianBeside_one_two (A := A) (x₀ := x₀) +
    meridianBeside_negOne_two (A := A) (x₀ := x₀)

theorem bandRelation_row_zero_negOne :
    α A ^ 11 * bandRelation A x₀ (-1)
      1 =
      ofColumns
        ![C ((-↑A ^ 11 - ↑A ^ 7) : R) + C (((-↑A ^ 13 - 2 * ↑A ^ 9) + ↑A ^ 9 * x₀ ^ 2) : R) * X +
          C ((↑A ^ 11 + 3 * ↑A ^ 7) : R) * X ^ 2 + C ((↑A ^ 9) : R) * X ^ 3 +
          C ((-↑A ^ 7) : R) * X ^ 4,
          C ((2 * ↑A ^ 9 * x₀) : R) * X + C ((↑A ^ 11 * x₀) : R) * X ^ 2 +
          C ((-↑A ^ 9 * x₀) : R) * X ^ 3,
          C ((↑A ^ 11) : R) + C ((↑A ^ 13) : R) * X + C ((-↑A ^ 11) : R) * X ^ 2] := by
  simp [ofColumns, Fin.sum_univ_three, map_ofNat]
  linear_combination
    (1) * band_negOne_zero (A := A) (x₀ := x₀)

theorem bandRelation_row_zero_zero :
    α A ^ 9 * bandRelation A x₀ 0
      1 =
      ofColumns
        ![C (((-↑A ^ 12 - ↑A ^ 8) + ↑A ^ 8 * x₀ ^ 2) : R) + C ((↑A ^ 10 + 2 * ↑A ^ 6) : R) * X +
          C ((↑A ^ 8) : R) * X ^ 2 + C ((-↑A ^ 6) : R) * X ^ 3,
          C ((↑A ^ 8 * x₀) : R) + C ((↑A ^ 10 * x₀) : R) * X + C ((-↑A ^ 8 * x₀) : R) * X ^ 2,
          C ((↑A ^ 12) : R) + C ((-↑A ^ 10) : R) * X] := by
  simp [ofColumns, Fin.sum_univ_three, map_ofNat]
  linear_combination
    (1) * band_zero_zero (A := A) (x₀ := x₀)

theorem bandRelation_row_three_negOne :
    α A ^ 12 * bandRelation A x₀ (-1)
      ((A : R) ^ 8 • X ^ 3 - (2 * (A : R) ^ 8 - (A : R) ^ 4 - 1) • X) =
      ofColumns
        ![C (((↑A ^ 22 - ↑A ^ 18 - ↑A ^ 14) * x₀ + ↑A ^ 14 * x₀ ^ 3) : R) +
          C (((-2 * ↑A ^ 16 + ↑A ^ 12) * x₀ + ↑A ^ 16 * x₀ ^ 3) : R) * X,
          C (((↑A ^ 18 + ↑A ^ 14 + ↑A ^ 10) + (-3 * ↑A ^ 18 - ↑A ^ 14) * x₀ ^ 2 + ↑A ^ 18 *
          x₀ ^ 4) : R) +
          C (((-↑A ^ 20 + ↑A ^ 12) - ↑A ^ 12 * x₀ ^ 2) : R) * X + C ((-↑A ^ 10) : R) * X ^ 2,
          C ((-↑A ^ 22 * x₀) : R)] +
      C (C (((-↑A ^ 14 + ↑A ^ 10 - ↑A ^ 6) + ↑A ^ 14 * x₀ ^ 2) : R) +
         C ((↑A ^ 12 - ↑A ^ 8) : R) * X + C ((-↑A ^ 10 + ↑A ^ 6) : R) * X ^ 2) *
        meridianRelation A x₀ 0 +
      C (C ((-↑A ^ 12 * x₀) : R) * X) *
        meridianRelation A x₀ 1 +
      C (C ((-↑A ^ 10) : R) + C ((-↑A ^ 12) : R) * X + C ((↑A ^ 10) : R) * X ^ 2) *
        meridianRelation A x₀ 2 := by
  simp only [meridianRelation, meridianBeside.eq_1, map_sub, map_smul]
  simp [ofColumns, Fin.sum_univ_three, map_ofNat]
  simp only [Algebra.smul_def, Polynomial.algebraMap_apply, Polynomial.algebraMap_eq,
    map_pow, map_sub, map_mul, map_ofNat, map_one]
  linear_combination
    (α A ^ 4) * band_negOne_three (A := A) (x₀ := x₀) +
    ((-2 * α A ^ 8 + α A ^ 4 + 1)) * band_negOne_one (A := A) (x₀ := x₀) +
    ((α A ^ 14 - α A ^ 10 + α A ^ 6) + (-α A ^ 12 + α A ^ 8) * η + (α A ^ 10 - α A ^ 6) * η ^ 2 -
    α A ^ 14 * ξ x₀ ^ 2) * meridianValue_zero (A := A) (x₀ := x₀) +
    (α A ^ 10 * ξ x₀ * η) * meridianBeside_zero_one (A := A) (x₀ := x₀) +
    (α A ^ 6 + α A ^ 8 * η - α A ^ 6 * η ^ 2) * meridianBeside_zero_two (A := A) (x₀ := x₀)

theorem bandRelation_row_three_zero :
    α A ^ 10 * bandRelation A x₀ 0
      ((A : R) ^ 8 • X ^ 3 - (2 * (A : R) ^ 8 - (A : R) ^ 4 - 1) • X) =
      ofColumns
        ![C (((-2 * ↑A ^ 19 + ↑A ^ 11) * x₀ + (↑A ^ 19 - ↑A ^ 15) * x₀ ^ 3) : R) +
          C (((↑A ^ 21 - 2 * ↑A ^ 17) * x₀) : R) * X,
          C (((↑A ^ 19 + ↑A ^ 15 + ↑A ^ 11) + (-↑A ^ 19 - ↑A ^ 11) * x₀ ^ 2) : R) +
          C (((↑A ^ 17 - ↑A ^ 9) - ↑A ^ 17 * x₀ ^ 2) : R) * X + C ((-↑A ^ 19) : R) * X ^ 2,
          C ((2 * ↑A ^ 19 * x₀ - ↑A ^ 19 * x₀ ^ 3) : R) + C ((-↑A ^ 21 * x₀) : R) * X] +
      C (C ((-↑A ^ 15 + ↑A ^ 11 - ↑A ^ 7) : R) + C ((-↑A ^ 9 + ↑A ^ 5) : R) * X) *
        meridianRelation A x₀ 0 +
      C (C ((-↑A ^ 11 * x₀) : R)) *
        meridianRelation A x₀ 1 +
      C (C ((-↑A ^ 11) : R) + C ((↑A ^ 9) : R) * X) *
        meridianRelation A x₀ 2 := by
  simp only [meridianRelation, meridianBeside.eq_1, map_sub, map_smul]
  simp [ofColumns, Fin.sum_univ_three, map_ofNat]
  simp only [Algebra.smul_def, Polynomial.algebraMap_apply, Polynomial.algebraMap_eq,
    map_pow, map_sub, map_mul, map_ofNat, map_one]
  linear_combination
    (α A ^ 4) * band_zero_three (A := A) (x₀ := x₀) +
    ((-2 * α A ^ 8 + α A ^ 4 + 1)) * band_zero_one (A := A) (x₀ := x₀) +
    ((α A ^ 15 - α A ^ 11 + α A ^ 7) + (α A ^ 9 - α A ^ 5) * η) * meridianValue_zero (A := A) (x₀ :=
    x₀) +
    (α A ^ 9 * ξ x₀) * meridianBeside_zero_one (A := A) (x₀ := x₀) +
    (α A ^ 7 - α A ^ 5 * η) * meridianBeside_zero_two (A := A) (x₀ := x₀)

theorem bandRelation_row_four_negOne :
    α A ^ 11 * bandRelation A x₀ (-1)
      ((A : R) ^ 12 • X ^ 4 - (2 * (A : R) ^ 12 - 3 * (A : R) ^ 8 + 1) • 1) =
      ofColumns
        ![C (((-4 * ↑A ^ 23 + ↑A ^ 19 + 4 * ↑A ^ 15 - ↑A ^ 3) + (6 * ↑A ^ 23 - 5 * ↑A ^ 19
          - ↑A ^ 11 + ↑A ^ 7) * x₀ ^ 2 + (-↑A ^ 23 + ↑A ^ 19) * x₀ ^ 4) : R) +
          C (((↑A ^ 25 - 4 * ↑A ^ 21 + 4 * ↑A ^ 17 - ↑A ^ 13 + ↑A ^ 9 - ↑A ^ 5) + (-↑A ^ 25
          + 2 * ↑A ^ 21 - 3 * ↑A ^ 17 + 2 * ↑A ^ 13 + ↑A ^ 5) * x₀ ^ 2) : R) * X +
          C (((3 * ↑A ^ 19 - 4 * ↑A ^ 15 + ↑A ^ 11 - ↑A ^ 7 + ↑A ^ 3) + (-3 * ↑A ^ 19 +
          ↑A ^ 15 + ↑A ^ 11 + ↑A ^ 7) * x₀ ^ 2) : R) * X ^ 2,
          C (((-5 * ↑A ^ 23 + ↑A ^ 11) * x₀ + (↑A ^ 23 + ↑A ^ 15) * x₀ ^ 3) : R) +
          C (((↑A ^ 21 - ↑A ^ 17 - ↑A ^ 9) * x₀ + (-2 * ↑A ^ 21 + ↑A ^ 17 + ↑A ^ 13 +
          ↑A ^ 9) * x₀ ^ 3) : R) * X +
          C ((↑A ^ 23 * x₀) : R) * X ^ 2,
          C (((4 * ↑A ^ 23 - ↑A ^ 19) + (-6 * ↑A ^ 23 + ↑A ^ 19 + ↑A ^ 11) * x₀ ^ 2 +
          ↑A ^ 23 * x₀ ^ 4) : R) +
          C (((-↑A ^ 25 + ↑A ^ 13) + (↑A ^ 25 - ↑A ^ 13) * x₀ ^ 2) : R) * X +
          C ((-↑A ^ 11) : R) * X ^ 2] +
      C (C ((↑A ^ 19 * x₀) : R) + C (((-3 * ↑A ^ 17 + 2 * ↑A ^ 13 + ↑A ^ 5) * x₀) : R) * X) *
        meridianRelation A x₀ 0 +
      C (C (((-4 * ↑A ^ 15 + 3 * ↑A ^ 11) + ↑A ^ 15 * x₀ ^ 2) : R) +
         C ((-3 * ↑A ^ 17 + 3 * ↑A ^ 13) : R) * X + C ((3 * ↑A ^ 15 - 3 * ↑A ^ 11) : R) * X ^ 2) *
        meridianRelation A x₀ 1 +
      C (C ((-↑A ^ 13 * x₀) : R) * X) *
        meridianRelation A x₀ 2 +
      C (C ((-↑A ^ 11) : R) + C ((-↑A ^ 13) : R) * X + C ((↑A ^ 11) : R) * X ^ 2) *
        meridianRelation A x₀ 3 := by
  simp only [meridianRelation, meridianBeside.eq_1, map_sub, map_smul]
  simp [ofColumns, Fin.sum_univ_three, map_ofNat]
  simp only [Algebra.smul_def, Polynomial.algebraMap_apply, Polynomial.algebraMap_eq,
    map_pow, map_add, map_sub, map_mul, map_ofNat, map_one]
  linear_combination
    (α A ^ 4) * band_negOne_four (A := A) (x₀ := x₀) +
    ((-2 * α A ^ 12 + 3 * α A ^ 8 - 1)) * band_negOne_zero (A := A) (x₀ := x₀) +
    (-α A ^ 19 * ξ x₀ + (3 * α A ^ 17 - 2 * α A ^ 13 - α A ^ 5) * ξ x₀ * η) *
    meridianValue_zero (A := A)
    (x₀ := x₀) +
    ((4 * α A ^ 13 - 3 * α A ^ 9) + (3 * α A ^ 15 - 3 * α A ^ 11) * η + (-3 * α A ^ 13 + 3 *
    α A ^ 9) *
    η ^ 2 - α A ^ 13 * ξ x₀ ^ 2) * meridianBeside_zero_one (A := A) (x₀ := x₀) +
    (α A ^ 9 * ξ x₀ * η) * meridianBeside_zero_two (A := A) (x₀ := x₀) +
    (α A ^ 3 + α A ^ 5 * η - α A ^ 3 * η ^ 2) * meridianBeside_zero_three (A := A) (x₀ := x₀)

theorem bandRelation_row_four_zero :
    α A ^ 9 * bandRelation A x₀ 0
      ((A : R) ^ 12 • X ^ 4 - (2 * (A : R) ^ 12 - 3 * (A : R) ^ 8 + 1) • 1) =
      ofColumns
        ![C (((-4 * ↑A ^ 24 + ↑A ^ 20 + 4 * ↑A ^ 16 - ↑A ^ 4) + (↑A ^ 24 - ↑A ^ 20 - 5 *
          ↑A ^ 16 + 2 * ↑A ^ 12 + ↑A ^ 4) * x₀ ^ 2 + ↑A ^ 16 * x₀ ^ 4) : R) +
          C (((-↑A ^ 22 + 4 * ↑A ^ 18 - 4 * ↑A ^ 14 + ↑A ^ 10 - ↑A ^ 6 + ↑A ^ 2) + (3 *
          ↑A ^ 22 - 7 * ↑A ^ 18 + ↑A ^ 14 + ↑A ^ 10 + ↑A ^ 6) * x₀ ^ 2 + (-↑A ^ 22 + 2 *
          ↑A ^ 18) * x₀ ^ 4) : R) * X +
          C (((↑A ^ 24 - ↑A ^ 20) + (-↑A ^ 24 + 2 * ↑A ^ 20) * x₀ ^ 2) : R) * X ^ 2,
          C (((9 * ↑A ^ 20 - ↑A ^ 16 - ↑A ^ 12 - 2 * ↑A ^ 8) * x₀ + (-7 * ↑A ^ 20 + ↑A ^ 12
          + ↑A ^ 8) * x₀ ^ 3 + ↑A ^ 20 * x₀ ^ 5) : R) +
          C (((-3 * ↑A ^ 22 - ↑A ^ 18) * x₀ + ↑A ^ 22 * x₀ ^ 3) : R) * X +
          C ((-2 * ↑A ^ 20 * x₀ + ↑A ^ 20 * x₀ ^ 3) : R) * X ^ 2 + C ((↑A ^ 22 * x₀) : R) * X ^ 3,
          C (((4 * ↑A ^ 24 - ↑A ^ 20) + (-↑A ^ 24 - ↑A ^ 12) * x₀ ^ 2) : R) +
          C (((↑A ^ 22 - ↑A ^ 10) - 3 * ↑A ^ 22 * x₀ ^ 2 + ↑A ^ 22 * x₀ ^ 4) : R) * X +
          C ((-↑A ^ 24 + ↑A ^ 24 * x₀ ^ 2) : R) * X ^ 2] +
      C (C (((-5 * ↑A ^ 16 + 2 * ↑A ^ 12 + ↑A ^ 4) * x₀ + ↑A ^ 16 * x₀ ^ 3) : R) +
         C ((↑A ^ 18 * x₀) : R) * X) *
        meridianRelation A x₀ 0 +
      C (C ((-4 * ↑A ^ 16 + 3 * ↑A ^ 12) : R) + C ((3 * ↑A ^ 14 - 3 * ↑A ^ 10) : R) * X) *
        meridianRelation A x₀ 1 +
      C (C ((-↑A ^ 12 * x₀) : R)) *
        meridianRelation A x₀ 2 +
      C (C ((-↑A ^ 12) : R) + C ((↑A ^ 10) : R) * X) *
        meridianRelation A x₀ 3 := by
  simp only [meridianRelation, meridianBeside.eq_1, map_sub, map_smul]
  simp [ofColumns, Fin.sum_univ_three, map_ofNat]
  simp only [Algebra.smul_def, Polynomial.algebraMap_apply, Polynomial.algebraMap_eq,
    map_pow, map_add, map_sub, map_mul, map_ofNat, map_one]
  linear_combination
    (α A ^ 4) * band_zero_four (A := A) (x₀ := x₀) +
    ((-2 * α A ^ 12 + 3 * α A ^ 8 - 1)) * band_zero_zero (A := A) (x₀ := x₀) +
    ((5 * α A ^ 16 - 2 * α A ^ 12 - α A ^ 4) * ξ x₀ - α A ^ 18 * ξ x₀ * η - α A ^ 16 * ξ x₀ ^ 3) *
    meridianValue_zero (A := A) (x₀ := x₀) +
    ((4 * α A ^ 14 - 3 * α A ^ 10) + (-3 * α A ^ 12 + 3 * α A ^ 8) * η) * meridianBeside_zero_one
    (A := A) (x₀ := x₀) +
    (α A ^ 8 * ξ x₀) * meridianBeside_zero_two (A := A) (x₀ := x₀) +
    (α A ^ 4 - α A ^ 2 * η) * meridianBeside_zero_three (A := A) (x₀ := x₀)


import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.PolygonWord
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Rotation

/-!
# Vectors turned round the vertical

Turning the horizontal coordinates is linear, adds up angles and moves the first coordinate by at
most the angle times the size; a vector of space is turned by turning its horizontal part.

## Main definitions

* `Canon.Skein.RibbonLevel.turnVector`: a vector with its horizontal part turned.
-/

noncomputable section

open Real

namespace Canon.Skein.RibbonLevel

/-- A vector with its horizontal part turned `θ` times clockwise. -/
def turnVector (θ : ℝ) (v : Point) : Point :=
  !₂[(rotate (2 * π * θ) (planeCoords v)).1, v 1, (rotate (2 * π * θ) (planeCoords v)).2]

@[simp]
theorem planeCoords_turnVector (θ : ℝ) (v : Point) :
    planeCoords (turnVector θ v) = rotate (2 * π * θ) (planeCoords v) := by
  simp [planeCoords, turnVector]

@[simp]
theorem turnVector_apply_one (θ : ℝ) (v : Point) : turnVector θ v 1 = v 1 := by simp [turnVector]

/-- Whole turns change nothing. -/
theorem turnVector_intCast (m : ℤ) (v : Point) : turnVector m v = v := by
  have e : (2 * π * m : ℝ) = m * (2 * π) := by ring
  ext i
  fin_cases i <;> simp [turnVector, rotate, planeCoords, e, cos_int_mul_two_pi,
    sin_periodic.int_mul_eq m]

/-- Turning is continuous in the angle and the vector. -/
@[fun_prop]
theorem continuous_turnVector : Continuous fun x : ℝ × Point => turnVector x.1 x.2 := by
  unfold turnVector rotate planeCoords
  fun_prop

/-- No turn changes nothing. -/
@[simp]
theorem turnVector_zero (v : Point) : turnVector 0 v = v := by
  simpa using turnVector_intCast 0 v

/-- Turning is linear. -/
theorem rotate_combo (φ a b : ℝ) (p q : ℝ × ℝ) :
    rotate φ (a • p + b • q) = a • rotate φ p + b • rotate φ q := by
  ext <;> simp only [rotate, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> ring

/-- A turn back and a turn make the turn by the difference. -/
theorem rotate_back (s b : ℝ) (p : ℝ × ℝ) :
    rotate (-(2 * π * s)) (rotate (2 * π * b) p) = rotate (2 * π * (b - s)) p := by
  rw [show 2 * π * (b - s) = 2 * π * b + -(2 * π * s) by ring]
  ext <;> simp only [rotate, cos_add, sin_add] <;> ring

/-- Turning commutes with taking away a multiple of a difference. -/
theorem rotate_sub_smul (φ a : ℝ) (p q q' : ℝ × ℝ) :
    rotate φ (p - a • (q - q')) = rotate φ p - a • (rotate φ q - rotate φ q') := by
  ext <;> simp only [rotate, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> ring

/-- A small turn moves the first coordinate by at most the angle times the size. -/
theorem abs_rotate_fst_sub_le {φ : ℝ} (hφ : |φ| ≤ 1 / 2) (p : ℝ × ℝ) :
    |(rotate φ p).1 - p.1| ≤ |φ| * (|p.1| + |p.2|) := by
  have hc : |cos φ - 1| ≤ |φ| := by
    have := one_sub_sq_div_two_le_cos (x := φ)
    rw [abs_of_nonpos (by linarith [cos_le_one φ])]
    nlinarith [sq_abs φ, abs_nonneg φ]
  have h : |p.1 * (cos φ - 1)| ≤ |p.1| * |φ| ∧ |p.2 * sin φ| ≤ |p.2| * |φ| := by
    rw [abs_mul, abs_mul]
    exact ⟨mul_le_mul_of_nonneg_left hc (abs_nonneg _),
      mul_le_mul_of_nonneg_left abs_sin_le_abs (abs_nonneg _)⟩
  rw [show (rotate φ p).1 - p.1 = p.1 * (cos φ - 1) + p.2 * sin φ by simp only [rotate]; ring]
  linarith [abs_add_le (p.1 * (cos φ - 1)) (p.2 * sin φ), h.1, h.2]

end Canon.Skein.RibbonLevel

end

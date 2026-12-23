import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The quadratic commutation relation from resolved products

If both products of `c` with `d`, and of `c` with one of the two resolutions `e` of `c * d`, are
resolved with the coefficients `a` and `b = a⁻¹`, and `d` returns among the resolutions of `c * e`,
then `c² d - (a² + b²) c d c + d c²` is a multiple of `d` up to a remainder that commutes with `c`.
-/

namespace Canon.QuantumCommutation

variable {R K : Type*} [CommRing R] [Ring K] [Algebra R K] {a b : R} {c d e f x : K}

/-- Without remainders the relation is exact. -/
theorem sq_mul_add_mul_sq_eq (hab : a * b = 1) (hcd : c * d = a • e + b • f)
    (hdc : d * c = a • f + b • e) (hce : c * e = a • x + b • d) (hec : e * c = a • d + b • x) :
    c ^ 2 * d - (a * a + b * b) • (c * d * c) + d * c ^ 2 = -(a * a - b * b) ^ 2 • d := by
  have hu : a • (c * d) - b • (d * c) = (a * a - b * b) • e := by rw [hcd, hdc]; module
  have he : b • (c * e) - a • (e * c) = (b * b - a * a) • d := by rw [hce, hec]; module
  have h := congrArg (fun y => b • (c * y) - a • (y * c)) hu
  simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul] at h
  rw [smul_comm b (a * a - b * b), smul_comm a (a * a - b * b), ← smul_sub, he] at h
  rw [sq, sq, mul_assoc c c d, ← mul_assoc d c c]
  simp only [smul_sub, smul_smul, mul_comm b a, hab, one_smul, ← mul_assoc c d c] at h
  linear_combination (norm := module) h

/-- With remainders commuting with `c`, the difference of the two sides commutes with `c`. -/
theorem commute_sq_mul_add_mul_sq {z₀ z₁ z₂ z₃ : K} (hab : a * b = 1)
    (hcd : c * d = a • e + b • f + z₀) (hdc : d * c = a • f + b • e + z₁)
    (hce : c * e = a • x + b • d + z₂) (hec : e * c = a • d + b • x + z₃)
    (h₀ : Commute c z₀) (h₁ : Commute c z₁) (h₂ : Commute c z₂) (h₃ : Commute c z₃) :
    Commute c
      (c ^ 2 * d - (a * a + b * b) • (c * d * c) + d * c ^ 2 + (a * a - b * b) ^ 2 • d) := by
  have hu : a • (c * d) - b • (d * c) = (a * a - b * b) • e + (a • z₀ - b • z₁) := by
    rw [hcd, hdc]; module
  have he : b • (c * e) - a • (e * c) = (b * b - a * a) • d + (b • z₂ - a • z₃) := by
    rw [hce, hec]; module
  set w := a • z₀ - b • z₁
  have hw : Commute c w := (h₀.smul_right a).sub_right (h₁.smul_right b)
  have h := congrArg (fun y => b • (c * y) - a • (y * c)) hu
  simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_add, add_mul] at h
  have key : c ^ 2 * d - (a * a + b * b) • (c * d * c) + d * c ^ 2 + (a * a - b * b) ^ 2 • d =
      (a * a - b * b) • (b • z₂ - a • z₃) + (b • (c * w) - a • (w * c)) := by
    rw [sq (a * a - b * b), sq c, mul_assoc c c d, ← mul_assoc d c c]
    simp only [smul_sub, smul_smul, mul_comm b a, hab, one_smul, ← mul_assoc c d c] at h
    linear_combination (norm := module) h + (a * a - b * b) • he
  rw [key]
  refine ((h₂.smul_right b).sub_right (h₃.smul_right a) |>.smul_right _).add_right ?_
  exact (((Commute.refl c).mul_right hw).smul_right b).sub_right
    ((hw.mul_right (Commute.refl c)).smul_right a)

end Canon.QuantumCommutation

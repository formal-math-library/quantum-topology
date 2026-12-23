import Canon.Published2.ColouredBurau.IntersectionForm
import Canon.Published3.Burau.SquierForm
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# Tests for Squier's form

The form is written out for two elements and at `t = -1`. Over every ring, the matrix of free
derivatives of a generator of the braid group carries the form of the old values to that of the new
ones. If all elements are equal, the Burau matrix preserves the form. On the reduced Burau
representation, it is Squier's tridiagonal matrix.
-/

namespace Published3

open Matrix

namespace SquierFormTest

variable {R : Type*}

/-- The form of two invertible elements. -/
theorem squierForm_two [Ring R] (a b : Rˣ) : squierForm ![a, b] =
    !![1 - ((a⁻¹ : Rˣ) : R), (1 - a) * (1 - (b⁻¹ : Rˣ)); 0, 1 - (b⁻¹ : Rˣ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The form at `t = -1`. -/
theorem squierForm_neg_one : squierForm ![(-1 : ℤˣ), -1, -1] = !![2, 4, 4; 0, 2, 4; 0, 0, 2] := by
  decide

/-- The form is the triangular matrix with `1` above the diagonal and `(1 - aᵢ)⁻¹` on it, after its
rows are multiplied by `1 - aᵢ` and its columns by `1 - aⱼ⁻¹`. -/
theorem squierForm_eq_mul [Ring R] {n : ℕ} (a u : Fin n → Rˣ) (h : ∀ i, (u i : R) = 1 - a i)
    (i j : Fin n) : squierForm a i j =
      (1 - a i) * (if i < j then 1 else if i = j then ↑(u i)⁻¹ else 0) * (1 - ↑(a j)⁻¹) := by
  rw [← h]
  simp only [squierForm, Matrix.of_apply, ← h]
  split_ifs with h₁ h₂
  · rw [mul_one]
  · rw [Units.mul_inv, one_mul, h₂]
  · rw [mul_zero, zero_mul]

/-- A generator of the braid group acts on the free group by `(x₁, x₂) ↦ (x₁ x₂ x₁⁻¹, x₁)`. Its
matrix of free derivatives carries the form of the old values of the generators to the form of the
new ones. The ring need not be commutative. -/
theorem fox_mul_squierForm [Ring R] (a b : Rˣ) :
    !![1 - ((a * b * a⁻¹ : Rˣ) : R), (a : R); 1, 0] * squierForm ![a, b] *
        !![1 - ((a * b⁻¹ * a⁻¹ : Rˣ) : R), 1; (a⁻¹ : Rˣ), 0] =
      squierForm ![a * b * a⁻¹, a] := by
  rw [squierForm_two, squierForm_two, Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_sub, sub_mul, add_mul, mul_assoc]
  all_goals noncomm_ring

/-- The Burau matrix of the generator for two strands preserves the form. -/
theorem burau_mul_squierForm [CommRing R] (t : Rˣ) :
    !![1 - (t : R), t; 1, 0] * squierForm ![t, t] * !![1 - ((t⁻¹ : Rˣ) : R), 1; (t⁻¹ : Rˣ), 0] =
      squierForm ![t, t] := by
  have h : (t : R) * ((t⁻¹ : Rˣ) : R) = 1 := t.mul_inv
  rw [squierForm_two, Matrix.mul_fin_two, Matrix.mul_fin_two]
  refine congrArg Matrix.of (congrArg₂ (fun x y => ![x, y]) (congrArg₂ (fun x y => ![x, y]) ?_ ?_)
    (congrArg₂ (fun x y => ![x, y]) ?_ ?_))
  · linear_combination (1 - ((t⁻¹ : Rˣ) : R)) * t * h
  · ring
  · linear_combination -(1 - ((t⁻¹ : Rˣ) : R)) * h
  · ring

/-- With the elements in the opposite order, and rows and columns too, the form is the intersection
form of the disc with coloured punctures, which the coloured Burau representation preserves. -/
theorem squierForm_rev [CommRing R] {n : ℕ} (c : Fin n → Rˣ) :
    (squierForm (c ∘ Fin.rev)).submatrix Fin.rev Fin.rev =
      Published2.ColouredBurau.intersectionForm c := by
  ext i j
  simp only [squierForm, Published2.ColouredBurau.intersectionForm, submatrix_apply, of_apply,
    Function.comp_apply, Fin.rev_rev, Fin.rev_lt_rev, Fin.rev_inj]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.ne, h.not_gt]
  · simp
  · simp [h, h.ne', h.not_gt]

/-- The form on the rows `sⁱ (eᵢ - eᵢ₊₁)`, which span the reduced Burau representation, for
`t = s²`: it is `s - s⁻¹` times Squier's matrix. -/
theorem squierForm_reduced [CommRing R] (s : Rˣ) {n : ℕ} (i j : Fin n) :
    let Ω := squierForm fun _ : Fin (n + 1) => s ^ 2
    (s : R) ^ (i : ℕ) * ((s⁻¹ : Rˣ) : R) ^ (j : ℕ) *
        (Ω i.castSucc j.castSucc - Ω i.castSucc j.succ - Ω i.succ j.castSucc + Ω i.succ j.succ) =
      (s - (s⁻¹ : Rˣ)) * if i = j then (s : R) + (s⁻¹ : Rˣ) else
        if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 := by
  have h : (s : R) * ((s⁻¹ : Rˣ) : R) = 1 := s.mul_inv
  have hs : ∀ m : ℕ, (s : R) ^ m * ((s⁻¹ : Rˣ) : R) ^ m = 1 := fun m => by
    rw [← mul_pow, h, one_pow]
  have hΩ : ∀ a b : Fin (n + 1), squierForm (fun _ => s ^ 2) a b =
      if (a : ℕ) < b then (1 - (s : R) ^ 2) * (1 - ((s⁻¹ : Rˣ) : R) ^ 2) else
        if (a : ℕ) = b then 1 - ((s⁻¹ : Rˣ) : R) ^ 2 else 0 := fun a b => by
    have h1 : ((s ^ 2)⁻¹ : Rˣ) = (s⁻¹ ^ 2 : Rˣ) := (inv_pow s 2).symm
    simp only [squierForm, Matrix.of_apply, h1, Units.val_pow_eq_pow_val, Fin.ext_iff]
    rfl
  simp only [hΩ, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
  generalize ((s⁻¹ : Rˣ) : R) = v at h hs
  obtain hij | hij | hij | hij | hij : (i : ℕ) + 1 < j ∨ (i : ℕ) + 1 = j ∨ (i : ℕ) = j ∨
      (j : ℕ) + 1 = i ∨ (j : ℕ) + 1 < i := by omega
  · rw [if_pos (by omega), if_pos (by omega), if_pos hij, if_pos (by omega), if_neg (by omega),
      if_neg (by omega)]
    ring
  · simp only [← hij]
    simp [add_assoc]
    linear_combination -(v * s ^ 2 * (1 - v ^ 2)) * hs i + (v * (s * v + 1) - s) * h
  · simp [hij]
    linear_combination (1 - v ^ 2) * (1 + s ^ 2) * hs j - (s * v + 1) * h
  · simp [← hij, add_assoc]
    linear_combination -(s * (1 - v ^ 2)) * hs j + v * h
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]
    ring

end SquierFormTest

end Published3

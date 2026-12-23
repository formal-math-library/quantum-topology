/-
Tests for the tropicalisation of a basic mutation.
-/
import Canon.Cluster.DonaldsonThomas
import Canon.Published2.Cluster.TropicalMutation
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Tests for the tropicalisation of a basic mutation

* The value of every character at the image of a vector is the tropical value of its pullback.
* The two cases of the transformation `T k`.  It is bijective, but not additive, and the one for the
  mutated seed leads back up to a linear map.
* In the coordinates of the mutated seed it is the tropical mutation of the coordinates.
* For type `A₂` five mutations give a rotation of the plane.
-/

namespace Published2.TropicalMutation.Tests

variable {N : Type*} [AddCommGroup N] (n : N) (m : N →+ ℤ) (x : N)

/-- Property: a character `f` has at the image of `x` the value at `x` of its pullback
`z ^ f * (1 + z ^ m) ^ f n`, read with the maximum as sum and the sum as product. -/
theorem apply_basic (f : N →+ ℤ) : f (basic n m x) = f x + f n * max 0 (m x) := by
  simp [basic, max_comm, mul_comm]

/-- Property: the transformation is determined by the values of the characters, for a lattice
`N`. -/
theorem eq_basic_of_apply (hN : ∀ y : N, (∀ f : N →+ ℤ, f y = 0) → y = 0) {y : N}
    (h : ∀ f : N →+ ℤ, f y = f x + f n * max 0 (m x)) : y = basic n m x :=
  sub_eq_zero.1 (hN _ fun f => by rw [map_sub, apply_basic, h, sub_self])

/-- Value: on the half-space where `m` is not negative it is the shear along `n`. -/
theorem basic_of_nonneg (h : 0 ≤ m x) : basic n m x = x + m x • n := by
  rw [basic, max_eq_left h]

/-- Value: on the other half-space it is the identity. -/
theorem basic_of_nonpos (h : m x ≤ 0) : basic n m x = x := by
  rw [basic, max_eq_right h, zero_smul, add_zero]

/-- Property: for a character that vanishes on `n` the transformation is bijective. -/
theorem basic_bijective (h : m n = 0) : Function.Bijective (basic n m) := by
  have key : ∀ n : N, m n = 0 → ∀ x, basic (-n) m (basic n m x) = x := fun n h x => by
    simp [basic, h]
  refine Function.bijective_iff_has_inverse.2 ⟨basic (-n) m, key n h, fun x => ?_⟩
  simpa using key (-n) (by simpa using h) x

/-- Property: the transformation of the mutated seed, which has `-n` and `-m` at the same index,
leads back up to the shear along `n`. -/
theorem basic_neg_basic (h : m n = 0) : basic (-n) (-m) (basic n m x) = x + m x • n := by
  rcases le_total 0 (m x) with hx | hx <;> simp [basic, h, hx]

/-- Failure: the transformation is not additive unless `m` or the multiples of `n` vanish. -/
theorem basic_not_additive (h : m x • n ≠ 0) :
    basic n m x + basic n m (-x) ≠ basic n m (x + -x) := by
  intro e
  rcases le_total 0 (m x) with hx | hx <;> simp [basic, hx] at e <;> exact h e

/-- Link: let the matrix `ε` of a seed be skew-symmetric in the row and the column of `k`.  With the
coordinates of the mutated seed on the right the transformation, for the row of `k` and the `k`-th
coordinate, is the tropical mutation of the coordinates. -/
theorem tropicalXMutation_eq {I : Type*} [DecidableEq I] (ε : Matrix I I ℤ) (k : I)
    (h : ∀ i, ε i k = -ε k i) (x : I → ℤ) :
    Cluster.tropicalXMutation ε.transpose k x = fun i =>
      let y := basic (ε k) (Pi.evalAddMonoidHom _ k) x
      if i = k then -y k else y i + max (ε i k) 0 * y k := by
  have h0 : ε k k = 0 := by have := h k; omega
  funext i
  by_cases hi : i = k
  · subst hi
    simp [Cluster.tropicalXMutation, basic, h0]
  · simp only [Cluster.tropicalXMutation, hi, if_false, basic, Pi.add_apply, Pi.smul_apply, h0,
      smul_eq_mul, mul_zero, add_zero, Pi.evalAddMonoidHom_apply, Matrix.transpose_apply, h i]
    rcases lt_trichotomy (ε k i) 0 with e | e | e
    · rcases le_total (x k) 0 with h' | h' <;>
        simp [Int.sign_eq_neg_one_of_neg e, e.le, h'] <;> ring
    · simp [e]
    · rcases le_total (x k) 0 with h' | h' <;> simp [Int.sign_eq_one_of_pos e, e.le, h']
      ring

/-- Value: on the plane, for the vector `(0, 1)` and the first coordinate. -/
theorem basic_value :
    basic (0, 1) (AddMonoidHom.fst ℤ ℤ) (2, 5) = (2, 7) ∧
      basic (0, 1) (AddMonoidHom.fst ℤ ℤ) (-2, 5) = (-2, 5) := by
  decide

/-- Property: the pentagon.  The transformations of five mutations that alternate between the two
indices of a seed of type `A₂` give a rotation of the plane. -/
theorem pentagon (x : ℤ × ℤ) :
    basic (0, 1) (.fst ℤ ℤ) (basic (1, 0) (-.snd ℤ ℤ) (basic (0, -1) (-.fst ℤ ℤ)
      (basic (-1, 0) (.snd ℤ ℤ) (basic (0, 1) (.fst ℤ ℤ) x)))) = (-x.2, x.1) := by
  obtain ⟨a, b⟩ := x
  simp only [basic, AddMonoidHom.coe_fst, AddMonoidHom.coe_snd, AddMonoidHom.neg_apply, Prod.mk_add_mk,
    Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, mul_neg, add_zero, Prod.mk.injEq]
  omega

end Published2.TropicalMutation.Tests

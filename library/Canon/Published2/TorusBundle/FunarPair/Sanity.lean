import Canon.Published2.TorusBundle.FunarPair
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD

/-!
# Tests of Funar's pair of matrices

The two matrices have the properties for which the source lists them: they are hyperbolic, their
images in `SL(2, ℤ/m)` are conjugate for every `m ≥ 1`, and over the integers the first one is
conjugate neither to the second one nor to its inverse.

A matrix that carries `A` to `B` has the columns `(x, z)` and `(5x + 9z, 9x + 16z)`, so its
determinant is `9x² + 11xz - 9z²`. This form takes the coprime squares `9` and `49`, so it takes
the value `1` modulo every `m`; but it does not take the values `±1`.
-/

namespace Published2.TorusBundle.FunarPairSanity

open scoped MatrixGroups

/-- Both matrices have the trace `443`, so they are hyperbolic. -/
theorem trace_eq : (funarA : Matrix (Fin 2) (Fin 2) ℤ).trace = 443 ∧
    (funarB : Matrix (Fin 2) (Fin 2) ℤ).trace = 443 := by
  constructor <;> simp [funarA, funarB, Matrix.trace_fin_two]

/-- The form of the determinants takes the value `1` modulo every positive integer. -/
theorem exists_form_eq_one {m : ℕ} (hm : m ≠ 0) :
    ∃ x z : ZMod m, 9 * x ^ 2 + 11 * x * z - 9 * z ^ 2 = 1 := by
  obtain ⟨k, n, hn, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm 3 (by norm_num)
  have h3 : IsCoprime (3 : ℤ) n :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hn)
  have h7 : IsCoprime (7 : ℤ) (3 ^ k) := IsCoprime.pow_right ⟨1, -2, by norm_num⟩
  obtain ⟨u, v, huv⟩ := h3.pow_left (m := k)
  obtain ⟨b, s, hb⟩ := h3
  obtain ⟨a, t, ha⟩ := h7
  have h0 : (3 : ZMod (3 ^ k * n)) ^ k * n = 0 := by exact_mod_cast ZMod.natCast_self (3 ^ k * n)
  have ha' := congrArg (Int.cast : ℤ → ZMod (3 ^ k * n)) ha
  have hb' := congrArg (Int.cast : ℤ → ZMod (3 ^ k * n)) hb
  have huv' := congrArg (Int.cast : ℤ → ZMod (3 ^ k * n)) huv
  push_cast at ha' hb' huv'
  generalize (3 : ZMod (3 ^ k * n)) ^ k = N at *
  have h₁ : v * n * (u * N) = (0 : ZMod (3 ^ k * n)) := by linear_combination v * u * h0
  have h₂ : 7 * a * (v * n) = (v * n : ZMod (3 ^ k * n)) := by
    linear_combination v * n * ha' - t * v * h0
  have h₃ : 3 * b * (u * N) = (u * N : ZMod (3 ^ k * n)) := by
    linear_combination u * N * hb' - s * u * h0
  refine ⟨2 * a * (v * n) + b * (u * N), a * (v * n), ?_⟩
  linear_combination (47 * a * b - 2) * h₁ + (7 * a * (v * n) + v * n) * h₂ +
    (3 * b * (u * N) + u * N) * h₃ + (u * N + v * n + 1) * huv'

/-- The images of the two matrices in `SL(2, ℤ/m)` are conjugate, for every `m ≥ 1`. -/
theorem isConj_mod {m : ℕ} (hm : m ≠ 0) :
    IsConj (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod m)) funarA)
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod m)) funarB) := by
  obtain ⟨x, z, h⟩ := exists_form_eq_one hm
  have hdet : (!![x, 5 * x + 9 * z; z, 9 * x + 16 * z]).det = 1 := by
    rw [Matrix.det_fin_two_of, ← h]
    ring
  let P : SL(2, ZMod m) := ⟨_, hdet⟩
  refine isConj_iff.mpr ⟨P, mul_inv_eq_iff_eq_mul.mpr (Subtype.ext ?_)⟩
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.map_apply_coe, Matrix.SpecialLinearGroup.map_apply_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P, funarA, funarB, Matrix.mul_apply] <;> ring

/-- The form of the determinants does not take the values `±1`: the matrix `(5, 9; 9, 16)` and its
inverse preserve the form up to sign, and at a shortest solution neither of them gives a shorter
one, which leaves only vectors of length at most `1`. -/
theorem form_sq_ne_one (x z : ℤ) : (9 * x ^ 2 + 11 * x * z - 9 * z ^ 2) ^ 2 ≠ 1 := by
  induction h : (x ^ 2 + z ^ 2).toNat using Nat.strong_induction_on generalizing x z with
  | _ n ih =>
    intro hf
    subst h
    have hx := sq_nonneg x
    have hz := sq_nonneg z
    have hq : (x ^ 2 + z ^ 2) ^ 2 + (5 * x ^ 2 + 18 * x * z + 16 * z ^ 2) *
        (21 * (x ^ 2 + z ^ 2) - (5 * x ^ 2 + 18 * x * z + 16 * z ^ 2)) = 1 := by
      rw [← hf]; ring
    by_cases h₁ : 5 * x ^ 2 + 18 * x * z + 16 * z ^ 2 < 0
    · refine ih _ ?_ (5 * x + 9 * z) (9 * x + 16 * z) rfl (by rw [← hf]; ring)
      have : (5 * x + 9 * z) ^ 2 + (9 * x + 16 * z) ^ 2 < x ^ 2 + z ^ 2 := by linarith
      have := sq_nonneg (5 * x + 9 * z)
      have := sq_nonneg (9 * x + 16 * z)
      omega
    by_cases h₂ : 21 * (x ^ 2 + z ^ 2) < 5 * x ^ 2 + 18 * x * z + 16 * z ^ 2
    · refine ih _ ?_ (-16 * x + 9 * z) (9 * x - 5 * z) rfl (by rw [← hf]; ring)
      have : (-16 * x + 9 * z) ^ 2 + (9 * x - 5 * z) ^ 2 < x ^ 2 + z ^ 2 := by linarith
      have := sq_nonneg (-16 * x + 9 * z)
      have := sq_nonneg (9 * x - 5 * z)
      omega
    have h₃ : (x ^ 2 + z ^ 2) ^ 2 ≤ 1 := by
      linarith [mul_nonneg (not_lt.mp h₁) (sub_nonneg.mpr (not_lt.mp h₂))]
    have h₄ : x ^ 2 + z ^ 2 ≤ 1 := by nlinarith
    have hx₁ : x ^ 2 ≤ 1 := by linarith
    have hz₁ : z ^ 2 ≤ 1 := by linarith
    obtain ⟨_, _⟩ := abs_le.mp ((sq_le_one_iff_abs_le_one x).mp hx₁)
    obtain ⟨_, _⟩ := abs_le.mp ((sq_le_one_iff_abs_le_one z).mp hz₁)
    interval_cases x <;> interval_cases z <;> omega

/-- Over the integers `A` is conjugate neither to `B` nor to `B⁻¹`, not even by a matrix of
determinant `-1`. -/
theorem not_isConj : ¬IsConj (funarA : GL (Fin 2) ℤ) funarB ∧
    ¬IsConj (funarA : GL (Fin 2) ℤ) (funarB⁻¹ : SL(2, ℤ)) := by
  have key (C : SL(2, ℤ)) (h : IsConj (funarA : GL (Fin 2) ℤ) C) :
      ∃ P : Matrix (Fin 2) (Fin 2) ℤ, P.det ^ 2 = 1 ∧ P * !![1, 21; 21, 442] = C.1 * P := by
    obtain ⟨P, hP⟩ := isConj_iff.mp h
    exact ⟨P.1, sq_eq_one_iff.mpr (Int.isUnit_iff.mp (P.isUnit.map Matrix.detMonoidHom)),
      congrArg Units.val (mul_inv_eq_iff_eq_mul.mp hP)⟩
  constructor <;> intro h <;> obtain ⟨P, hP, hA⟩ := key _ h <;>
    have h₁ := congrFun (congrFun hA 0) 0 <;>
    have h₂ := congrFun (congrFun hA 1) 0 <;>
    rw [P.det_fin_two] at hP
  · simp [funarB, Matrix.mul_apply] at h₁ h₂
    refine form_sq_ne_one (P 0 0) (P 1 0) ?_
    rw [← hP, show P 0 1 = 5 * P 0 0 + 9 * P 1 0 by omega,
      show P 1 1 = 9 * P 0 0 + 16 * P 1 0 by omega]
    ring
  · rw [show (funarB⁻¹).1 = !![337, -189; -189, 106] from Matrix.adjugate_fin_two_of ..] at h₁ h₂
    simp [Matrix.mul_apply] at h₁ h₂
    refine form_sq_ne_one (P 0 0) (P 1 0) ?_
    rw [← hP, show P 0 1 = 16 * P 0 0 - 9 * P 1 0 by omega,
      show P 1 1 = 5 * P 1 0 - 9 * P 0 0 by omega]
    ring

end Published2.TorusBundle.FunarPairSanity

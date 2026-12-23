import Canon.Other.Proofs.Lemmas.Skein.Torus.Independence
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The pairing of the powers of a longitude with the meridians

Under a space form at a parameter of infinite order in a domain only the zero polynomial in the
longitude pairs to zero with all threaded curves.
-/

noncomputable section

open Polynomial

namespace Canon.Skein.Torus

open Vacuum

variable {R : Type*} [CommRing R] {A : Rˣ} {φ : SkeinAlgebra orientation R A →ₗ[R] R}

/-- A space form on a threaded curve stacked on a power of the longitude. -/
lemma IsSpaceForm.apply_mul_pow (hφ : IsSpaceForm φ) (n : ℕ) (v : ℤ × ℤ) :
    φ (threaded A v.1 v.2 * threaded A 1 0 ^ n) =
      symm A v ((symm A (1, 0) ^ n : Module.End R (ℤ → R)) (qInt (A ^ 2))) 1 := by
  induction n generalizing v with
  | zero => simpa using hφ.apply_threaded v
  | succ n ih =>
    rw [pow_succ' (threaded A 1 0), ← mul_assoc, threaded_mul_threaded_pair A v (1, 0), add_mul,
      smul_mul_assoc, smul_mul_assoc, map_add, map_smul, map_smul, ih, ih,
      pow_succ' (symm A (1, 0) : Module.End R (ℤ → R)), Module.End.mul_apply, symm_symm]
    rfl

/-- A space form on a threaded curve stacked on a polynomial in the longitude. -/
lemma IsSpaceForm.apply_mul_aeval (hφ : IsSpaceForm φ) (P : R[X]) (v : ℤ × ℤ) :
    φ (threaded A v.1 v.2 * aeval (threaded A 1 0) P) =
      symm A v (aeval (symm A (1, 0) : Module.End R (ℤ → R)) P (qInt (A ^ 2))) 1 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [map_add, mul_add, hP, hQ, LinearMap.add_apply, Pi.add_apply]
  | monomial n r =>
    simp only [aeval_monomial, ← Algebra.smul_def, mul_smul_comm, map_smul, hφ.apply_mul_pow,
      LinearMap.smul_apply, map_smul, Pi.smul_apply]

/-- A polynomial in the symmetric longitude acts diagonally on sequences. -/
lemma aeval_symm_longitude (P : R[X]) (f : ℤ → R) (n : ℤ) :
    aeval (symm A (1, 0) : Module.End R (ℤ → R)) P f n =
      P.eval (-((A ^ (-(2 * n)) : Rˣ) : R) - ((A ^ (2 * n) : Rˣ) : R)) * f n := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp [map_add, hP, hQ, add_mul]
  | monomial k r =>
    simp only [aeval_monomial, ← Algebra.smul_def, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul, eval_monomial, mul_assoc]
    congr 1
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, symm_longitude_apply, ih, pow_succ]
      simp only [zpow_one, Units.val_mul, Units.val_neg, Units.val_one, mul_one]
      ring

/-- Only the zero polynomial in the longitude is orthogonal to all threaded curves. -/
theorem IsSpaceForm.eq_zero_of_aeval [IsDomain R] (hφ : IsSpaceForm φ)
    (hA : ∀ n : ℕ, 0 < n → A ^ n ≠ 1) (h2 : (2 : R) ≠ 0) {P : R[X]}
    (h : ∀ y, φ (y * aeval (threaded A 1 0) P) = 0) : P = 0 := by
  set g := aeval (symm A (1, 0) : Module.End R (ℤ → R)) P (qInt (A ^ 2)) with hg
  have hpair : ∀ m : ℕ, g (1 + m) + g (1 - m) = 0 := fun m => by
    have e := (hφ.apply_mul_aeval P (0, (m : ℤ))).symm.trans (h _)
    rw [symm_apply, ← hg] at e
    simp only [factor, Prod.fst_neg, Prod.snd_neg, neg_zero, zero_mul, mul_zero, sub_zero,
      zero_add, zpow_zero, mul_one] at e
    rw [show ((-1 : Rˣ) ^ (-(m : ℤ))) = (-1) ^ (m : ℤ) by rw [← inv_zpow', inv_neg, inv_one],
      ← mul_add] at e
    exact (mul_eq_zero.1 e).resolve_left (Units.ne_zero _)
  have hodd : ∀ n, g (-n) = -g n := fun n => by
    rw [hg, aeval_symm_longitude, aeval_symm_longitude, qInt_neg, mul_neg,
      show -(2 * -n) = 2 * n by ring, show 2 * -n = -(2 * n) by ring]
    ring_nf
  have hzero : ∀ n : ℕ, g n = 0 := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simp [hg, aeval_symm_longitude, qInt_sq_zero]
    | one =>
      have e := hpair 0
      simp only [Nat.cast_zero, add_zero, sub_zero, ← two_mul] at e
      exact (mul_eq_zero.1 e).resolve_left h2
    | more n ih _ =>
      have e := hpair (n + 1)
      rw [show (1 : ℤ) - ((n + 1 : ℕ) : ℤ) = -(n : ℤ) by push_cast; ring, hodd, ih, neg_zero,
        add_zero] at e
      rw [← e]
      congr 1
      push_cast
      ring
  refine Polynomial.eq_zero_of_infinite_isRoot P (Set.Infinite.mono ?_
    (Set.infinite_range_of_injective (f := fun n : ℕ =>
      -((A ^ (-(2 * ((n : ℤ) + 1))) : Rˣ) : R) - ((A ^ (2 * ((n : ℤ) + 1)) : Rˣ) : R)) ?_))
  · rintro _ ⟨n, rfl⟩
    have e := hzero (n + 1)
    rw [hg, aeval_symm_longitude] at e
    push_cast at e
    exact (mul_eq_zero.1 e).resolve_right (qInt_sq_ne_zero hA (by omega))
  · intro i j e
    simp only at e
    set a := 2 * ((i : ℤ) + 1) with ha
    set b := 2 * ((j : ℤ) + 1) with hb
    have e' : ((A ^ a : Rˣ) : R) - ((A ^ b : Rˣ) : R) =
        ((A ^ (-b) : Rˣ) : R) - ((A ^ (-a) : Rˣ) : R) := by linear_combination -e
    have f : (((A ^ a : Rˣ) : R) - ((A ^ b : Rˣ) : R)) *
        (1 - ((A ^ (-(a + b)) : Rˣ) : R)) = 0 := by
      have g₁ : ((A ^ a : Rˣ) : R) * ((A ^ (-(a + b)) : Rˣ) : R) = ((A ^ (-b) : Rˣ) : R) := by
        rw [← Units.val_mul, ← zpow_add]; ring_nf
      have g₂ : ((A ^ b : Rˣ) : R) * ((A ^ (-(a + b)) : Rˣ) : R) = ((A ^ (-a) : Rˣ) : R) := by
        rw [← Units.val_mul, ← zpow_add]; ring_nf
      linear_combination e' - g₁ + g₂
    rcases mul_eq_zero.1 f with f | f
    · have := zpow_injective_of_ne_one hA (Units.ext (sub_eq_zero.1 f))
      omega
    · have := zpow_injective_of_ne_one hA (a₁ := -(a + b)) (a₂ := 0)
        (Units.ext (by simpa using (sub_eq_zero.1 f).symm))
      omega

end Canon.Skein.Torus

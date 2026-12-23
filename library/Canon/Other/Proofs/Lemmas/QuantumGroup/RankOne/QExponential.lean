import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The finite q-exponential of rank one

The truncated series `∑ c n • w ^ n` with `c (n + 1) * (1 + p + ⋯ + p ^ n) = δ * c n`, in a ring
where `δ` is nilpotent enough that `c` vanishes from some degree on. It is multiplicative on
`p`-commuting elements and intertwines the two coproducts of a generator of quantum `sl₂`.
-/

namespace Canon.RankOneQExponential

open Finset

variable {S : Type*} [CommRing S] {R : Type*} [Ring R] [Algebra S R]

/-- The sum `1 + p + ⋯ + p ^ (m - 1)`. -/
def geom (p : S) (m : ℕ) : S := ∑ i ∈ range m, p ^ i

theorem geom_succ (p : S) (m : ℕ) : geom p (m + 1) = p * geom p m + 1 := by
  simp [geom, geom_sum_succ]

theorem geom_succ' (p : S) (m : ℕ) : geom p (m + 1) = geom p m + p ^ m := by
  simp [geom, sum_range_succ]

theorem geom_add (p : S) (m n : ℕ) : geom p (m + n) = geom p m + p ^ m * geom p n := by
  simp [geom, sum_range_add, pow_add, mul_sum]

theorem geom_inv {p p' : S} (h : p * p' = 1) (n : ℕ) :
    geom p' (n + 1) = p' ^ n * geom p (n + 1) := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom_succ' p' (n + 1), ih, geom_succ p (n + 1)]
    linear_combination (-geom p (n + 1) * p' ^ n) * h

variable (p δ : S) (c : ℕ → S) (N : ℕ)

/-- The truncated q-exponential. -/
def qexp (w : R) : R := ∑ n ∈ range N, c n • w ^ n

variable {p δ c N}

theorem pow_comm_of_comm {x y : R} (h : y * x = p • (x * y)) (n : ℕ) :
    y * x ^ n = p ^ n • (x ^ n * y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ x, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul,
      ← mul_assoc, ← pow_succ]

theorem smul_add_pow (hc : ∀ n, c (n + 1) * geom p (n + 1) = δ * c n) (h0 : c 0 = 1)
    (hg : ∀ n, IsUnit (geom p (n + 1))) {x y : R} (h : y * x = p • (x * y)) (n : ℕ) :
    c n • (x + y) ^ n = ∑ a ∈ antidiagonal n, (c a.1 * c a.2) • (x ^ a.1 * y ^ a.2) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    obtain ⟨u, hu⟩ := (hg n).exists_left_inv
    have hcn : c (n + 1) = u * δ * c n := by linear_combination u * hc n - c (n + 1) * hu
    rw [hcn, mul_smul (u * δ), pow_succ' (x + y), ← mul_smul_comm, ih]
    simp only [mul_sum, smul_sum, mul_smul_comm, smul_smul, add_mul, smul_add, sum_add_distrib]
    have e₁ : ∀ a : ℕ × ℕ, u * δ * (c a.1 * c a.2) = u * c (a.1 + 1) * c a.2 * geom p (a.1 + 1) :=
      fun a ↦ by linear_combination (-u * c a.2) * hc a.1
    have e₂ : ∀ a : ℕ × ℕ, u * δ * (c a.1 * c a.2) = u * c a.1 * c (a.2 + 1) * geom p (a.2 + 1) :=
      fun a ↦ by linear_combination (-u * c a.1) * hc a.2
    have hy : ∀ a : ℕ × ℕ, y * (x ^ a.1 * y ^ a.2) = p ^ a.1 • (x ^ a.1 * y ^ (a.2 + 1)) :=
        fun a ↦ by
      rw [← mul_assoc, pow_comm_of_comm h, smul_mul_assoc, mul_assoc, ← pow_succ']
    let T : ℕ × ℕ → R := fun a ↦ (u * c a.1 * c a.2 * geom p a.1) • (x ^ a.1 * y ^ a.2)
    let U : ℕ × ℕ → R := fun a ↦
      (u * c a.1 * c a.2 * (p ^ a.1 * geom p a.2)) • (x ^ a.1 * y ^ a.2)
    have h₁ : ∑ a ∈ antidiagonal n, (u * δ * (c a.1 * c a.2)) • (x * (x ^ a.1 * y ^ a.2)) =
        ∑ a ∈ antidiagonal (n + 1), T a := by
      rw [Nat.antidiagonal_succ, sum_cons, sum_map]
      simp only [T, geom, range_zero, sum_empty, mul_zero, zero_smul, zero_add]
      exact sum_congr rfl fun a _ ↦ by simp [← mul_assoc, ← pow_succ', e₁, geom]
    have h₂ : ∑ a ∈ antidiagonal n, (u * δ * (c a.1 * c a.2)) • (y * (x ^ a.1 * y ^ a.2)) =
        ∑ a ∈ antidiagonal (n + 1), U a := by
      rw [Nat.antidiagonal_succ', sum_cons, sum_map]
      simp only [U, geom, range_zero, sum_empty, mul_zero, zero_smul, zero_add]
      exact sum_congr rfl fun a _ ↦ by
        rw [hy, smul_smul, e₂]
        simp [geom, mul_assoc, mul_comm, mul_left_comm]
    rw [h₁, h₂, ← sum_add_distrib]
    refine sum_congr rfl fun a ha ↦ ?_
    rw [mem_antidiagonal] at ha
    rw [← add_smul]
    congr 1
    have := geom_add p a.1 a.2
    rw [ha] at this
    linear_combination (-u * c a.1 * c a.2) * this + c a.1 * c a.2 * hu

theorem qexp_add (hc : ∀ n, c (n + 1) * geom p (n + 1) = δ * c n) (h0 : c 0 = 1)
    (hg : ∀ n, IsUnit (geom p (n + 1))) (hN : ∀ n, N ≤ n → ∀ z : R, c n • z = 0) {x y : R}
    (h : y * x = p • (x * y)) : qexp c N (x + y) = qexp c N x * qexp c N y := by
  have hl : qexp c N (x + y) = ∑ n ∈ range (N + N), c n • (x + y) ^ n :=
    sum_subset (range_subset_range.2 (Nat.le_add_right N N)) fun n _ hn ↦
      hN n (by simpa using hn) _
  have hr : qexp c N x * qexp c N y =
      ∑ a ∈ range N ×ˢ range N, (c a.1 * c a.2) • (x ^ a.1 * y ^ a.2) := by
    simp only [qexp, sum_mul_sum, sum_product, mul_smul_comm, smul_mul_assoc, smul_smul]
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by rw [mul_comm]
  rw [hl, hr]
  simp only [smul_add_pow hc h0 hg h, sum_sigma']
  refine sum_bij_ne_zero (fun a _ _ ↦ a.2) ?_ ?_ ?_ (fun a _ _ ↦ rfl)
  · rintro ⟨n, a, b⟩ _ hne
    simp only [mem_product, mem_range]
    constructor <;> by_contra hh <;> apply hne
    · rw [mul_comm, mul_smul, hN _ (not_lt.1 hh), smul_zero]
    · rw [mul_smul, hN _ (not_lt.1 hh), smul_zero]
  · rintro ⟨n, a⟩ h₁ _ ⟨m, b⟩ h₂ _ rfl
    simp only [mem_sigma, mem_antidiagonal] at h₁ h₂
    obtain rfl : n = m := h₁.2.symm.trans h₂.2
    rfl
  · rintro ⟨a, b⟩ hab hne
    simp only [mem_product, mem_range] at hab
    exact ⟨⟨a + b, a, b⟩, mem_sigma.2 ⟨mem_range.2 (show a + b < N + N by omega),
        mem_antidiagonal.2 rfl⟩, hne, rfl⟩

theorem smul_commutator_pow {Z Y L L' : R} {p' : S} (hL : L * Y = p • (Y * L))
    (hL' : L' * Y = p' • (Y * L')) (hd : δ • (Z * Y - Y * Z) = L - L') (n : ℕ) :
    δ • (Z * Y ^ (n + 1) - Y ^ (n + 1) * Z) =
      geom p (n + 1) • (Y ^ n * L) - geom p' (n + 1) • (Y ^ n * L') := by
  induction n with
  | zero => simpa [geom] using hd
  | succ n ih =>
    have e : Z * Y ^ (n + 2) - Y ^ (n + 2) * Z =
        (Z * Y ^ (n + 1) - Y ^ (n + 1) * Z) * Y + Y ^ (n + 1) * (Z * Y - Y * Z) := by
      simp [pow_succ, sub_mul, mul_sub, mul_assoc]
    rw [e, smul_add, ← smul_mul_assoc, ih, ← mul_smul_comm δ (Y ^ (n + 1)), hd, geom_succ p (n + 1),
      geom_succ p' (n + 1), sub_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc (Y ^ n), hL,
      mul_assoc (Y ^ n), hL', mul_smul_comm, mul_smul_comm, ← mul_assoc, ← mul_assoc, ← pow_succ,
      mul_sub, smul_smul, smul_smul]
    module

theorem qexp_intertwine (hc : ∀ n, c (n + 1) * geom p (n + 1) = δ * c n)
    (hg : ∀ n, IsUnit (geom p (n + 1))) {p' : S} (hp : p * p' = 1)
    {X Y Z L L' : R} (hN : c N • X ^ N = 0) (hXY : Commute X Y) (hXZ : Commute X Z)
    (hXL' : Commute X L')
    (hL : L * Y = p • (Y * L))
    (hL' : L' * Y = p' • (Y * L')) (hd : δ • (Z * Y - Y * Z) = L - L') :
    (Z + X * L') * qexp c N (X * Y) = qexp c N (X * Y) * (X * L + Z) := by
  have step : ∀ n, c (n + 1) • (Z * Y ^ (n + 1) - Y ^ (n + 1) * Z) =
      c n • (Y ^ n * L - L' * Y ^ n) := fun n ↦ by
    obtain ⟨u, hu⟩ := (hg n).exists_left_inv
    have hcn : c (n + 1) = u * c n * δ := by linear_combination u * hc n - c (n + 1) * hu
    rw [hcn, mul_smul (u * c n), smul_commutator_pow hL hL' hd, pow_comm_of_comm hL', geom_inv hp,
      smul_sub, smul_sub, smul_smul, smul_smul, smul_smul]
    congr 2
    · linear_combination c n * hu
    · linear_combination p' ^ n * c n * hu
  have key : Z * qexp c N (X * Y) - qexp c N (X * Y) * Z =
      qexp c N (X * Y) * (X * L) - X * L' * qexp c N (X * Y) := by
    simp only [qexp, mul_sum, sum_mul, ← sum_sub_distrib, mul_smul_comm, smul_mul_assoc, ← smul_sub]
    have l : ∀ n, Z * (X * Y) ^ n - (X * Y) ^ n * Z = X ^ n * (Z * Y ^ n - Y ^ n * Z) := fun n ↦ by
      rw [hXY.mul_pow, mul_sub, ← mul_assoc, ← (hXZ.pow_left n).eq, mul_assoc, mul_assoc]
    have r : ∀ n, (X * Y) ^ n * (X * L) - X * L' * (X * Y) ^ n =
        X ^ (n + 1) * (Y ^ n * L - L' * Y ^ n) := fun n ↦ by
      rw [hXY.mul_pow, mul_sub, mul_assoc X, ← mul_assoc L', ← (hXL'.pow_left n).eq,
        mul_assoc (X ^ n) L', ← mul_assoc X, ← pow_succ', mul_assoc (X ^ n), ← mul_assoc (Y ^ n),
        ← (hXY.pow_right n).eq, mul_assoc X, ← mul_assoc (X ^ n), ← pow_succ]
    simp only [l, r]
    rcases N with _ | M
    · simp
    rw [sum_range_succ', sum_range_succ _ M]
    have hM : c M • (X ^ (M + 1) * (Y ^ M * L - L' * Y ^ M)) = 0 := by
      rw [← mul_smul_comm, ← step, mul_smul_comm, ← smul_mul_assoc, hN, zero_mul]
    rw [hM]
    simp only [pow_zero, mul_one, one_mul, sub_self, smul_zero, add_zero]
    exact sum_congr rfl fun n _ ↦ by rw [← mul_smul_comm, step, mul_smul_comm]
  rw [add_mul, mul_add, sub_eq_sub_iff_add_eq_add.1 key, add_comm]

end Canon.RankOneQExponential

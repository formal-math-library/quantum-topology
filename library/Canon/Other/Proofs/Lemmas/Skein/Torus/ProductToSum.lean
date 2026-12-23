import Mathlib.Algebra.Algebra.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The product-to-sum formula from its two basic cases

Let `T` be a family of elements of an algebra indexed by pairs of integers, with `T (n • x)` the
Chebyshev polynomial `T_n` of `T x` at primitive `x`. If the product-to-sum formula holds for
pairs of determinant one and for primitive pairs of determinant two, it holds for all pairs. This
is the algebraic part of the proof of Frohman and Gelca: a primitive vector is split as a sum of
two that span the lattice, and a multiple is reduced by the recursion of the polynomials.
-/

open Polynomial

namespace Canon.ProductToSum

variable {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S] {A : Rˣ} {T : ℤ × ℤ → S}

/-- The determinant of a pair of vectors. -/
def det (v w : ℤ × ℤ) : ℤ := v.1 * w.2 - v.2 * w.1

/-- The product-to-sum formula at the pair `v`, `w`. -/
def Holds (A : Rˣ) (T : ℤ × ℤ → S) (v w : ℤ × ℤ) : Prop :=
  T v * T w = ((A ^ det v w : Rˣ) : R) • T (v + w) + ((A ^ (-det v w) : Rˣ) : R) • T (v - w)

lemma exists_eq_smul (v : ℤ × ℤ) : ∃ (n : ℕ) (x : ℤ × ℤ), IsCoprime x.1 x.2 ∧ v = (n : ℤ) • x := by
  by_cases h : Int.gcd v.1 v.2 = 0
  · refine ⟨0, (1, 0), isCoprime_one_left, ?_⟩
    obtain ⟨h1, h2⟩ := Int.gcd_eq_zero_iff.1 h
    exact Prod.ext (by simpa using h1) (by simpa using h2)
  · refine ⟨Int.gcd v.1 v.2, (v.1 / Int.gcd v.1 v.2, v.2 / Int.gcd v.1 v.2),
      Int.isCoprime_iff_gcd_eq_one.2 (Int.gcd_div_gcd_div_gcd (Nat.pos_of_ne_zero h)),
      Prod.ext ?_ ?_⟩
    · simp [Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)]
    · simp [Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)]

lemma eq_smul_of_det_eq_zero {x w : ℤ × ℤ} (hx : IsCoprime x.1 x.2) (h : det x w = 0) :
    ∃ n : ℤ, w = n • x := by
  obtain ⟨a, b, hab⟩ := hx
  refine ⟨a * w.1 + b * w.2, Prod.ext ?_ ?_⟩ <;>
    simp only [det] at h <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · linear_combination -w.1 * hab - b * h
  · linear_combination -w.2 * hab + a * h

/-- The Chebyshev rule at multiples of primitive vectors. -/
def IsThreaded (R : Type*) [CommRing R] [Algebra R S] (T : ℤ × ℤ → S) : Prop :=
  ∀ (n : ℤ) (x : ℤ × ℤ), IsCoprime x.1 x.2 → T (n • x) = aeval (T x) (Chebyshev.C R n)

variable (hT : IsThreaded R T)
include hT

lemma apply_neg (v : ℤ × ℤ) : T (-v) = T v := by
  obtain ⟨n, x, hx, rfl⟩ := exists_eq_smul v
  rw [← neg_smul, hT _ x hx, hT _ x hx, Chebyshev.C_neg]

lemma apply_zero : T 0 = 2 := by
  have h := hT 0 (1, 0) isCoprime_one_left
  simpa [map_ofNat] using h

lemma holds_parallel {v w : ℤ × ℤ} (h : det v w = 0) : Holds A T v w := by
  obtain ⟨n, x, hx, rfl⟩ := exists_eq_smul v
  rw [Holds, h, neg_zero, zpow_zero, Units.val_one, one_smul, one_smul]
  by_cases hn : (n : ℤ) = 0
  · rw [hn, zero_smul, zero_add, zero_sub, apply_zero hT, apply_neg hT, two_mul]
  · obtain ⟨m, rfl⟩ := eq_smul_of_det_eq_zero hx (w := w) <| by
      simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h ⊢
      exact (mul_eq_zero.1 (show (n : ℤ) * (x.1 * w.2 - x.2 * w.1) = 0 by linarith)).resolve_left hn
    rw [← add_smul, ← sub_smul, hT _ x hx, hT _ x hx, hT _ x hx, hT _ x hx, ← map_mul, ← map_add,
      Chebyshev.C_mul_C]

/-- A pair may have its second vector reversed. -/
lemma holds_neg_right {v w : ℤ × ℤ} (h : Holds A T v w) : Holds A T v (-w) := by
  have hd : det v (-w) = -det v w := by simp [det]; ring
  rw [Holds, hd, neg_neg, apply_neg hT, ← sub_eq_add_neg, sub_neg_eq_add, add_comm]
  exact h

/-- The reduction of a multiple in the first vector. -/
lemma holds_smul_left {n : ℤ} {x w : ℤ × ℤ} (hx : IsCoprime x.1 x.2)
    (h₁ : Holds A T x ((n + 1) • x + w)) (h₁' : Holds A T x ((n + 1) • x - w))
    (h₂ : Holds A T ((n + 1) • x) w) (h₀ : Holds A T (n • x) w) :
    Holds A T ((n + 2) • x) w := by
  have hrec : T ((n + 2) • x) = T x * T ((n + 1) • x) - T (n • x) := by
    rw [hT _ x hx, hT _ x hx, hT _ x hx, Chebyshev.C_add_two, map_sub, map_mul, aeval_X]
  unfold Holds at *
  rw [hrec, sub_mul, mul_assoc, h₂, h₀, mul_add, mul_smul_comm, mul_smul_comm, h₁, h₁']
  have e₁ : x + ((n + 1) • x + w) = (n + 2) • x + w := by module
  have e₂ : x + ((n + 1) • x - w) = (n + 2) • x - w := by module
  have e₃ : x - ((n + 1) • x + w) = -(n • x + w) := by module
  have e₄ : x - ((n + 1) • x - w) = -(n • x - w) := by module
  rw [e₁, e₂, e₃, e₄, apply_neg hT, apply_neg hT]
  have d₁ : det x ((n + 1) • x + w) = det x w := by simp [det]; ring
  have d₂ : det x ((n + 1) • x - w) = -det x w := by simp [det]; ring
  have d₃ : ∀ m : ℤ, det (m • x) w = m * det x w := fun m => by simp [det]; ring
  rw [d₁, d₂, d₃, d₃, d₃]
  simp only [smul_add, smul_smul, ← Units.val_mul, ← zpow_add]
  ring_nf
  abel

/-- The reduction of a multiple in the second vector. -/
lemma holds_smul_right {n : ℤ} {v x : ℤ × ℤ} (hx : IsCoprime x.1 x.2)
    (h₁ : Holds A T (v + (n + 1) • x) x) (h₁' : Holds A T (v - (n + 1) • x) x)
    (h₂ : Holds A T v ((n + 1) • x)) (h₀ : Holds A T v (n • x)) :
    Holds A T v ((n + 2) • x) := by
  have hrec : T ((n + 2) • x) = T ((n + 1) • x) * T x - T (n • x) := by
    rw [hT _ x hx, hT _ x hx, hT _ x hx, Chebyshev.C_add_two, mul_comm X, map_sub, map_mul,
      aeval_X]
  unfold Holds at *
  rw [hrec, mul_sub, ← mul_assoc, h₂, h₀, add_mul, smul_mul_assoc, smul_mul_assoc, h₁, h₁']
  have e₁ : v + (n + 1) • x + x = v + (n + 2) • x := by module
  have e₂ : v + (n + 1) • x - x = v + n • x := by module
  have e₃ : v - (n + 1) • x + x = v - n • x := by module
  have e₄ : v - (n + 1) • x - x = v - (n + 2) • x := by module
  rw [e₁, e₂, e₃, e₄]
  have d₁ : det (v + (n + 1) • x) x = det v x := by simp [det]; ring
  have d₂ : det (v - (n + 1) • x) x = det v x := by simp [det]; ring
  have d₃ : ∀ m : ℤ, det v (m • x) = m * det v x := fun m => by simp [det]; ring
  rw [d₁, d₂, d₃, d₃, d₃]
  simp only [smul_add, smul_smul, ← Units.val_mul, ← zpow_add]
  ring_nf
  abel

omit hT in
/-- The reduction of a primitive vector to two vectors that span the lattice. -/
lemma holds_split {u z w : ℤ × ℤ} (h : Holds A T u z) (hz : Holds A T z w)
    (hd : Holds A T (u - z) w) (hp : Holds A T u (z + w)) (hm : Holds A T u (z - w)) :
    Holds A T (u + z) w := by
  unfold Holds at *
  have hv : T (u + z) = ((A ^ (-det u z) : Rˣ) : R) • (T u * T z) -
      ((A ^ (-det u z + -det u z) : Rˣ) : R) • T (u - z) := by
    rw [h]
    simp only [smul_add, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
      Units.val_one, one_smul]
    abel
  rw [hv, sub_mul, smul_mul_assoc, mul_assoc, hz, smul_mul_assoc, hd, mul_add, mul_smul_comm,
    mul_smul_comm, hp, hm]
  have e₁ : u + (z + w) = u + z + w := by module
  have e₂ : u - (z + w) = u - z - w := by module
  have e₃ : u + (z - w) = u + z - w := by module
  have e₄ : u - (z - w) = u - z + w := by module
  rw [e₁, e₂, e₃, e₄]
  have d₁ : det u (z + w) = det u z + det u w := by simp [det]; ring
  have d₂ : det u (z - w) = det u z - det u w := by simp [det]; ring
  have d₃ : det (u + z) w = det u w + det z w := by simp [det]; ring
  have d₄ : det (u - z) w = det u w - det z w := by simp [det]; ring
  rw [d₁, d₂, d₃, d₄]
  simp only [smul_add, smul_smul, ← Units.val_mul, ← zpow_add]
  ring_nf
  abel

omit hT in
/-- For primitive vectors of determinant `d ≥ 3` there is a splitting with smaller determinants. -/
lemma exists_split {v w : ℤ × ℤ} (hv : IsCoprime v.1 v.2) (hw : IsCoprime w.1 w.2)
    (hd : 3 ≤ det v w) :
    ∃ u : ℤ × ℤ, (det u (v - u) = 1 ∨ det u (v - u) = -1) ∧ 1 ≤ det u w ∧
      det u w + 2 ≤ det v w := by
  obtain ⟨a, b, hab⟩ := hv
  set x : ℤ × ℤ := (b, -a)
  set d := det v w
  have key : ∀ ε m : ℤ, det (m • v + ε • x) (v - (m • v + ε • x)) = ε ∧
      det (m • v + ε • x) w = m * d + ε * det x w := fun ε m => by
    constructor
    · simp only [det, x, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub]
      linear_combination ε * hab
    · simp only [d, det, x, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.snd_add]
      ring
  set c := det x w
  have hc : c % d ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h0
    have h1 : d ∣ w.1 := ⟨v.1 * k - b, by
      simp only [c, d, det, x] at hk ⊢
      linear_combination -w.1 * hab + v.1 * hk⟩
    have h2 : d ∣ w.2 := ⟨v.2 * k + a, by
      simp only [c, d, det, x] at hk ⊢
      linear_combination -w.2 * hab + v.2 * hk⟩
    have := hw.isUnit_of_dvd' h1 h2
    rw [Int.isUnit_iff] at this
    omega
  have hr := Int.emod_nonneg c (show d ≠ 0 by omega)
  have hr' := Int.emod_lt_of_pos c (show 0 < d by omega)
  have he := Int.emod_add_mul_ediv c d
  by_cases hsmall : c % d + 2 ≤ d
  · refine ⟨(-(c / d)) • v + (1 : ℤ) • x, .inl (key 1 _).1, ?_, ?_⟩ <;> rw [(key 1 _).2] <;>
      linarith [show 1 ≤ c % d by omega]
  · refine ⟨(c / d + 1) • v + (-1 : ℤ) • x, .inr (key (-1) _).1, ?_, ?_⟩ <;>
      rw [(key (-1) _).2] <;> linarith [show c % d = d - 1 by omega]

lemma holds_of_natAbs_eq {d : ℕ} (hpos : ∀ v w : ℤ × ℤ, det v w = d → Holds A T v w)
    {v w : ℤ × ℤ} (h : (det v w).natAbs = d) : Holds A T v w := by
  rcases Int.natAbs_eq (det v w) with e | e
  · exact hpos v w (by omega)
  · have := holds_neg_right hT (hpos v (-w) (by
      rw [show det v (-w) = -det v w by simp [det]; ring]; omega))
    rwa [neg_neg] at this

/-- The product-to-sum formula follows from its cases of determinant one and of primitive vectors
of determinant two. -/
theorem holds_all (h1 : ∀ v w : ℤ × ℤ, det v w = 1 → Holds A T v w)
    (h2 : ∀ v w : ℤ × ℤ, IsCoprime v.1 v.2 → IsCoprime w.1 w.2 → det v w = 2 → Holds A T v w)
    (v w : ℤ × ℤ) : Holds A T v w := by
  induction hd : (det v w).natAbs using Nat.strong_induction_on generalizing v w with
  | _ d ih =>
  refine holds_of_natAbs_eq hT (fun v w hd' => ?_) hd
  clear hd
  have small : ∀ v' w' : ℤ × ℤ, -(d : ℤ) < det v' w' → det v' w' < d → Holds A T v' w' :=
    fun v' w' hl hu => ih _ (by omega) v' w' rfl
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · exact holds_parallel hT (by simpa using hd')
  obtain ⟨n, x, hx, rfl⟩ := exists_eq_smul v
  obtain ⟨m, y, hy, rfl⟩ := exists_eq_smul w
  have hdet : det ((n : ℤ) • x) ((m : ℤ) • y) = (n : ℤ) * (m * det x y) := by simp [det]; ring
  have hn0 : n ≠ 0 := by rintro rfl; simp [det] at hd'; omega
  have hm0 : m ≠ 0 := by rintro rfl; simp [det] at hd'; omega
  have hxy : 0 < det x y := by
    by_contra hc
    have hm' : (0 : ℤ) ≤ m := Int.natCast_nonneg m
    have : (n : ℤ) * (m * det x y) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n)
      (mul_nonpos_of_nonneg_of_nonpos hm' (not_lt.1 hc))
    omega
  rcases Nat.lt_or_ge 1 n with hn | hn
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
    push_cast
    set D := det x ((m : ℤ) • y)
    have hD : (d : ℤ) = ((k : ℤ) + 2) * D := by
      rw [← hd']; simp [D, det]; ring
    have hD0 : 0 < D := by
      have : D = m * det x y := by simp [D, det]; ring
      rw [this]; exact mul_pos (by omega) hxy
    have hlin : ∀ j : ℤ, det (j • x) ((m : ℤ) • y) = j * D := fun j => by simp [D, det]; ring
    refine holds_smul_left hT hx (small _ _ ?_ ?_) (small _ _ ?_ ?_) (small _ _ ?_ ?_)
      (small _ _ ?_ ?_) <;>
      simp only [hlin, show ∀ j : ℤ, det x (j • x + (m : ℤ) • y) = D from fun j => by
        simp [D, det]; ring,
        show ∀ j : ℤ, det x (j • x - (m : ℤ) • y) = -D from fun j => by simp [D, det]; ring] <;>
      nlinarith
  obtain rfl : n = 1 := by omega
  rw [Nat.cast_one, one_smul] at hd' ⊢
  rcases Nat.lt_or_ge 1 m with hm | hm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m by omega)
    push_cast
    set D := det x y
    have hD : (d : ℤ) = ((k : ℤ) + 2) * D := by
      rw [← hd']; simp [D, det]; ring
    have hlin : ∀ j : ℤ, det x (j • y) = j * D := fun j => by simp [D, det]; ring
    refine holds_smul_right hT hy (small _ _ ?_ ?_) (small _ _ ?_ ?_) (small _ _ ?_ ?_)
      (small _ _ ?_ ?_) <;>
      simp only [hlin, show ∀ j : ℤ, det (x + j • y) y = D from fun j => by
        simp [D, det]; ring,
        show ∀ j : ℤ, det (x - j • y) y = D from fun j => by simp [D, det]; ring] <;>
      nlinarith
  obtain rfl : m = 1 := by omega
  rw [Nat.cast_one, one_smul] at hd' ⊢
  rcases (show d = 1 ∨ d = 2 ∨ 3 ≤ d by omega) with rfl | rfl | h3
  · exact h1 x y (by simpa using hd')
  · exact h2 x y hx hy (by simpa using hd')
  obtain ⟨u, hu, hlo, hhi⟩ := exists_split hx hy (by omega)
  set z := x - u
  have hz : det z y = det x y - det u y := by simp [z, det]; ring
  rw [show x = u + z by simp [z]]
  refine holds_split (small _ _ ?_ ?_) (small _ _ ?_ ?_) (small _ _ ?_ ?_) (small _ _ ?_ ?_)
    (small _ _ ?_ ?_) <;>
    · have h₁ : det (u - z) y = det u y - det z y := by simp [det]; ring
      have h₂ : det u (z + y) = det u z + det u y := by simp [det]; ring
      have h₃ : det u (z - y) = det u z - det u y := by simp [det]; ring
      rcases hu with e | e <;> omega

end Canon.ProductToSum

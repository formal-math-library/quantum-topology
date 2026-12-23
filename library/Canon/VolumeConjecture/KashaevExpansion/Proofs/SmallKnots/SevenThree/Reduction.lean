/-
A finite q-series identity behind the reduced sum of 7₃.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.QIdentities
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# A sum over the triangles at a root of unity

At a primitive `N`-th root of unity `q` and for `B < N` the sum over `P + M + D = B` of
`q ^ (P + M + P M) (q)_{P+D} (q)_{M+D} / ((q)_P² (q)_M² (q)_D)`, times `(q)_B`, is a sum over
`n + i + l = B` with two symbols below.  Both are `∑ q ^ (n² + n) (q)_B / ((q)_n (q)_{B-n})`, by
the q-binomial theorem and the inversion of `∑ q ^ (a²) / ((q)_a² (q)_{P-a}) = 1 / (q)_P²`.

## Main results

* `VolumeConjecture.Expansion.qPochhammer_mul_sum_triangle`
-/

noncomputable section

open Finset Canon

namespace VolumeConjecture.Expansion

variable {K : Type*} [Field K] {q : K} {N : ℕ}

/-- The q-binomial theorem on an antidiagonal. -/
theorem prod_div_eq_sum_antidiagonal (hq : IsPrimitiveRoot q N) {e : ℕ} (he : e < N) (z : K) :
    (∏ r ∈ range e, (1 - z * q ^ r)) / qPochhammer q e =
      ∑ p ∈ antidiagonal e,
        (-1) ^ p.1 * q ^ p.1.choose 2 * z ^ p.1 / (qPochhammer q p.1 * qPochhammer q p.2) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_div_qPochhammer_eq_prod hq he]

/-- The alternating sum of an antidiagonal is zero off the origin. -/
theorem sum_antidiagonal_neg_one_pow (hq : IsPrimitiveRoot q N) {e : ℕ} (he : e < N) :
    ∑ p ∈ antidiagonal e,
        (-1) ^ p.1 * q ^ p.1.choose 2 / (qPochhammer q p.1 * qPochhammer q p.2) =
      if e = 0 then 1 else 0 := by
  have h := prod_div_eq_sum_antidiagonal hq he 1
  simp only [one_pow, mul_one, one_mul] at h
  rw [← h]
  split_ifs with h0
  · simp [h0, qPochhammer]
  · rw [prod_eq_zero (mem_range.2 (Nat.pos_of_ne_zero h0)) (by simp), zero_div]

/-- Nested antidiagonals associate. -/
theorem sum_antidiagonal_assoc {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → ℕ → M) (n : ℕ) :
    ∑ p ∈ antidiagonal n, ∑ r ∈ antidiagonal p.2, f p.1 r.1 r.2 =
      ∑ p ∈ antidiagonal n, ∑ r ∈ antidiagonal p.1, f r.1 r.2 p.2 := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun x => ⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩)
    (fun x => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩) ?_ ?_ ?_ ?_ fun _ _ => rfl <;>
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h <;>
    simp only [mem_sigma, mem_antidiagonal] at h ⊢ <;>
    obtain ⟨h1, h2⟩ := h
  · exact ⟨by omega, trivial⟩
  · exact ⟨by omega, trivial⟩
  · subst h2; rfl
  · subst h2; rfl

/-- The product above cancels against the powers below. -/
theorem sum_antidiagonal_pow_mul_prod (hq : IsPrimitiveRoot q N) {L : ℕ} (hL : L < N) (z : K) :
    ∑ p ∈ antidiagonal L,
        z ^ p.1 / qPochhammer q p.1 * ((∏ r ∈ range p.2, (1 - z * q ^ r)) / qPochhammer q p.2) =
      (qPochhammer q L)⁻¹ := by
  set f : ℕ → ℕ → ℕ → K := fun M i l => z ^ (M + i) / qPochhammer q l *
    ((-1) ^ i * q ^ i.choose 2 / (qPochhammer q i * qPochhammer q M))
  have h1 : ∀ p ∈ antidiagonal L, z ^ p.1 / qPochhammer q p.1 *
      ((∏ r ∈ range p.2, (1 - z * q ^ r)) / qPochhammer q p.2) =
      ∑ r ∈ antidiagonal p.2, f p.1 r.1 r.2 := fun p hp => by
    rw [mem_antidiagonal] at hp
    rw [prod_div_eq_sum_antidiagonal hq (by omega) z, mul_sum]
    exact sum_congr rfl fun r _ => by simp only [f]; ring
  rw [sum_congr rfl h1, sum_antidiagonal_assoc, sum_eq_single_of_mem (0, L) (by simp)]
  · simp [f, qPochhammer]
  · intro p hp hne
    rw [mem_antidiagonal] at hp
    have hp1 : p.1 ≠ 0 := fun h => hne (Prod.ext h (show p.2 = L by omega))
    have h := sum_antidiagonal_neg_one_pow hq (e := p.1) (by omega)
    rw [if_neg hp1, ← HasAntidiagonal.map_swap_antidiagonal, sum_map] at h
    calc ∑ r ∈ antidiagonal p.1, f r.1 r.2 p.2
        = ∑ r ∈ antidiagonal p.1, z ^ p.1 / qPochhammer q p.2 *
            ((-1) ^ r.2 * q ^ r.2.choose 2 / (qPochhammer q r.2 * qPochhammer q r.1)) :=
          sum_congr rfl fun r hr => by rw [mem_antidiagonal] at hr; simp only [f, hr]
      _ = 0 := by rw [← mul_sum]; simp_all

/-- The inverse of `∑ q ^ (a ^ 2) / ((q)ₐ² (q)_{P-a}) = 1 / (q)_P²`. -/
theorem sum_antidiagonal_neg_one_pow_div_sq (hq : IsPrimitiveRoot q N) {m : ℕ} (hm : m < N) :
    ∑ p ∈ antidiagonal m,
        (-1) ^ p.2 * q ^ p.2.choose 2 / (qPochhammer q p.2 * qPochhammer q p.1 ^ 2) =
      q ^ (m * m) / qPochhammer q m ^ 2 := by
  set f : ℕ → ℕ → ℕ → K := fun a e j => q ^ (a * a) / qPochhammer q a ^ 2 *
    ((-1) ^ j * q ^ j.choose 2 / (qPochhammer q j * qPochhammer q e))
  have h1 : ∀ p ∈ antidiagonal m,
      (-1) ^ p.2 * q ^ p.2.choose 2 / (qPochhammer q p.2 * qPochhammer q p.1 ^ 2) =
      ∑ r ∈ antidiagonal p.1, f r.1 r.2 p.2 := fun p hp => by
    rw [mem_antidiagonal] at hp
    have h := sum_sq_div_qPochhammer_eq_single hq (M := p.1) (c := 0) (by omega)
    simp only [pow_zero, one_pow, mul_one, add_zero, ← sq] at h
    rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a e => q ^ a ^ 2 / (qPochhammer q a ^ 2 * qPochhammer q e))] at h
    rw [div_mul_eq_div_div, div_eq_mul_inv _ (qPochhammer q p.1 ^ 2), ← h, mul_sum]
    exact sum_congr rfl fun r _ => by simp only [f, sq]; ring
  rw [sum_congr rfl h1, ← sum_antidiagonal_assoc, sum_eq_single_of_mem (m, 0) (by simp)]
  · simp [f, qPochhammer]
  · intro p hp hne
    rw [mem_antidiagonal] at hp
    have hp2 : p.2 ≠ 0 := fun h => hne (Prod.ext (show p.1 = m by omega) h)
    have h := sum_antidiagonal_neg_one_pow hq (e := p.2) (by omega)
    rw [if_neg hp2, ← HasAntidiagonal.map_swap_antidiagonal, sum_map] at h
    simp only [f]
    rw [← mul_sum]
    simp_all

/-- The triangles with two pairs of symbols as a single sum. -/
theorem sum_triangle_eq (hq : IsPrimitiveRoot q N) {B : ℕ} (hB : B < N) :
    ∑ p ∈ antidiagonal B, ∑ r ∈ antidiagonal p.2,
        q ^ (p.1 + r.1 + p.1 * r.1) * (qPochhammer q (p.1 + r.2) * qPochhammer q p.2) /
          (qPochhammer q p.1 ^ 2 * qPochhammer q r.1 ^ 2 * qPochhammer q r.2) =
      ∑ p ∈ antidiagonal B,
        q ^ (p.1 * p.1 + p.1) / (qPochhammer q p.1 * qPochhammer q p.2) := by
  set g : ℕ → ℕ → ℕ → ℕ → K := fun M j P e =>
    q ^ (M + j) * qPochhammer q (M + j) *
      ((-1) ^ j * q ^ j.choose 2 / (qPochhammer q j * qPochhammer q M ^ 2)) *
      ((q ^ (M + j + 1)) ^ P / qPochhammer q P *
        ((∏ r ∈ range e, (1 - q ^ (M + j + 1) * q ^ r)) / qPochhammer q e))
  have h1 : ∀ p ∈ antidiagonal B, ∀ r ∈ antidiagonal p.2,
      q ^ (p.1 + r.1 + p.1 * r.1) * (qPochhammer q (p.1 + r.2) * qPochhammer q p.2) /
          (qPochhammer q p.1 ^ 2 * qPochhammer q r.1 ^ 2 * qPochhammer q r.2) =
        ∑ s ∈ antidiagonal r.2, g r.1 s.1 p.1 s.2 := by
    intro p hp r hr
    rw [mem_antidiagonal] at hp hr
    have hP := Kashaev.qPochhammer_ne_zero hq (show p.1 < N by omega)
    rw [show qPochhammer q (p.1 + r.2) = qPochhammer q p.1 *
        ∏ d ∈ range r.2, (1 - q ^ (p.1 + 1) * q ^ d) by
      rw [qPochhammer_mul_prod],
      show ∀ x y : K, q ^ (p.1 + r.1 + p.1 * r.1) * (qPochhammer q p.1 * x * y) /
          (qPochhammer q p.1 ^ 2 * qPochhammer q r.1 ^ 2 * qPochhammer q r.2) =
        q ^ (p.1 + r.1 + p.1 * r.1) * y / (qPochhammer q p.1 * qPochhammer q r.1 ^ 2) *
          (x / qPochhammer q r.2) from fun x y => by field_simp,
      prod_div_eq_sum_antidiagonal hq (by omega), mul_sum]
    refine sum_congr rfl fun s hs => ?_
    rw [mem_antidiagonal] at hs
    have hy : qPochhammer q p.2 = qPochhammer q (r.1 + s.1) *
        ∏ d ∈ range s.2, (1 - q ^ (r.1 + s.1 + 1) * q ^ d) := by
      rw [show p.2 = r.1 + s.1 + s.2 by omega, qPochhammer_mul_prod]
    have hpow : q ^ (r.1 + s.1) * (q ^ (r.1 + s.1 + 1)) ^ p.1 =
        q ^ (p.1 + r.1 + p.1 * r.1) * (q ^ (p.1 + 1)) ^ s.1 := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      ring
    simp only [g]
    rw [hy]
    set R := qPochhammer q (r.1 + s.1) * (∏ d ∈ range s.2, (1 - q ^ (r.1 + s.1 + 1) * q ^ d)) *
      ((-1) ^ s.1 * q ^ s.1.choose 2) * (qPochhammer q p.1 * qPochhammer q r.1 ^ 2 *
        (qPochhammer q s.1 * qPochhammer q s.2))⁻¹
    calc _ = q ^ (p.1 + r.1 + p.1 * r.1) * (q ^ (p.1 + 1)) ^ s.1 * R := by simp only [R]; ring
      _ = q ^ (r.1 + s.1) * (q ^ (r.1 + s.1 + 1)) ^ p.1 * R := by rw [hpow]
      _ = _ := by simp only [R]; ring
  rw [sum_congr rfl fun p hp => sum_congr rfl (h1 p hp)]
  have h2 : ∑ p ∈ antidiagonal B, ∑ r ∈ antidiagonal p.2, ∑ s ∈ antidiagonal r.2,
      g r.1 s.1 p.1 s.2 = ∑ p ∈ antidiagonal B, ∑ r ∈ antidiagonal p.1, ∑ s ∈ antidiagonal p.2,
        g r.1 r.2 s.1 s.2 := by
    simp only [sum_sigma']
    refine sum_nbij' (fun x => ⟨(x.2.1.1 + x.2.2.1, x.1.1 + x.2.2.2),
        (x.2.1.1, x.2.2.1), (x.1.1, x.2.2.2)⟩)
      (fun x => ⟨(x.2.2.1, x.2.1.1 + (x.2.1.2 + x.2.2.2)),
        (x.2.1.1, x.2.1.2 + x.2.2.2), (x.2.1.2, x.2.2.2)⟩) ?_ ?_ ?_ ?_ fun _ _ => rfl <;>
      rintro ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩ h <;>
      simp only [mem_sigma, mem_antidiagonal] at h ⊢ <;>
      obtain ⟨h1, h2, h3⟩ := h
    · exact ⟨by omega, trivial, trivial⟩
    · exact ⟨by omega, trivial, trivial⟩
    · subst h3; subst h2; rfl
    · subst h3; subst h2; rfl
  rw [h2]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_antidiagonal] at hp
  have hm : p.1 < N := by omega
  calc ∑ r ∈ antidiagonal p.1, ∑ s ∈ antidiagonal p.2, g r.1 r.2 s.1 s.2
      = ∑ r ∈ antidiagonal p.1, q ^ p.1 * qPochhammer q p.1 *
          ((-1) ^ r.2 * q ^ r.2.choose 2 / (qPochhammer q r.2 * qPochhammer q r.1 ^ 2)) *
            (qPochhammer q p.2)⁻¹ := sum_congr rfl fun r hr => by
        rw [mem_antidiagonal] at hr
        simp only [g, hr]
        rw [← mul_sum, sum_antidiagonal_pow_mul_prod hq (by omega)]
    _ = _ := by
        rw [← sum_mul, ← mul_sum, sum_antidiagonal_neg_one_pow_div_sq hq hm, pow_add]
        have := Kashaev.qPochhammer_ne_zero hq hm
        field_simp

/-- **The triangle identity.** -/
theorem qPochhammer_mul_sum_triangle (hq : IsPrimitiveRoot q N) {B : ℕ} (hB : B < N) :
    qPochhammer q B * ∑ p ∈ antidiagonal B, ∑ r ∈ antidiagonal p.2,
        q ^ (p.1 + r.1 + p.1 * r.1) * (qPochhammer q (p.1 + r.2) * qPochhammer q p.2) /
          (qPochhammer q p.1 ^ 2 * qPochhammer q r.1 ^ 2 * qPochhammer q r.2) =
      ∑ p ∈ antidiagonal B, ∑ r ∈ antidiagonal p.2,
        (-1) ^ r.1 * q ^ (p.1 * p.1 + p.1 + r.1.choose 2 + (p.1 + 1) * r.1) /
          (qPochhammer q r.1 * qPochhammer q r.2) := by
  rw [sum_triangle_eq hq hB, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_antidiagonal] at hp
  have hn := Kashaev.qPochhammer_ne_zero hq (show p.1 < N by omega)
  rw [show qPochhammer q B = qPochhammer q p.1 *
      ∏ d ∈ range p.2, (1 - q ^ (p.1 + 1) * q ^ d) by
    rw [← hp, qPochhammer_mul_prod],
    show ∀ x : K, qPochhammer q p.1 * x *
        (q ^ (p.1 * p.1 + p.1) / (qPochhammer q p.1 * qPochhammer q p.2)) =
      q ^ (p.1 * p.1 + p.1) * (x / qPochhammer q p.2) from fun x => by field_simp,
    prod_div_eq_sum_antidiagonal hq (by omega), mul_sum]
  exact sum_congr rfl fun r _ => by simp only [pow_add, pow_mul]; ring

end VolumeConjecture.Expansion

end

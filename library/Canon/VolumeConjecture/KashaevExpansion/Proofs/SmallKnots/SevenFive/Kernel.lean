/-
The finite identity behind the reduced sum of the knot 7₅.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DescSymbol

/-!
# The finite identity behind the reduced sum of `7₅`

At a primitive `N`-th root of unity the sum over a residue `s` of `q ^ (s + 1) (q)_{s + i}` times
the polynomials `(q)ₛ / (q)_{s - k}` in `qˢ` telescopes.  With the expansion of a product of two
such polynomials and two forms of the q-binomial theorem it evaluates the kernel that carries the
twist of the four crossings to the sum of the data, one index at a time.

## Main definitions

* `VolumeConjecture.Expansion.SevenFive.kernel`: the summand.

## Main results

* `VolumeConjecture.Expansion.SevenFive.sum_descSymbol_mul`: the telescoping sum.
* `VolumeConjecture.Expansion.SevenFive.sum_kernel`: the value of the kernel.
-/

noncomputable section

open Finset Canon
open Canon.MelvinMorton (gaussian gaussian_zero_right gaussian_eq_zero_of_lt
  gaussian_succ_mul)

namespace VolumeConjecture.Expansion.SevenFive

variable {K : Type*} [Field K] {q : K} {N : ℕ}

/-- **The telescoping sum.** -/
theorem sum_descSymbol_mul (hq : IsPrimitiveRoot q N) (hN : 0 < N) (k i : ℕ) :
    ∑ s ∈ range N, q ^ (s + 1) * descSymbol q s k * qPochhammer q (s + i) =
      qPochhammer q k * qPochhammer q (k + i) * (q ^ ((k + 1) * (k + i)))⁻¹ := by
  have hq0 : q ≠ 0 := hq.ne_zero hN.ne'
  have hstep : ∀ s i : ℕ, q ^ i * (q ^ (s + 1) * qPochhammer q (s + i)) =
      qPochhammer q (s + i) - qPochhammer q (s + 1 + i) := fun s i => by
    rw [show s + 1 + i = s + i + 1 by omega, Kashaev.qPochhammer_succ]
    ring
  induction k generalizing i with
  | zero =>
    simp only [descSymbol, range_zero, prod_empty, mul_one, zero_add, one_mul,
      show qPochhammer q 0 = 1 from rfl]
    rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hq0), mul_comm, mul_sum,
      sum_congr rfl fun s _ => hstep s i,
      sum_range_sub' (fun s => qPochhammer q (s + i)),
      qPochhammer_eq_zero hq hN (show N ≤ N + i by omega), sub_zero, zero_add]
  | succ k ih =>
    set f : ℕ → K := fun s => qPochhammer q (s + i) * descSymbol q s (k + 1) with hf
    have hdiff : ∀ s : ℕ, descSymbol q (s + 1) (k + 1) - descSymbol q s (k + 1) =
        q ^ (s + 1) * descSymbol q s k * ((q ^ (k + 1))⁻¹ - 1) := fun s => by
      rw [descSymbol_succ_succ, descSymbol_succ, zpow_sub₀ hq0, zpow_natCast, zpow_natCast]
      field_simp
      ring
    have hshift : ∑ s ∈ range N, f (s + 1) = ∑ s ∈ range N, f s := by
      have h1 := sum_range_succ' f N
      rw [sum_range_succ, show f N = 0 by
          simp [hf, qPochhammer_eq_zero hq hN (show N ≤ N + i by omega)],
        show f 0 = 0 by simp [hf, descSymbol_eq_zero (Nat.succ_pos k)], add_zero, add_zero] at h1
      exact h1.symm
    have hkey : q ^ i * ∑ s ∈ range N, q ^ (s + 1) * descSymbol q s (k + 1) *
          qPochhammer q (s + i) =
        ((q ^ (k + 1))⁻¹ - 1) *
          ∑ s ∈ range N, q ^ (s + 1) * descSymbol q s k * qPochhammer q (s + (i + 1)) := by
      rw [mul_sum, mul_sum]
      calc _ = ∑ s ∈ range N, (f s - qPochhammer q (s + 1 + i) * descSymbol q s (k + 1)) :=
            sum_congr rfl fun s _ => by rw [hf, ← sub_mul, ← hstep]; ring
        _ = ∑ s ∈ range N, (f (s + 1) -
              qPochhammer q (s + 1 + i) * descSymbol q s (k + 1)) := by
            rw [sum_sub_distrib, sum_sub_distrib, hshift]
        _ = _ := sum_congr rfl fun s _ => by
            rw [hf, ← mul_sub, hdiff, show s + 1 + i = s + (i + 1) by omega]
            ring
    rw [ih (i + 1)] at hkey
    refine mul_left_cancel₀ (pow_ne_zero i hq0) (hkey.trans ?_)
    rw [Kashaev.qPochhammer_succ q k, show k + 1 + i = k + (i + 1) by omega,
      show (k + 1 + 1) * (k + (i + 1)) = (k + 1) * (k + (i + 1)) + (i + (k + 1)) by ring,
      pow_add q ((k + 1) * (k + (i + 1))), pow_add q i]
    field_simp

/-- The absorption of a factor. -/
theorem gaussian_mul_one_sub (q : K) (n k : ℕ) :
    gaussian q (n + 1) (k + 1) * (1 - q ^ (k + 1)) = (1 - q ^ (n + 1)) * gaussian q n k := by
  have h := gaussian_succ_mul q n k
  rcases le_or_gt k n with hk | hk
  · have e : q ^ (n + 1) = q ^ (k + 1) * q ^ (n - k) := by
      rw [← pow_add]
      congr 1
      omega
    rw [gaussian, e]
    linear_combination -(q ^ (k + 1)) * h
  · simp [gaussian_eq_zero_of_lt q hk, gaussian_eq_zero_of_lt q (show n + 1 < k + 1 by omega)]

/-- **The product of two polynomials.** -/
theorem descSymbol_mul_descSymbol (hq : IsPrimitiveRoot q N) (s : ℕ) {b C : ℕ} (hb : b < N)
    (hC : C < N) :
    descSymbol q s b * descSymbol q s C =
      qPochhammer q C * ∑ m ∈ range (C + 1), gaussian q b m * q ^ ((C - m) * (b - m)) *
        descSymbol q s (b + (C - m)) / qPochhammer q (C - m) := by
  induction C with
  | zero => simp [descSymbol, gaussian_zero_right, qPochhammer]
  | succ C ih =>
    have hq0 : q ≠ 0 := hq.ne_zero (by omega)
    have hp : ∀ n, n ≤ C + 1 → qPochhammer q n ≠ 0 := fun n hn =>
      Kashaev.qPochhammer_ne_zero hq (by omega)
    set U : ℕ → K := fun m => gaussian q b m * q ^ ((C + 1 - m) * (b - m)) *
      descSymbol q s (b + (C + 1 - m)) / qPochhammer q (C + 1 - m) with hU
    set A : ℕ → K := fun m => (1 - q ^ (C + 1 - m)) * U m with hA
    set B : ℕ → K := fun m => q ^ (C + 1 - m) * (1 - q ^ m) * U m with hB
    have hterm : ∀ m ∈ range (C + 1), gaussian q b m * q ^ ((C - m) * (b - m)) *
        descSymbol q s (b + (C - m)) / qPochhammer q (C - m) * (1 - q ^ ((s : ℤ) - C)) =
          A m + B (m + 1) := by
      intro m hm
      rw [mem_range] at hm
      obtain ⟨l, hl⟩ : ∃ l, C = m + l := ⟨C - m, by omega⟩
      simp only [hA, hB, hU]
      rw [show C + 1 - m = l + 1 by omega, show C + 1 - (m + 1) = l by omega,
        show C - m = l by omega, ← add_assoc b l 1, descSymbol_succ, Kashaev.qPochhammer_succ q l]
      have hg : gaussian q b (m + 1) * (1 - q ^ (m + 1)) =
          gaussian q b m * (1 - q ^ (b - m)) := by
        linear_combination -gaussian_succ_mul q b m
      have h1 := hp l (by omega)
      have h2 := right_ne_zero_of_mul (Kashaev.qPochhammer_succ q l ▸ hp (l + 1) (by omega))
      rcases le_or_gt b m with hbm | hbm
      · rw [Nat.sub_eq_zero_of_le hbm, pow_zero, sub_self, mul_zero] at hg
        have hz : gaussian q b (m + 1) * (1 - q ^ (m + 1)) = 0 := hg
        rcases hbm.lt_or_eq with h | h
        · simp [gaussian_eq_zero_of_lt q h,
            gaussian_eq_zero_of_lt q (h.trans (Nat.lt_succ_self m))]
        · subst h
          rw [gaussian_eq_zero_of_lt q (Nat.lt_succ_self b), Nat.sub_self, hl]
          push_cast
          field_simp
          ring
      · obtain ⟨e, rfl⟩ : ∃ e, b = m + (e + 1) := ⟨b - m - 1, by omega⟩
        rw [Nat.add_sub_cancel_left] at hg
        rw [Nat.add_sub_cancel_left, show m + (e + 1) - (m + 1) = e by omega, hl]
        have hz : q ^ ((s : ℤ) - (m + l : ℕ)) =
            q ^ (e + 1) * q ^ ((s : ℤ) - (m + (e + 1) + l : ℕ)) := by
          rw [← zpow_natCast, ← zpow_add₀ hq0]
          congr 1
          push_cast
          ring
        rw [hz]
        generalize q ^ ((s : ℤ) - (m + (e + 1) + l : ℕ)) = X
        field_simp
        linear_combination -(q ^ (l * (e + 1)) * descSymbol q s (m + (e + 1) + l)) * hg
    have hsum : ∑ m ∈ range (C + 1), (A m + B (m + 1)) =
        (1 - q ^ (C + 1)) * ∑ m ∈ range (C + 1 + 1), U m := by
      rw [sum_add_distrib, mul_sum]
      have h1 : ∑ m ∈ range (C + 1), A m = ∑ m ∈ range (C + 1 + 1), A m := by
        rw [sum_range_succ A (C + 1)]
        simp [hA]
      have h2 : ∑ m ∈ range (C + 1), B (m + 1) = ∑ m ∈ range (C + 1 + 1), B m := by
        rw [sum_range_succ' B (C + 1)]
        simp [hB]
      rw [h1, h2, ← sum_add_distrib]
      refine sum_congr rfl fun m hm => ?_
      rw [mem_range] at hm
      simp only [hA, hB]
      rw [show q ^ (C + 1) = q ^ (C + 1 - m) * q ^ m by rw [← pow_add]; congr 1; omega]
      ring
    rw [descSymbol_succ q s C, ← mul_assoc, ih (by omega), mul_assoc, sum_mul,
      sum_congr rfl hterm, hsum, Kashaev.qPochhammer_succ q C, mul_assoc]

/-- The q-binomial theorem with a weight that vanishes below `A`. -/
theorem sum_gaussian_mul_descSymbol (q : K) {n : ℕ} (A : ℕ)
    (x : K) :
    ∑ j ∈ range (n + 1), gaussian q n j * q ^ j.choose 2 * (-x) ^ j * descSymbol q j A =
      descSymbol q n A * (-x) ^ A * q ^ A.choose 2 *
        ∏ r ∈ range (n - A), (1 - x * q ^ (A + r)) := by
  induction A generalizing n x with
  | zero =>
    simp only [descSymbol, range_zero, prod_empty, mul_one, pow_zero, one_mul, Nat.choose_zero_succ,
      Nat.sub_zero, zero_add, Kashaev.sum_gaussian_mul_pow, neg_mul, ← sub_eq_add_neg]
  | succ A ih =>
    rcases n with - | n
    · simp [descSymbol_eq_zero (Nat.succ_pos A)]
    have hterm : ∀ j ∈ range (n + 1), gaussian q (n + 1) (j + 1) * q ^ (j + 1).choose 2 *
        (-x) ^ (j + 1) * descSymbol q (j + 1) (A + 1) = (1 - q ^ (n + 1)) * -x *
          (gaussian q n j * q ^ j.choose 2 * (-(x * q)) ^ j * descSymbol q j A) := by
      intro j _
      rw [descSymbol_succ_succ, choose_two_succ, pow_add q (j.choose 2), ← neg_mul, mul_pow]
      linear_combination (q ^ j.choose 2 * q ^ j * (-x) ^ (j + 1) * descSymbol q j A) *
        gaussian_mul_one_sub q n j
    have hprod : ∏ r ∈ range (n - A), (1 - x * q * q ^ (A + r)) =
        ∏ r ∈ range (n + 1 - (A + 1)), (1 - x * q ^ (A + 1 + r)) := by
      rw [Nat.add_sub_add_right]
      exact prod_congr rfl fun r _ => by ring
    rw [sum_range_succ', sum_congr rfl hterm, ← mul_sum, ih, hprod,
      descSymbol_eq_zero (Nat.succ_pos A), mul_zero, add_zero, descSymbol_succ_succ,
      choose_two_succ, pow_add q (A.choose 2)]
    ring

/-- The inner sum of the kernel. -/
theorem sum_shifted_binomial (hq : IsPrimitiveRoot q N) {a b m : ℕ} (hm : m ≤ b) (hma : m ≤ a)
    (ha : a < N) (hb : b < N) :
    ∑ l ∈ range (a - m + 1), (-1) ^ l * q ^ l.choose 2 * (q ^ (1 - ((a - m : ℕ) : ℤ))) ^ l *
        qPochhammer q (b + l) /
          (qPochhammer q (l + m) * (qPochhammer q l * qPochhammer q (a - m - l))) =
      descSymbol q (b - m) (a - m) * (-1) ^ (a - m) * q ^ ((a - m).choose 2 + (m + 1) * (a - m)) *
        (∏ r ∈ range (b - a), (1 - q ^ (a + r + 1))) / qPochhammer q (a - m) := by
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  set A := a - m with hA
  set n := b - m with hn
  calc _ = ∑ l ∈ range (A + 1), (-1) ^ l * q ^ l.choose 2 * (q ^ (1 - (A : ℤ))) ^ l /
          (qPochhammer q l * qPochhammer q (A - l)) *
            ∑ j ∈ range (n + 1), gaussian q n j * q ^ j.choose 2 * (-q ^ (l + m + 1)) ^ j := by
        refine sum_congr rfl fun l hl => ?_
        rw [mem_range] at hl
        have hp := Kashaev.qPochhammer_ne_zero hq (show l + m < N by omega)
        rw [Kashaev.sum_gaussian_mul_pow, show b + l = l + m + n by omega, Kashaev.qPochhammer_add,
          mul_left_comm _ (qPochhammer q (l + m)), mul_div_mul_left _ _ hp, mul_div_right_comm]
        simp only [neg_mul, ← sub_eq_add_neg, ← pow_add]
        refine congrArg _ (prod_congr rfl fun r _ => ?_)
        congr 2
        omega
    _ = ∑ j ∈ range (n + 1), gaussian q n j * q ^ j.choose 2 * (-q ^ (m + 1)) ^ j *
          ∑ l ∈ range (A + 1), (-1) ^ l * q ^ l.choose 2 * (q ^ ((j : ℤ) + 1 - A)) ^ l /
            (qPochhammer q l * qPochhammer q (A - l)) := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
        rw [show q ^ ((j : ℤ) + 1 - A) = q ^ j * q ^ (1 - (A : ℤ)) by
          rw [← zpow_natCast, ← zpow_add₀ hq0]; ring_nf, neg_pow (q ^ (l + m + 1)),
          neg_pow (q ^ (m + 1)), mul_pow (q ^ j), ← pow_mul, ← pow_mul, ← pow_mul,
          show (l + m + 1) * j = (m + 1) * j + j * l by ring, pow_add]
        ring
    _ = (∑ j ∈ range (n + 1), gaussian q n j * q ^ j.choose 2 * (-q ^ (m + 1)) ^ j *
          descSymbol q j A) / qPochhammer q A := by
        rw [sum_div]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_div_qPochhammer_eq_prod hq (show A < N by omega), ← mul_div_assoc]
        congr 2
        rw [descSymbol, ← prod_range_reflect]
        refine prod_congr rfl fun r hr => ?_
        rw [mem_range] at hr
        rw [← zpow_natCast, ← zpow_add₀ hq0]
        congr 2
        omega
    _ = _ := by
        rw [sum_gaussian_mul_descSymbol q]
        rcases lt_or_ge n A with h | h
        · simp [descSymbol_eq_zero h]
        rw [neg_pow (q ^ (m + 1)), ← pow_mul, pow_add q (A.choose 2), show b - a = n - A by omega]
        simp only [← pow_add]
        rw [prod_congr rfl fun r _ => show 1 - q ^ (m + 1 + (A + r)) = 1 - q ^ (a + r + 1) by
          congr 2; omega]
        ring

/-- The convolution with the weights `q ^ ((b + 1) m)`. -/
theorem sum_pow_mul_qPochhammer_div (hq : IsPrimitiveRoot q N) {a : ℕ} (ha : a < N) (b : ℕ) :
    ∑ m ∈ range (a + 1), q ^ ((b + 1) * m) * qPochhammer q (b + (a - m)) /
        (qPochhammer q m * qPochhammer q (a - m)) = qPochhammer q b / qPochhammer q a := by
  induction a generalizing b with
  | zero => simp [qPochhammer]
  | succ a ih =>
    have hp : ∀ n, n ≤ a + 1 → qPochhammer q n ≠ 0 := fun n hn =>
      Kashaev.qPochhammer_ne_zero hq (by omega)
    have hf : 1 - q ^ (a + 1) ≠ 0 :=
      right_ne_zero_of_mul (Kashaev.qPochhammer_succ q a ▸ hp (a + 1) le_rfl)
    set f : ℕ → K := fun m => q ^ ((b + 1) * m) * qPochhammer q (b + (a + 1 - m)) /
      (qPochhammer q m * qPochhammer q (a + 1 - m)) with hf'
    have h1 : ∀ m ∈ range (a + 1), (1 - q ^ (m + 1)) * f (m + 1) =
        q ^ (b + 1) * (q ^ ((b + 1) * m) * qPochhammer q (b + (a - m)) /
          (qPochhammer q m * qPochhammer q (a - m))) := by
      intro m hm
      rw [mem_range] at hm
      have := hp m (by omega)
      have := hp (a - m) (by omega)
      have := right_ne_zero_of_mul (Kashaev.qPochhammer_succ q m ▸ hp (m + 1) (by omega))
      simp only [hf', Nat.add_sub_add_right, Kashaev.qPochhammer_succ q m]
      generalize 1 - q ^ (m + 1) = u at this ⊢
      rw [Nat.mul_succ, pow_add]
      field_simp
    have h2 : ∀ m ∈ range (a + 1), q ^ m * (1 - q ^ (a + 1 - m)) * f m =
        q ^ ((b + 1 + 1) * m) * qPochhammer q (b + 1 + (a - m)) /
          (qPochhammer q m * qPochhammer q (a - m)) := by
      intro m hm
      rw [mem_range] at hm
      have := hp m (by omega)
      have := hp (a - m) (by omega)
      simp only [hf']
      rw [show a + 1 - m = a - m + 1 by omega, show b + 1 + (a - m) = b + (a - m + 1) by omega,
        Kashaev.qPochhammer_succ q (a - m)]
      have := right_ne_zero_of_mul
        (Kashaev.qPochhammer_succ q (a - m) ▸ hp (a - m + 1) (by omega))
      generalize 1 - q ^ (a - m + 1) = u at this ⊢
      rw [add_mul (b + 1) 1, one_mul, pow_add]
      field_simp
    calc ∑ m ∈ range (a + 1 + 1), f m
        = (∑ m ∈ range (a + 1 + 1), ((1 - q ^ m) * f m + q ^ m * (1 - q ^ (a + 1 - m)) * f m)) /
            (1 - q ^ (a + 1)) := by
          rw [eq_div_iff hf, sum_mul]
          refine sum_congr rfl fun m hm => ?_
          rw [mem_range] at hm
          rw [show q ^ (a + 1) = q ^ m * q ^ (a + 1 - m) by rw [← pow_add]; congr 1; omega]
          ring
      _ = _ := by
          rw [sum_add_distrib, sum_range_succ' (fun m => (1 - q ^ m) * f m),
            sum_range_succ (fun m => q ^ m * (1 - q ^ (a + 1 - m)) * f m), sum_congr rfl h1,
            sum_congr rfl h2, ← mul_sum, ih (by omega) b, ih (by omega) (b + 1),
            Kashaev.qPochhammer_succ q b, Kashaev.qPochhammer_succ q a]
          have := hp a (by omega)
          simp only [pow_zero, sub_self, zero_mul, add_zero, Nat.sub_self, mul_zero]
          field_simp
          ring

/-- The summand at the jumps `C` and `a - C` of a crossing pair and the residue `s`. -/
def kernel (q : K) (s a C : ℕ) : K :=
  (-1) ^ (a - C) * q ^ ((a + 1).choose 2 + (C + 1).choose 2) * descSymbol q s C *
      qPochhammer q (s + (a - C)) /
    (qPochhammer q C ^ 2 * qPochhammer q (a - C) * qPochhammer q a)

/-- **The value of the kernel.** -/
theorem sum_kernel (hq : IsPrimitiveRoot q N) {a b : ℕ} (ha : a < N) (hb : b < N) :
    ∑ C ∈ range (a + 1), ∑ s ∈ range N, q ^ (s + 1) * descSymbol q s b * kernel q s a C =
      if a ≤ b then q ^ ((a : ℤ) ^ 2 - a * b - (b : ℤ) ^ 2 - b) * qPochhammer q b ^ 3 /
        (qPochhammer q a ^ 3 * qPochhammer q (b - a)) else 0 := by
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have hN : 0 < N := by omega
  have hp : ∀ n, n < N → qPochhammer q n ≠ 0 := fun n => Kashaev.qPochhammer_ne_zero hq
  set Z : ℕ → ℕ → K := fun C m =>
    (-1) ^ (a - C) * q ^ ((a + 1).choose 2 + (C + 1).choose 2) /
    (qPochhammer q C * qPochhammer q (a - C) * qPochhammer q a) *
      (gaussian q b m * q ^ ((C - m) * (b - m)) / qPochhammer q (C - m) *
        (qPochhammer q (b + (C - m)) * qPochhammer q (b + (C - m) + (a - C)) *
          (q ^ ((b + (C - m) + 1) * (b + (C - m) + (a - C))))⁻¹)) with hZ
  have h1 : ∀ C ∈ range (a + 1),
      ∑ s ∈ range N, q ^ (s + 1) * descSymbol q s b * kernel q s a C =
      ∑ m ∈ range (C + 1), Z C m := by
    intro C hC
    rw [mem_range] at hC
    simp only [hZ, ← sum_descSymbol_mul hq hN, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [kernel]
    calc _ = q ^ (s + 1) * ((-1) ^ (a - C) * q ^ ((a + 1).choose 2 + (C + 1).choose 2)) *
          qPochhammer q (s + (a - C)) /
            (qPochhammer q C ^ 2 * qPochhammer q (a - C) * qPochhammer q a) *
              (descSymbol q s b * descSymbol q s C) := by ring
      _ = _ := by
          rw [descSymbol_mul_descSymbol hq s hb (by omega), ← mul_assoc, mul_sum]
          refine sum_congr rfl fun m _ => ?_
          have := hp C (by omega)
          field_simp
  rw [sum_congr rfl h1, sum_triangle]
  have h2 : ∀ m ∈ range (a + 1), ∑ l ∈ range (a - m + 1), Z (m + l) m =
      if a ≤ b then q ^ ((a : ℤ) ^ 2 - a * b - (b : ℤ) ^ 2 - b) * qPochhammer q b ^ 2 /
        (qPochhammer q a ^ 2 * qPochhammer q (b - a)) *
          (q ^ ((b + 1) * m) * qPochhammer q (b + (a - m)) /
            (qPochhammer q m * qPochhammer q (a - m))) else 0 := by
    intro m hm
    rw [mem_range] at hm
    rcases lt_or_ge b m with hmb | hmb
    · rw [if_neg (by omega)]
      exact sum_eq_zero fun l _ => by simp [hZ, gaussian_eq_zero_of_lt q hmb]
    have hterm : ∀ l ∈ range (a - m + 1), Z (m + l) m =
        (-1) ^ (a - m) * gaussian q b m * qPochhammer q (b + (a - m)) *
          q ^ ((a + 1).choose 2 + (m + 1).choose 2) /
            (q ^ ((b + 1) * (b + (a - m))) * qPochhammer q a) *
        ((-1) ^ l * q ^ l.choose 2 * (q ^ (1 - ((a - m : ℕ) : ℤ))) ^ l * qPochhammer q (b + l) /
          (qPochhammer q (l + m) * (qPochhammer q l * qPochhammer q (a - m - l)))) := by
      intro l hl
      rw [mem_range] at hl
      simp only [hZ, Nat.add_sub_cancel_left, ← Nat.sub_sub]
      rw [show b + l + (a - m - l) = b + (a - m) by omega, add_comm l m]
      have hs : (-1 : K) ^ (a - m - l) = (-1) ^ (a - m) * (-1) ^ l := by
        rw [← pow_add, show a - m + l = a - m - l + 2 * l by omega, pow_add _ (a - m - l),
          pow_mul]
        simp
      have he : q ^ ((a + 1).choose 2 + (m + l + 1).choose 2) * q ^ (l * (b - m)) *
          (q ^ ((b + l + 1) * (b + (a - m))))⁻¹ =
          q ^ ((a + 1).choose 2 + (m + 1).choose 2) * (q ^ ((b + 1) * (b + (a - m))))⁻¹ *
            q ^ l.choose 2 * (q ^ (1 - ((a - m : ℕ) : ℤ))) ^ l := by
        rw [choose_two_runs, choose_two_succ l]
        simp only [← zpow_natCast q, ← zpow_natCast (q ^ (_ : ℤ)), ← zpow_mul, ← zpow_neg,
          ← zpow_add₀ hq0]
        congr 1
        push_cast [Nat.cast_sub hmb, Nat.cast_sub (show m ≤ a by omega)]
        ring
      rw [hs]
      linear_combination (norm := ring) ((-1 : K) ^ (a - m) * (-1) ^ l * gaussian q b m *
        qPochhammer q (b + l) * qPochhammer q (b + (a - m)) /
          (qPochhammer q (m + l) * qPochhammer q (a - m - l) * qPochhammer q a *
            qPochhammer q l)) * he
    rw [sum_congr rfl hterm, ← mul_sum, sum_shifted_binomial hq hmb (by omega) ha hb]
    split_ifs with hab
    · rw [gaussian_eq_div hq hmb hb,
        descSymbol_eq_div hq (show a - m ≤ b - m by omega) (by omega),
        show b - m - (a - m) = b - a by omega]
      have hprod : qPochhammer q a * ∏ r ∈ range (b - a), (1 - q ^ (a + r + 1)) =
          qPochhammer q b := by
        rw [← Kashaev.qPochhammer_add, Nat.add_sub_cancel' hab]
      have hS : ((-1 : K) ^ (a - m)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
      have he : q ^ ((a + 1).choose 2 + (m + 1).choose 2) *
          q ^ ((a - m).choose 2 + (m + 1) * (a - m)) * (q ^ ((b + 1) * (b + (a - m))))⁻¹ =
          q ^ ((a : ℤ) ^ 2 - a * b - (b : ℤ) ^ 2 - b) * q ^ ((b + 1) * m) := by
        have hc : (a + 1).choose 2 + (m + 1).choose 2 +
            ((a - m).choose 2 + (m + 1) * (a - m)) = a ^ 2 + a := by
          rw [sq_add_self]
          obtain ⟨A, rfl⟩ : ∃ A, a = m + A := ⟨a - m, by omega⟩
          rw [Nat.add_sub_cancel_left, choose_two_runs, choose_two_succ A]
          ring
        rw [← pow_add, hc]
        simp only [← zpow_natCast q, ← zpow_neg, ← zpow_add₀ hq0]
        congr 1
        push_cast [Nat.cast_sub (show m ≤ a by omega)]
        ring
      have := hp m (by omega)
      have := hp (b - m) (by omega)
      have := hp a ha
      have := hp (a - m) (by omega)
      have := hp (b - a) (by omega)
      generalize hP : ∏ r ∈ range (b - a), (1 - q ^ (a + r + 1)) = P at hprod ⊢
      rw [← hprod]
      linear_combination (norm := (field_simp; ring)) (qPochhammer q (b + (a - m)) * P ^ 2 /
        (qPochhammer q m * qPochhammer q (a - m) * qPochhammer q (b - a))) *
          ((-1 : K) ^ (a - m)) ^ 2 * he +
        (q ^ ((a : ℤ) ^ 2 - a * b - (b : ℤ) ^ 2 - b) * q ^ ((b + 1) * m) *
          qPochhammer q (b + (a - m)) * P ^ 2 /
            (qPochhammer q m * qPochhammer q (a - m) * qPochhammer q (b - a))) * hS
    · simp [descSymbol_eq_zero (show b - m < a - m by omega)]
  rw [sum_congr rfl h2]
  split_ifs with hab
  · rw [← mul_sum, sum_pow_mul_qPochhammer_div hq ha]
    ring
  · simp

end VolumeConjecture.Expansion.SevenFive

end

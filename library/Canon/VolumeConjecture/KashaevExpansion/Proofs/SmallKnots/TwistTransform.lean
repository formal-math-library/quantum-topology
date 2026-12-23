/-
The triangular transformation whose square is the twist of a root-of-unity sum.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.QIdentities

/-!
# The square root of the twist

Let `q` be a primitive `N`-th root of unity and
`L f n = ∑ⱼ (-1) ^ j q ^ C(j + 1, 2) f j / (q)_{n - j}`.  By the q-binomial theorem `L` sends
`1 / (q)` to `1` and its square is the twist `f ↦ ∑ⱼ [n, j] q ^ (j² + j) f j`; its transpose sends
the weight `q ^ n (q)ₙ²` to `q⁻¹ (q)ₙ (q⁻¹)ₙ` by the q-Chu–Vandermonde sum.  With the
q-Vandermonde convolution these turn the state sums of `7₂` and `7₄` into double twist sums.

## Main definitions

* `VolumeConjecture.Expansion.twistRoot`: the transformation `L`.
* `VolumeConjecture.Expansion.twistSum`: the twist of the constant one.

## Main results

* `VolumeConjecture.Expansion.twistRoot_twistRoot`: the square of `L` is the twist.
* `VolumeConjecture.Expansion.sum_mul_twistRoot`: the transpose of `L` at the weight.
* `VolumeConjecture.Expansion.twistRoot_convolution`: the convolution with a twist.
-/

noncomputable section

open Finset Canon
open Canon.MelvinMorton (gaussian gaussian_zero_right gaussian_eq_zero_of_lt)

namespace VolumeConjecture.Expansion

variable {R K : Type*} [CommRing R] [Field K] {q : K} {N : ℕ}

/-- **The q-Vandermonde convolution.** -/
theorem gaussian_add_eq_sum (q : R) (a c p : ℕ) :
    gaussian q (a + c) p = ∑ u ∈ range (p + 1),
      q ^ (u * (c - (p - u))) * gaussian q a u * gaussian q c (p - u) := by
  induction c generalizing p with
  | zero =>
    rw [sum_range_succ, sum_eq_zero fun u hu => ?_]
    · simp [gaussian_zero_right]
    · rw [gaussian_eq_zero_of_lt q (show 0 < p - u by have := mem_range.1 hu; omega), mul_zero]
  | succ c ih =>
    cases p with
    | zero => simp [gaussian_zero_right]
    | succ p =>
      rw [← add_assoc, gaussian, ih p, ih (p + 1), sum_range_succ _ (p + 1),
        sum_range_succ _ (p + 1), Nat.sub_self, gaussian_zero_right, gaussian_zero_right]
      rw [mul_add, mul_sum, ← add_assoc, ← sum_add_distrib]
      refine congrArg₂ (· + ·) (sum_congr rfl fun u hu => ?_) ?_
      · rw [mem_range] at hu
        rw [show p + 1 - u = p - u + 1 by omega, gaussian,
          show c + 1 - (p - u + 1) = c - (p - u) by omega]
        rcases Nat.lt_or_ge c (p - u + 1) with h | h
        · rw [gaussian_eq_zero_of_lt q h]
          ring
        · obtain ⟨e, he⟩ : ∃ e, c = p - u + 1 + e := ⟨c - (p - u + 1), by omega⟩
          obtain ⟨l, hl⟩ : ∃ l, p = u + l := ⟨p - u, by omega⟩
          subst he hl
          rw [Nat.add_sub_cancel_left, show l + 1 + e - l = e + 1 by omega,
            Nat.add_sub_cancel_left]
          ring
      · simp only [Nat.sub_zero]
        ring

/-- The sum `∑ᵢ [n, i] q ^ (i²) z ^ i`. -/
def squareSum (q z : R) (n : ℕ) : R := ∑ i ∈ range (n + 1), gaussian q n i * q ^ (i * i) * z ^ i

/-- One step of the Pascal recursion of the sum with squares. -/
theorem squareSum_succ (q z : R) (n : ℕ) :
    squareSum q z (n + 1) = squareSum q (z * q) n + z * q * squareSum q (z * q ^ 2) n := by
  rw [squareSum, sum_range_succ', squareSum, squareSum, mul_sum,
    sum_range_succ' (fun i => gaussian q n i * q ^ (i * i) * (z * q) ^ i) n]
  have h : ∀ i, gaussian q (n + 1) (i + 1) * q ^ ((i + 1) * (i + 1)) * z ^ (i + 1) =
      z * q * (gaussian q n i * q ^ (i * i) * (z * q ^ 2) ^ i) +
        gaussian q n (i + 1) * q ^ ((i + 1) * (i + 1)) * (z * q) ^ (i + 1) := fun i => by
    rw [gaussian]
    ring
  rw [sum_congr rfl fun i _ => h i, sum_add_distrib,
    sum_range_succ (fun i => gaussian q n (i + 1) * q ^ ((i + 1) * (i + 1)) * (z * q) ^ (i + 1)),
    gaussian_eq_zero_of_lt q (Nat.lt_succ_self n)]
  simp only [gaussian_zero_right, pow_zero, zero_mul, add_zero, mul_one]
  ring

/-- **The q-Vandermonde convolution** for sums with squares. -/
theorem sum_gaussian_mul_squareSum (q : R) (b m : ℕ) (z : R) :
    ∑ d ∈ range (b + 1), gaussian q b d * q ^ (d * d) * z ^ d * squareSum q (z * q ^ (b + d)) m =
      squareSum q z (b + m) := by
  induction b generalizing z with
  | zero => simp [gaussian_zero_right]
  | succ b ih =>
    rw [show b + 1 + m = b + m + 1 by omega, squareSum_succ, ← ih (z * q), ← ih (z * q ^ 2),
      mul_sum, sum_range_succ', sum_range_succ' (fun d => gaussian q b d * q ^ (d * d) *
        (z * q) ^ d * squareSum q (z * q * q ^ (b + d)) m) b]
    have h : ∀ d, gaussian q (b + 1) (d + 1) * q ^ ((d + 1) * (d + 1)) * z ^ (d + 1) *
          squareSum q (z * q ^ (b + 1 + (d + 1))) m =
        z * q * (gaussian q b d * q ^ (d * d) * (z * q ^ 2) ^ d *
          squareSum q (z * q ^ 2 * q ^ (b + d)) m) +
        gaussian q b (d + 1) * q ^ ((d + 1) * (d + 1)) * (z * q) ^ (d + 1) *
          squareSum q (z * q * q ^ (b + (d + 1))) m := fun d => by
      rw [gaussian, show z * q ^ (b + 1 + (d + 1)) = z * q ^ 2 * q ^ (b + d) by ring,
        show z * q * q ^ (b + (d + 1)) = z * q ^ 2 * q ^ (b + d) by ring]
      ring
    rw [sum_congr rfl fun d _ => h d, sum_add_distrib,
      sum_range_succ (fun d => gaussian q b (d + 1) * q ^ ((d + 1) * (d + 1)) *
        (z * q) ^ (d + 1) * squareSum q (z * q * q ^ (b + (d + 1))) m),
      gaussian_eq_zero_of_lt q (Nat.lt_succ_self b)]
    simp only [gaussian_zero_right, pow_zero, add_zero, mul_one, zero_mul]
    rw [show z * q ^ (b + 1) = z * q * q ^ b by ring]
    ring

/-- The transformation `L f n = ∑ⱼ (-1) ^ j q ^ C(j + 1, 2) f j / (q)_{n - j}`. -/
def twistRoot (q : K) (f : ℕ → K) (n : ℕ) : K :=
  ∑ j ∈ range (n + 1), (-1) ^ j * q ^ (j + 1).choose 2 * f j / qPochhammer q (n - j)

/-- The twist of the constant one, `∑ₖ [n, k] q ^ (k² + k)`. -/
def twistSum (q : R) (n : ℕ) : R := ∑ k ∈ range (n + 1), gaussian q n k * q ^ (k ^ 2 + k)

/-- The twist of one is a sum with squares. -/
theorem twistSum_eq_squareSum (q : R) (n : ℕ) : twistSum q n = squareSum q q n :=
  sum_congr rfl fun k _ => by rw [pow_add, sq, mul_assoc]

/-- The transformation of a function depends only on its values up to the argument. -/
theorem twistRoot_congr {f g : ℕ → K} {n : ℕ} (h : ∀ j ≤ n, f j = g j) :
    twistRoot q f n = twistRoot q g n :=
  sum_congr rfl fun j hj => by rw [h j (Nat.lt_succ_iff.1 (mem_range.1 hj))]

/-- The inverse symbols go to one. -/
theorem twistRoot_inv (hq : IsPrimitiveRoot q N) {n : ℕ} (hn : n < N) :
    twistRoot q (fun j => (qPochhammer q j)⁻¹) n = 1 := by
  refine (sum_congr rfl fun j _ => ?_).trans (sum_div_qPochhammer_eq_one hq hn)
  rw [div_mul_eq_div_div, div_eq_mul_inv _ (qPochhammer q j)]

/-- The triangular number after `n`. -/
theorem choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]

/-- The exponent of two consecutive runs. -/
theorem choose_two_runs (a b : ℕ) :
    (a + b + 1).choose 2 = (a + 1).choose 2 + (b + 1).choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc a b 1, choose_two_succ (a + b + 1), choose_two_succ (b + 1), Nat.mul_succ, ih]
    omega

/-- The exponent of the twist. -/
theorem sq_add_self (j : ℕ) : j ^ 2 + j = (j + 1).choose 2 + (j + 1).choose 2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [choose_two_succ (j + 1)]
    linarith

/-- A Gaussian coefficient as a quotient. -/
theorem gaussian_eq_div (hq : IsPrimitiveRoot q N) {n k : ℕ} (hk : k ≤ n) (hn : n < N) :
    gaussian q n k = qPochhammer q n / (qPochhammer q k * qPochhammer q (n - k)) := by
  rw [eq_div_iff (mul_ne_zero (Kashaev.qPochhammer_ne_zero hq (by omega))
    (Kashaev.qPochhammer_ne_zero hq (by omega))), Kashaev.gaussian_mul_qPochhammer q n k hk]

/-- A double sum over `j ≤ i ≤ n` by its lower index. -/
theorem sum_triangle (n : ℕ) (F : ℕ → ℕ → K) :
    ∑ i ∈ range (n + 1), ∑ j ∈ range (i + 1), F i j =
      ∑ j ∈ range (n + 1), ∑ s ∈ range (n - j + 1), F (j + s) j := by
  rw [sum_comm' (t' := range (n + 1)) (s' := fun j => Ico j (n + 1))
    fun i j => by simp only [mem_range, mem_Ico]; omega]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [sum_Ico_eq_sum_range, show n + 1 - j = n - j + 1 by omega]

/-- **The square of the transformation is the twist.** -/
theorem twistRoot_twistRoot (hq : IsPrimitiveRoot q N) (f : ℕ → K) {n : ℕ} (hn : n < N) :
    twistRoot q (twistRoot q f) n =
      ∑ j ∈ range (n + 1), gaussian q n j * q ^ (j ^ 2 + j) * f j := by
  calc twistRoot q (twistRoot q f) n
      = ∑ i ∈ range (n + 1), ∑ j ∈ range (i + 1), (-1) ^ i * q ^ (i + 1).choose 2 *
          ((-1) ^ j * q ^ (j + 1).choose 2 * f j / qPochhammer q (i - j)) /
            qPochhammer q (n - i) :=
        sum_congr rfl fun i _ => by rw [twistRoot, mul_sum, sum_div]
    _ = _ := by
      rw [sum_triangle]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      have hj0 := Kashaev.qPochhammer_ne_zero hq (show j < N by omega)
      have hsum : ∑ s ∈ range (n - j + 1), (-1) ^ s * q ^ s.choose 2 * (q ^ (j + 1)) ^ s /
          (qPochhammer q s * qPochhammer q (n - j - s)) =
            qPochhammer q n / (qPochhammer q j * qPochhammer q (n - j)) := by
        rw [sum_div_qPochhammer_eq_quotient hq (by omega) (show j < N by omega),
          Nat.add_sub_cancel' (show j ≤ n by omega)]
      rw [gaussian_eq_div hq (by omega) (by omega), ← hsum, sum_mul, sum_mul]
      refine sum_congr rfl fun s _ => ?_
      rw [Nat.add_sub_cancel_left, Nat.sub_add_eq, choose_two_runs, pow_add (-1 : K),
        sq_add_self, choose_two_succ s]
      have h1 : (-1 : K) ^ j * (-1) ^ j = 1 := by rw [← mul_pow]; simp
      linear_combination (norm := ring) ((q ^ (j + 1).choose 2) ^ 2 * q ^ (j * s) * q ^ s.choose 2 *
        q ^ s * (-1) ^ s * f j * (qPochhammer q s)⁻¹ * (qPochhammer q (n - j - s))⁻¹) * h1

/-- The square at the constant one. -/
theorem twistRoot_twistRoot_one (hq : IsPrimitiveRoot q N) {n : ℕ} (hn : n < N) :
    twistRoot q (twistRoot q fun _ => 1) n = twistSum q n := by
  simp [twistRoot_twistRoot hq _ hn, twistSum]

/-- The alternating sum of shifted products. -/
theorem sum_alternating_prod (hq : IsPrimitiveRoot q N) {M : ℕ} (hM : M < N) (b : K) :
    ∑ m ∈ range (M + 1), (-1) ^ m * q ^ m.choose 2 * (∏ r ∈ range (M - m), (1 - b * q ^ r)) /
        (qPochhammer q m * qPochhammer q (M - m)) =
      (-1) ^ M * q ^ M.choose 2 * b ^ M / qPochhammer q M := by
  calc _ = ∑ m ∈ range (M + 1), ∑ l ∈ range (M - m + 1), (-1) ^ m * q ^ m.choose 2 /
          qPochhammer q m * ((-1) ^ l * q ^ l.choose 2 * b ^ l /
            (qPochhammer q l * qPochhammer q (M - m - l))) := by
        refine sum_congr rfl fun m _ => ?_
        rw [← mul_sum, sum_div_qPochhammer_eq_prod hq (show M - m < N by omega)]
        ring
    _ = ∑ l ∈ range (M + 1), (-1) ^ l * q ^ l.choose 2 * b ^ l / qPochhammer q l *
          ∑ m ∈ range (M - l + 1), (-1) ^ m * q ^ m.choose 2 * 1 ^ m /
            (qPochhammer q m * qPochhammer q (M - l - m)) := by
        rw [sum_comm' (t' := range (M + 1)) (s' := fun l => range (M - l + 1))
          fun m l => by simp only [mem_range]; omega]
        refine sum_congr rfl fun l _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun m _ => ?_
        rw [Nat.sub_right_comm M l m]
        ring
    _ = _ := by
        rw [sum_eq_single_of_mem M (by simp)]
        · simp [qPochhammer]
        intro l hl hne
        rw [mem_range] at hl
        rw [sum_div_qPochhammer_eq_prod hq (show M - l < N by omega),
          prod_eq_zero (mem_range.2 (show 0 < M - l by omega)) (by simp), zero_div, mul_zero]

/-- **The transpose at the weight.** -/
theorem sum_mul_twistRoot (hq : IsPrimitiveRoot q N) (g : ℕ → K) :
    ∑ n ∈ range N, q ^ n * qPochhammer q n ^ 2 * twistRoot q g n =
      q⁻¹ * ∑ j ∈ range N, qPochhammer q j * qPochhammer q⁻¹ j * g j := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have : NeZero N := ⟨hN.ne'⟩
  have hq0 : q ≠ 0 := hq.ne_zero hN.ne'
  obtain ⟨P, rfl⟩ : ∃ P, N = P + 1 := ⟨N - 1, by omega⟩
  have hroot : q⁻¹ = q ^ P := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hq.pow_eq_one])
  have hP : (-1) ^ P * q ^ (P + 1).choose 2 = 1 := by
    have h1 := Kashaev.qPochhammer_mul_inv hq (n := P) (by omega)
    have h2 := Kashaev.qPochhammer_mul_inv hq (n := 0) (by omega)
    simp only [qPochhammer, Nat.add_sub_cancel, Nat.sub_self, range_zero, prod_empty, one_mul,
      Nat.sub_zero, mul_one] at h1 h2
    have h3 := Kashaev.qPochhammer_inv hq0 P
    rw [qPochhammer, h1, ← h2, qPochhammer] at h3
    have h4 := Kashaev.qPochhammer_ne_zero hq (show P < P + 1 by omega)
    rw [qPochhammer] at h4
    field_simp at h3
    rw [h3, ← mul_pow]
    simp
  calc _ = ∑ n ∈ range (P + 1), ∑ j ∈ range (n + 1), q ^ n * qPochhammer q n ^ 2 *
          ((-1) ^ j * q ^ (j + 1).choose 2 * g j / qPochhammer q (n - j)) :=
        sum_congr rfl fun n _ => mul_sum ..
    _ = ∑ j ∈ range (P + 1), ∑ s ∈ range (P - j + 1),
          q ^ (j + s) * qPochhammer q (j + s) ^ 2 *
            ((-1) ^ j * q ^ (j + 1).choose 2 * g j / qPochhammer q (j + s - j)) :=
        sum_triangle P _
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      obtain ⟨M, rfl⟩ : ∃ M, P = j + M := ⟨P - j, by omega⟩
      rw [Nat.add_sub_cancel_left, ← sum_range_reflect]
      have hterm : ∀ m ∈ range (M + 1),
          q ^ (j + (M + 1 - 1 - m)) * qPochhammer q (j + (M + 1 - 1 - m)) ^ 2 *
            ((-1) ^ j * q ^ (j + 1).choose 2 * g j /
              qPochhammer q (j + (M + 1 - 1 - m) - j)) =
          (-1) ^ j * q ^ (j + 1).choose 2 * g j * q ^ (j + M) * qPochhammer q j *
            (qPochhammer q M * qPochhammer q⁻¹ j) *
              ((-1) ^ m * q ^ m.choose 2 * (∏ r ∈ range (M - m), (1 - q ^ (j + 1) * q ^ r)) /
                (qPochhammer q m * qPochhammer q (M - m))) := by
        intro m hm
        rw [mem_range] at hm
        have h1 := Kashaev.qPochhammer_mul_inv hq (show m < j + M + 1 by omega)
        have h2 := Kashaev.qPochhammer_mul_inv hq (show j < j + M + 1 by omega)
        rw [show j + M + 1 - 1 - m = j + (M - m) by omega] at h1
        rw [show j + M + 1 - 1 - j = M by omega, ← h1, Kashaev.qPochhammer_inv hq0 m] at h2
        have hp : qPochhammer q (j + (M - m)) =
            qPochhammer q j * ∏ r ∈ range (M - m), (1 - q ^ (j + 1) * q ^ r) := by
          rw [qPochhammer_mul_prod]
        have hm0 := Kashaev.qPochhammer_ne_zero hq (show m < j + M + 1 by omega)
        rw [Nat.add_sub_cancel, Nat.add_sub_cancel_left, h2, hp]
        have e : q ^ (j + M) * (q ^ (m + 1).choose 2)⁻¹ =
            q ^ (j + (M - m)) * (q ^ m.choose 2)⁻¹ := by
          rw [choose_two_succ, pow_add q (m.choose 2), show j + M = j + (M - m) + m by omega,
            pow_add q (j + (M - m))]
          field_simp
        have hu : ((-1 : K) ^ m * (-1) ^ m) * (qPochhammer q m * (qPochhammer q m)⁻¹) *
            (q ^ m.choose 2 * (q ^ m.choose 2)⁻¹) = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hm0, mul_inv_cancel₀ (pow_ne_zero _ hq0)]
          simp
        generalize ∏ r ∈ range (M - m), (1 - q ^ (j + 1) * q ^ r) = X
        linear_combination (-((-1) ^ j * q ^ (j + 1).choose 2 * g j * qPochhammer q j ^ 2 * X ^ 2 *
          (qPochhammer q (M - m))⁻¹ * qPochhammer q m * (qPochhammer q m)⁻¹ * (-1) ^ m * (-1) ^ m *
            q ^ m.choose 2)) * e + (-((-1) ^ j * q ^ (j + 1).choose 2 * g j * qPochhammer q j ^ 2 *
          X ^ 2 * (qPochhammer q (M - m))⁻¹ * q ^ (j + (M - m)))) * hu
      rw [sum_congr rfl hterm, ← mul_sum, sum_alternating_prod hq (by omega)]
      have hexp : (j + M + 1).choose 2 = (j + 1).choose 2 + (M.choose 2 + (j + 1) * M) := by
        rw [choose_two_runs, choose_two_succ M]
        ring
      rw [hexp, pow_add (-1 : K), pow_add q ((j + 1).choose 2), pow_add q (M.choose 2)] at hP
      have hM0 := Kashaev.qPochhammer_ne_zero hq (show M < j + M + 1 by omega)
      have hd : qPochhammer q M * (qPochhammer q M)⁻¹ = 1 := mul_inv_cancel₀ hM0
      rw [← hroot, ← pow_mul]
      linear_combination (q⁻¹ * qPochhammer q j * qPochhammer q⁻¹ j * g j *
        qPochhammer q M * (qPochhammer q M)⁻¹) * hP +
          (q⁻¹ * qPochhammer q j * qPochhammer q⁻¹ j * g j) * hd

/-- **The convolution with a twist.** -/
theorem twistRoot_convolution (hq : IsPrimitiveRoot q N) (h : ℕ → K) {m : ℕ} (hm : m < N) :
    twistRoot q (fun n => ∑ b ∈ range (n + 1), qPochhammer q b * h b *
        ((-1) ^ (n - b) * q ^ (n - b + 1).choose 2 / qPochhammer q (n - b) *
          ∑ d ∈ range (b + 1), q ^ (d ^ 2 + d + d * (n - b)) /
            (qPochhammer q d * qPochhammer q (b - d)))) m =
      twistRoot q h m * twistSum q m := by
  calc _ = ∑ n ∈ range (m + 1), ∑ b ∈ range (n + 1), (-1) ^ n * q ^ (n + 1).choose 2 *
        (qPochhammer q b * h b *
          ((-1) ^ (n - b) * q ^ (n - b + 1).choose 2 / qPochhammer q (n - b) *
            ∑ d ∈ range (b + 1), q ^ (d ^ 2 + d + d * (n - b)) /
              (qPochhammer q d * qPochhammer q (b - d)))) / qPochhammer q (m - n) :=
        sum_congr rfl fun n _ => by rw [mul_sum, sum_div]
    _ = _ := by
      rw [sum_triangle, twistRoot, sum_mul]
      refine sum_congr rfl fun b hb => ?_
      rw [mem_range] at hb
      have hv := sum_gaussian_mul_squareSum q b (m - b) q
      rw [show b + (m - b) = m by omega, ← twistSum_eq_squareSum] at hv
      rw [← hv]
      simp only [squareSum, mul_sum, sum_div]
      rw [sum_comm]
      refine sum_congr rfl fun d hd => sum_congr rfl fun s hs => ?_
      rw [mem_range] at hd hs
      rw [Nat.add_sub_cancel_left, show m - (b + s) = m - b - s by omega,
        gaussian_eq_div hq (show d ≤ b by omega) (by omega),
        gaussian_eq_div hq (show s ≤ m - b by omega) (by omega), choose_two_runs,
        show (s + 1).choose 2 = s.choose 2 + s by
          rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]]
      have h1 : ((-1 : K) ^ s) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
      have h2 : s * s = s.choose 2 + s.choose 2 + s := by
        have h := sq_add_self s
        rw [choose_two_succ, sq] at h
        omega
      have hp := fun k (hk : k < N) => Kashaev.qPochhammer_ne_zero hq hk
      have := hp b (by omega)
      have := hp (m - b) (by omega)
      rw [h2]
      field_simp
      linear_combination (norm := ring_nf) ((-1) ^ b * h b * q ^ (b + 1).choose 2 * q ^ (b * s) *
        q ^ d * q ^ (d ^ 2) * q ^ (s * d) * (q ^ s.choose 2) ^ 2 * (q ^ s) ^ 2 *
          (qPochhammer q s)⁻¹ * (qPochhammer q d)⁻¹ * (qPochhammer q (b - d))⁻¹ *
            (qPochhammer q (m - b - s))⁻¹) * h1

end VolumeConjecture.Expansion

end

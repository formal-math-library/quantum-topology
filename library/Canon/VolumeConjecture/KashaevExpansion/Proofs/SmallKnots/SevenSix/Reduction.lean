/-
A finite q-series identity behind the reduced sum of 7₆.
-/
import Canon.Lemmas.ColoredJones.FigureEightSum
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.TwistTransform

/-!
# The reduced sum of the knot `7₆` at a root of unity

Let `q` be a primitive `N`-th root of unity and `Y = q ^ (-D)`.  For `b + d < N` the sum of the
jumps of `7₆` at the labels `(b, d)` is `(-1) ^ D q ^ C(D + 1, 2) / (q)_D²` summed against a
product `(Y)_{b+d}` and a polynomial in `Y` and `1 / Y`; by the q-binomial theorem, Newton's
formula and the q-Vandermonde convolution the polynomial is a combination of the sums
`∑ᵣ [M, r] q ^ r (Y)_r² / Y ^ r`, and the shift `D ↦ D - 1` of the weight lowers `M` to `0`.

## Main definitions

* `VolumeConjecture.Expansion.SevenSix.jumpTotal`: the sum of the jumps at two labels.

## Main results

* `VolumeConjecture.Expansion.SevenSix.jumpTotal_eq`: it is the summand of the reduced sum.
-/

noncomputable section

open Finset Canon
open Canon.MelvinMorton (gaussian gaussian_zero_right gaussian_eq_zero_of_lt gaussian_succ_mul)
open MelvinMorton (qPoch qPoch_succ qPoch_succ')

namespace VolumeConjecture.Expansion.SevenSix

section Ring

variable {R : Type*} [CommRing R]

/-- The two parts of the library share the Gaussian coefficients. -/
theorem gaussBinom_eq_gaussian (q : R) :
    ∀ n k, MelvinMorton.gaussBinom q n k = gaussian q n k
  | _, 0 => by simp [MelvinMorton.gaussBinom, gaussian]
  | 0, _ + 1 => rfl
  | n + 1, k + 1 => by
    rw [MelvinMorton.gaussBinom, gaussian, gaussBinom_eq_gaussian q n k,
      gaussBinom_eq_gaussian q n (k + 1)]

/-- The second Pascal rule. -/
theorem gaussian_succ_succ (q : R) (n k : ℕ) :
    gaussian q (n + 1) (k + 1) = q ^ (n - k) * gaussian q n k + gaussian q n (k + 1) := by
  rw [gaussian]
  linear_combination gaussian_succ_mul q n k

/-- The first factors of a product. -/
theorem qPoch_add (q z : R) (m n : ℕ) :
    qPoch q z (m + n) = qPoch q z m * qPoch q (z * q ^ m) n := by
  rw [qPoch, qPoch, qPoch, prod_range_add]
  refine congrArg _ (prod_congr rfl fun i _ => ?_)
  rw [pow_add, mul_assoc]

/-- **A finite q-Chu–Vandermonde sum** with a free parameter. -/
theorem sum_qPoch_mul_qPoch (q z w : R) (hzw : z * w = 1) (M : ℕ) (c : R) :
    ∑ l ∈ range (M + 1), gaussian q M l *
        ((-1) ^ l * q ^ (l + 1).choose 2 * w ^ l * qPoch q (c * z) l *
          qPoch q (c * q ^ (l + 1)) (M - l)) =
      qPoch q (q * w) M := by
  induction M generalizing c with
  | zero => simp [qPoch, gaussian_zero_right]
  | succ M ih =>
    set f : R → ℕ → R := fun c l => (-1) ^ l * q ^ (l + 1).choose 2 * w ^ l * qPoch q (c * z) l *
          qPoch q (c * q ^ (l + 1)) (M - l) with hf
    have h1 : ∀ l ∈ range (M + 1), gaussian q M l * ((-1) ^ l * q ^ (l + 1).choose 2 * w ^ l *
        qPoch q (c * z) l * qPoch q (c * q ^ (l + 1)) (M + 1 - l)) =
        (1 - c * q ^ (M + 1)) * (gaussian q M l * f c l) := fun l hl => by
      rw [mem_range] at hl
      rw [show M + 1 - l = M - l + 1 by omega, qPoch_succ,
        show c * q ^ (l + 1) * q ^ (M - l) = c * q ^ (M + 1) by
          rw [mul_assoc, ← pow_add]; congr 2; omega]
      simp only [hf]
      ring
    have h2 : ∀ l ∈ range (M + 1), q ^ (M - l) * gaussian q M l * ((-1) ^ (l + 1) *
        q ^ (l + 1 + 1).choose 2 * w ^ (l + 1) * qPoch q (c * z) (l + 1) *
          qPoch q (c * q ^ (l + 1 + 1)) (M + 1 - (l + 1))) =
        (-(q ^ (M + 1) * w * (1 - c * z))) * (gaussian q M l * f (c * q) l) := fun l hl => by
      rw [mem_range] at hl
      rw [choose_two_succ (l + 1), qPoch_succ', Nat.add_sub_add_right,
        show c * q ^ (l + 1 + 1) = c * q * q ^ (l + 1) by ring,
        show c * z * q = c * q * z by ring,
        show q ^ (M + 1) = q ^ (M - l) * q ^ (l + 1) by rw [← pow_add]; congr 1; omega]
      simp only [hf]
      ring
    have hsplit : ∀ l, gaussian q (M + 1) (l + 1) * ((-1) ^ (l + 1) *
        q ^ (l + 1 + 1).choose 2 * w ^ (l + 1) * qPoch q (c * z) (l + 1) *
          qPoch q (c * q ^ (l + 1 + 1)) (M + 1 - (l + 1))) =
        q ^ (M - l) * gaussian q M l * ((-1) ^ (l + 1) *
        q ^ (l + 1 + 1).choose 2 * w ^ (l + 1) * qPoch q (c * z) (l + 1) *
          qPoch q (c * q ^ (l + 1 + 1)) (M + 1 - (l + 1))) +
        gaussian q M (l + 1) * ((-1) ^ (l + 1) *
        q ^ (l + 1 + 1).choose 2 * w ^ (l + 1) * qPoch q (c * z) (l + 1) *
          qPoch q (c * q ^ (l + 1 + 1)) (M + 1 - (l + 1))) := fun l => by
      rw [gaussian_succ_succ]
      ring
    rw [sum_range_succ' _ (M + 1), sum_congr rfl fun l _ => hsplit l, sum_add_distrib,
      sum_congr rfl h2, ← mul_sum, ih (c * q), add_assoc,
      show gaussian q (M + 1) 0 = gaussian q M 0 by simp [gaussian_zero_right],
      ← sum_range_succ' (fun l => gaussian q M l * ((-1) ^ l *
        q ^ (l + 1).choose 2 * w ^ l * qPoch q (c * z) l *
          qPoch q (c * q ^ (l + 1)) (M + 1 - l))) (M + 1), sum_range_succ _ (M + 1),
      gaussian_eq_zero_of_lt q (Nat.lt_succ_self M), zero_mul, add_zero, sum_congr rfl h1,
      ← mul_sum, ih c, qPoch_succ q (q * w) M]
    linear_combination (c * q ^ (M + 1) * qPoch q (q * w) M) * hzw

/-- **Newton's formula** for a power in the products. -/
theorem pow_mul_pow_eq_sum (q z : R) (p : ℕ) :
    q ^ (p * p) * z ^ p = ∑ r ∈ range (p + 1),
      (-1) ^ r * q ^ (p * (p - r) + (r + 1).choose 2) * gaussian q p r * qPoch q z r := by
  simp only [MelvinMorton.pow_eq_sum_qPoch, gaussBinom_eq_gaussian]

end Ring

section Field

variable {K : Type*} [Field K] {q : K} {N : ℕ}

/-- A square as two triangular numbers. -/
theorem pow_sq_eq (q : K) (i : ℕ) : q ^ i ^ 2 = q ^ i * q ^ (i.choose 2 * 2) := by
  have := sq_add_self i
  have := choose_two_succ i
  rw [← pow_add]
  congr 1
  omega

/-- The product at an inverse power of `q`. -/
theorem qPoch_inv_pow_mul (hq0 : q ≠ 0) (D m : ℕ) :
    qPoch q (q ^ D)⁻¹ m * q ^ (D * m) =
      (-1) ^ m * q ^ m.choose 2 * (qPochhammer q m * gaussian q D m) := by
  induction m with
  | zero => simp [qPoch, qPochhammer, gaussian_zero_right]
  | succ m ih =>
    have hD : q ^ D ≠ 0 := pow_ne_zero _ hq0
    have h : qPoch q (q ^ D)⁻¹ (m + 1) * q ^ (D * (m + 1)) =
        qPoch q (q ^ D)⁻¹ m * q ^ (D * m) * (q ^ D - q ^ m) := by
      rw [qPoch_succ, Nat.mul_succ, pow_add]
      field_simp
    have hs := gaussian_succ_mul q D m
    rw [h, ih, choose_two_succ, pow_add, pow_succ (-1 : K), Kashaev.qPochhammer_succ]
    rcases Nat.lt_or_ge D m with hlt | hge
    · rw [gaussian_eq_zero_of_lt q hlt, gaussian_eq_zero_of_lt q (show D < m + 1 by omega)]
      ring
    · rw [show q ^ D = q ^ m * q ^ (D - m) by rw [← pow_add, Nat.add_sub_cancel' hge]]
      linear_combination -((-1) ^ m * q ^ m.choose 2 * q ^ m * qPochhammer q m) * hs

/-- A run of the symbol. -/
theorem qPoch_pow_eq_div (hq : IsPrimitiveRoot q N) {j : ℕ} (n : ℕ) (hj : j < N) :
    qPoch q (q ^ (j + 1)) n = qPochhammer q (j + n) / qPochhammer q j := by
  rw [eq_div_iff (Kashaev.qPochhammer_ne_zero hq hj), Kashaev.qPochhammer_add, mul_comm]
  refine congrArg (qPochhammer q j * ·) (prod_congr rfl fun r _ => ?_)
  rw [← pow_add]
  congr 2
  omega

/-- The q-Vandermonde convolution by symbols. -/
theorem gaussian_add_div_eq_sum (hq : IsPrimitiveRoot q N) {a c : ℕ} (ha : a < N) (hc : c < N)
    (p : ℕ) :
    gaussian q (a + c) p / (qPochhammer q a * qPochhammer q c) =
      ∑ u ∈ (range (p + 1)).filter (fun u => u ≤ a ∧ p - u ≤ c), q ^ (u * (c - (p - u))) /
        (qPochhammer q u * qPochhammer q (a - u) * qPochhammer q (p - u) *
          qPochhammer q (c - (p - u))) := by
  have hp : ∀ n, n < N → qPochhammer q n ≠ 0 := fun n => Kashaev.qPochhammer_ne_zero hq
  rw [gaussian_add_eq_sum, sum_div, sum_filter]
  refine sum_congr rfl fun u _ => ?_
  split_ifs with h
  · rw [gaussian_eq_div hq h.1 ha, gaussian_eq_div hq h.2 hc]
    have := hp a ha
    have := hp c hc
    field_simp
  · rcases not_and_or.1 h with h | h <;> rw [gaussian_eq_zero_of_lt q (Nat.lt_of_not_le h)] <;> simp

/-- The inner sum of the crossings. -/
theorem sum_inner (hq : IsPrimitiveRoot q N) {r β : ℕ} (h : r + β < N) (Y : K) :
    ∑ j ∈ range (r + 1), ∑ i ∈ range (r - j + 1), (-1) ^ i * q ^ ((i + 1).choose 2 + j) /
        q ^ ((r + β) * i + (r - j - i) * β) * qPoch q Y j * Y ^ (r - j - i) /
        (qPochhammer q i * qPochhammer q j * qPochhammer q (r - j - i)) =
      (-1) ^ r * q ^ (r + 1).choose 2 / q ^ (r * r + r * β) *
        (qPochhammer q (r + β) / (qPochhammer q β * qPochhammer q r)) * qPoch q Y r := by
  rcases N.eq_zero_or_pos with rfl | hN
  · omega
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have hp : ∀ n, n < N → qPochhammer q n ≠ 0 := fun n => Kashaev.qPochhammer_ne_zero hq
  calc _ = ∑ j ∈ range (r + 1), qPoch q Y r *
      ((-1) ^ r * q ^ (r + 1).choose 2 / q ^ (r * r + r * β) * ((-1) ^ j * q ^ j.choose 2 *
        (q ^ (β + 1)) ^ j / (qPochhammer q j * qPochhammer q (r - j)))) := by
        refine sum_congr rfl fun j hj => ?_
        obtain ⟨M, rfl⟩ : ∃ M, r = j + M := ⟨r - j, by have := mem_range.1 hj; omega⟩
        simp only [Nat.add_sub_cancel_left]
        rw [qPoch_add q Y j M, ← sum_range_reflect, Nat.add_sub_cancel]
        have hb := sum_div_qPochhammer_eq_prod hq (show M < N by omega) (Y * q ^ j)
        rw [← qPoch] at hb
        have hscale : ∀ i ∈ range (M + 1),
            (-1) ^ (M - i) * q ^ ((M - i + 1).choose 2 + j) /
                q ^ ((j + M + β) * (M - i) + (M - (M - i)) * β) * qPoch q Y j *
                Y ^ (M - (M - i)) /
              (qPochhammer q (M - i) * qPochhammer q j * qPochhammer q (M - (M - i))) =
            qPoch q Y j * ((-1) ^ M * q ^ ((M + 1).choose 2 + j) / q ^ ((j + M + β) * M) /
              qPochhammer q j) *
              ((-1) ^ i * q ^ i.choose 2 * (Y * q ^ j) ^ i /
                (qPochhammer q i * qPochhammer q (M - i))) := by
          intro i hi
          obtain ⟨e, rfl⟩ : ∃ e, M = i + e := ⟨M - i, by have := mem_range.1 hi; omega⟩
          rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel, choose_two_runs, choose_two_succ i]
          have := hp e (by omega)
          have := hp i (by omega)
          have := hp j (by omega)
          have h1 : (-1 : K) ^ (i + e) * (-1) ^ i = (-1) ^ e := by
            rw [← pow_add, show i + e + i = e + (i + i) by omega, pow_add,
              show (-1 : K) ^ (i + i) = 1 by rw [← two_mul, pow_mul]; simp, mul_one]
          rw [← h1]
          field_simp
          ring_nf
          simp only [pow_sq_eq q i]
          ring
        rw [sum_congr rfl hscale, ← mul_sum, hb, choose_two_runs, choose_two_succ j]
        have := hp M (by omega)
        have := hp j (by omega)
        have h1 : (-1 : K) ^ (j + M) * (-1) ^ j = (-1) ^ M := by
          rw [← pow_add, show j + M + j = M + (j + j) by omega, pow_add,
            show (-1 : K) ^ (j + j) = 1 by rw [← two_mul, pow_mul]; simp, mul_one]
        rw [← h1]
        field_simp
        ring_nf
        simp only [pow_sq_eq q j]
        ring
    _ = _ := by
        rw [← mul_sum, ← mul_sum, sum_div_qPochhammer_eq_prod hq (show r < N by omega),
          ← qPoch, qPoch_pow_eq_div hq r (by omega), Nat.add_comm β r]
        have := hp β (by omega)
        field_simp

/-- The weight `(-1) ^ D q ^ C(D + 1, 2) / (q)_D²`. -/
def rootWeight (q : K) (D : ℕ) : K := (-1) ^ D * q ^ (D + 1).choose 2 / qPochhammer q D ^ 2

/-- The sum `∑ᵣ [M, r] q ^ r (Y)_r² / Y ^ r`. -/
def squareProductSum (q : K) (M : ℕ) (Y : K) : K :=
  ∑ r ∈ range (M + 1), gaussian q M r * q ^ r * qPoch q Y r ^ 2 * Y⁻¹ ^ r

/-- **The shift of the weight.** -/
theorem sum_rootWeight_shift (hq : IsPrimitiveRoot q N) (L : ℕ) (f : K → K) :
    ∑ D ∈ range N, rootWeight q D * qPoch q (q ^ D)⁻¹ (L + 1) *
        (f (q ^ D)⁻¹ + q ^ (L + 1) * (1 - (q ^ D)⁻¹) ^ 2 * (q ^ D)⁻¹⁻¹ * f (q * (q ^ D)⁻¹)) =
      (1 - q ^ (L + 1)) *
        ∑ D ∈ range N, rootWeight q D * qPoch q (q ^ D)⁻¹ L * f (q ^ D)⁻¹ := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  set G : ℕ → K := fun D =>
    rootWeight q D * qPoch q (q ^ (D + 1))⁻¹ (L + 1) * f (q ^ D)⁻¹ with hG
  have hkey : ∀ D, D + 1 < N → rootWeight q (D + 1) * qPoch q (q ^ (D + 1))⁻¹ (L + 1) *
      ((1 - (q ^ (D + 1))⁻¹) ^ 2 * (q ^ (D + 1))⁻¹⁻¹ * f (q * (q ^ (D + 1))⁻¹)) = -G D := by
    intro D hD
    have := Kashaev.qPochhammer_ne_zero hq (show D < N by omega)
    have hne : 1 - q ^ (D + 1) ≠ 0 :=
      sub_ne_zero.2 (hq.pow_ne_one_of_pos_of_lt D.succ_ne_zero hD).symm
    rw [show q * (q ^ (D + 1))⁻¹ = (q ^ D)⁻¹ by rw [pow_succ]; field_simp]
    simp only [hG, rootWeight]
    rw [Kashaev.qPochhammer_succ, choose_two_succ (D + 1), pow_add q ((D + 1).choose 2),
      pow_succ (-1 : K)]
    have hu : q ^ (D + 1) ≠ 0 := pow_ne_zero _ hq0
    set u := q ^ (D + 1)
    field_simp
    ring
  have hlast : G (N - 1) = 0 := by
    simp only [hG, Nat.sub_add_cancel hN, hq.pow_eq_one, inv_one, qPoch_succ', sub_self]
    ring
  have hsum : ∑ D ∈ range N, rootWeight q D * qPoch q (q ^ D)⁻¹ (L + 1) *
      ((1 - (q ^ D)⁻¹) ^ 2 * (q ^ D)⁻¹⁻¹ * f (q * (q ^ D)⁻¹)) = -∑ D ∈ range N, G D := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [sum_range_succ', sum_congr rfl fun D hD => hkey D (by have := mem_range.1 hD; omega),
      sum_neg_distrib, sum_range_succ G, show G M = 0 from hlast]
    simp
  calc _ = ∑ D ∈ range N, rootWeight q D * qPoch q (q ^ D)⁻¹ (L + 1) * f (q ^ D)⁻¹ +
      q ^ (L + 1) * ∑ D ∈ range N, rootWeight q D * qPoch q (q ^ D)⁻¹ (L + 1) *
        ((1 - (q ^ D)⁻¹) ^ 2 * (q ^ D)⁻¹⁻¹ * f (q * (q ^ D)⁻¹)) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun D _ => by ring
    _ = _ := by
        rw [hsum, mul_neg, mul_sum, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun D _ => ?_
        simp only [hG]
        rw [show qPoch q (q ^ (D + 1))⁻¹ (L + 1) = (1 - (q ^ (D + 1))⁻¹) * qPoch q (q ^ D)⁻¹ L by
            rw [qPoch_succ', show (q ^ (D + 1))⁻¹ * q = (q ^ D)⁻¹ by rw [pow_succ]; field_simp],
          qPoch_succ, pow_succ q D]
        field_simp
        ring

/-- One more step of the sum of squares. -/
theorem squareProductSum_succ (hq0 : q ≠ 0) (n M : ℕ) {Y : K} (hY : Y ≠ 0) :
    squareProductSum q (M + 1) Y * Y⁻¹ ^ n = squareProductSum q M Y * Y⁻¹ ^ n +
      q ^ (n + M + 1) * (1 - Y) ^ 2 * Y⁻¹ *
        (squareProductSum q M (q * Y) * (q * Y)⁻¹ ^ n) := by
  have h : ∀ r ∈ range (M + 1), gaussian q (M + 1) (r + 1) * q ^ (r + 1) *
        qPoch q Y (r + 1) ^ 2 * Y⁻¹ ^ (r + 1) * Y⁻¹ ^ n =
      gaussian q M (r + 1) * q ^ (r + 1) * qPoch q Y (r + 1) ^ 2 * Y⁻¹ ^ (r + 1) * Y⁻¹ ^ n +
      q ^ (n + M + 1) * (1 - Y) ^ 2 * Y⁻¹ *
        (gaussian q M r * q ^ r * qPoch q (q * Y) r ^ 2 * (q * Y)⁻¹ ^ r * (q * Y)⁻¹ ^ n) := by
    intro r hr
    obtain ⟨e, rfl⟩ : ∃ e, M = r + e := ⟨M - r, by have := mem_range.1 hr; omega⟩
    rw [gaussian_succ_succ, qPoch_succ', mul_comm Y q, Nat.add_sub_cancel_left]
    simp only [inv_pow, mul_pow, mul_inv]
    field_simp
    ring
  simp only [squareProductSum, sum_mul]
  have e := sum_range_succ' (fun r => gaussian q M r * q ^ r * qPoch q Y r ^ 2 * Y⁻¹ ^ r *
    Y⁻¹ ^ n) (M + 1)
  rw [sum_range_succ, gaussian_eq_zero_of_lt q (Nat.lt_succ_self M)] at e
  simp only [zero_mul, add_zero] at e
  rw [sum_range_succ', sum_congr rfl h, sum_add_distrib, ← mul_sum,
    show gaussian q (M + 1) 0 = gaussian q M 0 by simp [gaussian_zero_right], e]
  ring

/-- The sum of squares against the weight. -/
theorem sum_rootWeight_squareProductSum (hq : IsPrimitiveRoot q N) {n M : ℕ} (h : n + M < N) :
    ∑ D ∈ range N, rootWeight q D * qPoch q (q ^ D)⁻¹ (n + M) *
        (squareProductSum q M (q ^ D)⁻¹ * (q ^ D)⁻¹⁻¹ ^ n) =
      qPochhammer q (n + M) / qPochhammer q n *
        ∑ D ∈ range N, rootWeight q D * qPoch q (q ^ D)⁻¹ n * (q ^ D)⁻¹⁻¹ ^ n := by
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  induction M with
  | zero =>
    have := Kashaev.qPochhammer_ne_zero hq (show n < N by omega)
    simp [squareProductSum, qPoch, gaussian_zero_right, this]
  | succ M ih =>
    have hs := sum_rootWeight_shift hq (n + M) (fun Y => squareProductSum q M Y * Y⁻¹ ^ n)
    rw [ih (by omega)] at hs
    rw [sum_congr rfl fun D _ => by
      rw [squareProductSum_succ hq0 n M (inv_ne_zero (pow_ne_zero D hq0))], ← add_assoc, hs,
      Kashaev.qPochhammer_succ]
    ring

/-- The sum of a twist as a sum of squares. -/
theorem sum_twist_eq_squares (hq : IsPrimitiveRoot q N) {b : ℕ} (hb : b < N) {Z : K}
    (hZ : Z ≠ 0) :
    ∑ j ∈ range (b + 1), (-1) ^ j * q ^ (j + 1).choose 2 * qPochhammer q b /
        (qPochhammer q j ^ 2 * qPochhammer q (b - j)) * qPoch q Z j =
      ∑ s ∈ range (b + 1), ∑ n ∈ range (b - s + 1), (-1) ^ n * q ^ ((n + 1).choose 2 + s) *
        Z⁻¹ ^ (s + n) * qPoch q Z s ^ 2 /
        (qPochhammer q s * qPochhammer q n * qPochhammer q (b - s - n)) := by
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have hp : ∀ n, n < N → qPochhammer q n ≠ 0 := fun n => Kashaev.qPochhammer_ne_zero hq
  set g : ℕ → ℕ → K := fun s l => (-1) ^ l * q ^ ((l + 1).choose 2 + s) * Z⁻¹ ^ (s + l) *
    qPoch q Z s * qPoch q Z (s + l) * qPochhammer q b /
      (qPochhammer q s * qPochhammer q l * qPochhammer q (b - s - l) * qPochhammer q (s + l))
    with hg
  have hL : ∀ j ∈ range (b + 1), (-1) ^ j * q ^ (j + 1).choose 2 * qPochhammer q b /
      (qPochhammer q j ^ 2 * qPochhammer q (b - j)) * qPoch q Z j =
      ∑ s ∈ range (j + 1), g s (j - s) := by
    intro j hj
    rw [mem_range] at hj
    have h1 := pow_mul_pow_eq_sum q Z j
    have hz : q ^ (j * j) * Z ^ j ≠ 0 := mul_ne_zero (pow_ne_zero _ hq0) (pow_ne_zero _ hZ)
    have h1' := congrArg (· / (q ^ (j * j) * Z ^ j)) h1
    simp only [div_self hz, sum_div] at h1'
    refine (mul_one _).symm.trans ((congrArg (_ * ·) h1').trans ?_)
    rw [mul_sum]
    refine sum_congr rfl fun s hs => ?_
    obtain ⟨l, rfl⟩ : ∃ l, j = s + l := ⟨j - s, by have := mem_range.1 hs; omega⟩
    rw [Nat.add_sub_cancel_left, gaussian_eq_div hq (by omega) (by omega),
      Nat.add_sub_cancel_left, choose_two_runs]
    simp only [hg, Nat.sub_sub, inv_pow]
    have := hp s (by omega)
    have := hp l (by omega)
    have := hp (s + l) (by omega)
    have := hp (b - (s + l)) (by omega)
    have e : q ^ s * q ^ (s * s) = q ^ (s + 1).choose 2 * q ^ (s + 1).choose 2 := by
      rw [← pow_add, ← pow_add, ← sq_add_self]
      ring_nf
    have h2 : (-1 : K) ^ (s + l) * (-1) ^ s = (-1) ^ l := by
      rw [← pow_add, show s + l + s = l + (s + s) by omega, pow_add,
        show (-1 : K) ^ (s + s) = 1 by rw [← two_mul, pow_mul]; simp, mul_one]
    rw [← h2]
    field_simp
    linear_combination (-(q ^ (l + 1).choose 2 * q ^ (s * l * 2) * q ^ l ^ 2 * qPochhammer q b *
      qPoch q Z s * qPoch q Z (s + l))) * e
  have hR : ∀ s ∈ range (b + 1), ∑ n ∈ range (b - s + 1),
      (-1) ^ n * q ^ ((n + 1).choose 2 + s) * Z⁻¹ ^ (s + n) * qPoch q Z s ^ 2 /
        (qPochhammer q s * qPochhammer q n * qPochhammer q (b - s - n)) =
      ∑ l ∈ range (b - s + 1), g s l := by
    intro s hs
    rw [mem_range] at hs
    have h1 := sum_div_qPochhammer_eq_prod hq (show b - s < N by omega) (q * Z⁻¹)
    rw [← qPoch, ← sum_qPoch_mul_qPoch q Z Z⁻¹ (mul_inv_cancel₀ hZ) (b - s) (q ^ s), sum_div] at h1
    set c := q ^ s * Z⁻¹ ^ s * qPoch q Z s ^ 2 / qPochhammer q s with hc
    calc _ = c * ∑ a ∈ range (b - s + 1), (-1) ^ a * q ^ a.choose 2 * (q * Z⁻¹) ^ a /
          (qPochhammer q a * qPochhammer q (b - s - a)) := by
          rw [mul_sum]
          refine sum_congr rfl fun a _ => ?_
          rw [hc, choose_two_succ]
          ring
      _ = _ := by
          rw [h1, mul_sum]
          refine sum_congr rfl fun l hl => ?_
          rw [mem_range] at hl
          rw [gaussian_eq_div hq (by omega) (by omega),
            show q ^ s * q ^ (l + 1) = q ^ (s + l + 1) by rw [← pow_add]; ring_nf,
            qPoch_pow_eq_div hq _ (by omega), show s + l + (b - s - l) = b by omega,
            mul_comm (q ^ s) Z]
          simp only [hg, hc, qPoch_add]
          have := hp (b - s) (by omega)
          have := hp (b - s - l) (by omega)
          have := hp s (by omega)
          have := hp l (by omega)
          have := hp (s + l) (by omega)
          field_simp
          ring
  rw [sum_congr rfl hL, sum_congr rfl hR, MelvinMorton.sum_range_succ_sum_range_sub g b]

/-- The weight at a shifted label. -/
theorem rootWeight_mul_qPoch (hq : IsPrimitiveRoot q N) {L e : ℕ} (h : L + e < N) :
    rootWeight q (L + e) * qPoch q (q ^ (L + e))⁻¹ L =
      (-1) ^ e * q ^ (e + 1).choose 2 / (qPochhammer q e * qPochhammer q (L + e)) := by
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have hp : ∀ n, n < N → qPochhammer q n ≠ 0 := fun n => Kashaev.qPochhammer_ne_zero hq
  have h1 := qPoch_inv_pow_mul hq0 (L + e) L
  rw [← eq_div_iff (pow_ne_zero _ hq0)] at h1
  rw [h1, gaussian_eq_div hq (Nat.le_add_right L e) h, Nat.add_sub_cancel_left, rootWeight,
    choose_two_runs, choose_two_succ L]
  have := hp L (by omega)
  have := hp e (by omega)
  have := hp (L + e) h
  have h2 : (-1 : K) ^ (L + e) * (-1) ^ L = (-1) ^ e := by
    rw [← pow_add, show L + e + L = e + (L + L) by omega, pow_add,
      show (-1 : K) ^ (L + L) = 1 by rw [← two_mul, pow_mul]; simp, mul_one]
  rw [← h2]
  field_simp
  ring_nf
  simp only [pow_sq_eq q L]
  ring

/-- The summand at the jumps `w` and the symbol index `m = w + p` after the inner sum. -/
def jumpSummand (q : K) (b d : ℕ) (Y : K) (w p : ℕ) : K :=
  Y⁻¹ ^ w * qPoch q Y (w + p) * (qPochhammer q (b + d - w) /
      (qPochhammer q (w + p) * qPochhammer q (d - w) * qPochhammer q (b + d - (w + p)) *
        qPochhammer q p)) *
    ∑ j ∈ range (w + 1), (-1) ^ (w + p + (w - j)) *
      q ^ ((w + p + 1).choose 2 + (w - j + 1).choose 2 + j + b * w) / q ^ ((w + p) * (w - j)) *
      qPoch q Y j / (qPochhammer q j * qPochhammer q (w - j))

/-- The sum over a crossing at one label. -/
theorem sum_crossing (hq : IsPrimitiveRoot q N) {b d e h E : ℕ} (hL : b + d + e < N) (hh : h ≤ d)
    (hE : E ≤ b + h) :
    ∑ B ∈ range (d - h + 1), (-1) ^ (e + (d - h)) *
        q ^ ((e + 1).choose 2 + (d - h - B + 1).choose 2 + (B + 1).choose 2) /
        q ^ ((e + E) * (B + (b + h - E)) + b * h) * qPochhammer q (b + h) /
        (qPochhammer q e * qPochhammer q (e + E) * qPochhammer q (d - h - B) *
          qPochhammer q (B + (b + h - E)) * qPochhammer q E * qPochhammer q (b + h - E) *
          qPochhammer q B * qPochhammer q h) =
      rootWeight q (b + d + e) * qPoch q (q ^ (b + d + e))⁻¹ (b + d) / q ^ (b * d) *
        jumpSummand q b d (q ^ (b + d + e))⁻¹ (d - h) (b + h - E) := by
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have hp : ∀ n, n < N → qPochhammer q n ≠ 0 := fun n => Kashaev.qPochhammer_ne_zero hq
  obtain ⟨w, rfl⟩ : ∃ w, d = h + w := ⟨d - h, by omega⟩
  obtain ⟨C, hC⟩ : ∃ C, b + h = E + C := ⟨b + h - E, by omega⟩
  rw [Nat.add_sub_cancel_left, show b + h - E = C by omega]
  set D := b + (h + w) + e with hD
  have hDn : D = e + E + w + C := by omega
  set z := (q ^ (w + (e + E)))⁻¹ with hz
  have hA := sum_sq_div_qPochhammer_eq hq (show w + C < N by omega) z
  rw [show z * (q ^ C)⁻¹ = (q ^ D)⁻¹ by
    rw [hz, ← mul_inv, ← pow_add]; congr 2; omega] at hA
  calc _ = ((-1) ^ (e + w) * q ^ ((e + 1).choose 2 + (w + 1).choose 2) /
      q ^ ((e + E) * C + b * h) * qPochhammer q (b + h) /
        (qPochhammer q e * qPochhammer q (e + E) * qPochhammer q E * qPochhammer q C *
          qPochhammer q h)) *
      ∑ B ∈ range (w + 1), q ^ (B * B) * z ^ B /
        (qPochhammer q B * qPochhammer q (B + C) * qPochhammer q (w - B)) := by
        rw [mul_sum]
        refine sum_congr rfl fun B hB => ?_
        obtain ⟨x, rfl⟩ : ∃ x, w = B + x := ⟨w - B, by have := mem_range.1 hB; omega⟩
        rw [Nat.add_sub_cancel_left, choose_two_runs B x, hz]
        simp only [inv_pow, ← pow_mul]
        have key : q ^ (B * x) * q ^ (B * B) * (q ^ ((B + x + (e + E)) * B))⁻¹ =
            (q ^ ((e + E) * B))⁻¹ := by
          rw [show (B + x + (e + E)) * B = B * x + B * B + (e + E) * B by ring,
            pow_add q (B * x + B * B), mul_inv, ← pow_add, mul_inv_cancel_left₀ (pow_ne_zero _ hq0)]
        rw [show (e + E) * (B + C) + b * h = (e + E) * B + ((e + E) * C + b * h) by ring,
          pow_add q ((e + E) * B)]
        simp only [div_eq_mul_inv, mul_inv]
        rw [← key]
        ring
    _ = _ := by
        rw [hA, jumpSummand, show b + (h + w) - w = b + h by omega,
          show h + w - w = h by omega, show b + (h + w) - (w + C) = E by omega,
          rootWeight_mul_qPoch hq (show b + (h + w) + e < N by omega), sum_div, mul_sum, mul_sum,
          mul_sum]
        have h1 := qPoch_inv_pow_mul hq0 D (w + C)
        rw [← eq_div_iff (pow_ne_zero _ hq0), gaussian_eq_div hq (by omega) (by omega),
          show D - (w + C) = e + E by omega] at h1
        refine sum_congr rfl fun j hj => ?_
        obtain ⟨i, rfl⟩ : ∃ i, w = j + i := ⟨w - j, by have := mem_range.1 hj; omega⟩
        rw [Nat.add_sub_cancel_left, h1, choose_two_runs j i, choose_two_succ (j + i + C)]
        simp only [inv_inv, ← pow_mul, qPoch]
        have := hp D (by omega)
        have := hp e (by omega)
        have := hp (e + E) (by omega)
        have := hp E (by omega)
        have := hp C (by omega)
        have := hp h (by omega)
        have := hp j (by omega)
        have := hp i (by omega)
        have := hp (j + i + C) (by omega)
        have h2 : (-1 : K) ^ (j + i + C) * (-1) ^ (j + i + C + i) = (-1) ^ i := by
          rw [← pow_add, show j + i + C + (j + i + C + i) = i + 2 * (j + i + C) by omega, pow_add,
            pow_mul]
          simp
        simp only [← hD]
        rw [show q ^ (D * (j + i + C)) =
            q ^ (D * j + D * i) * q ^ ((e + E) * C + (j + i + C) * C) by
          rw [← pow_add]; congr 1; rw [hDn]; ring]
        clear hA hz z
        field_simp
        ring_nf
        have s1 : ∀ n : ℕ, (-1 : K) ^ (n * 2) = 1 := fun n => by rw [mul_comm, pow_mul]; simp
        have s2 : (-1 : K) ^ (i * 3) = (-1) ^ i := by rw [mul_comm, pow_mul]; norm_num
        have e1 := pow_sq_eq q (j + i + C)
        have e2 : q ^ ((1 + j).choose 2 * 2) = q ^ j ^ 2 * q ^ j := by
          rw [← pow_add, sq_add_self, ← mul_two, Nat.add_comm 1 j]
        ring_nf at e1
        simp only [s1, s2, e2, mul_one]
        linear_combination (q ^ (e * C) * q ^ (j * b) * q ^ (j * D) * q ^ (i * b) * q ^ (i * D) *
          q ^ (1 + e).choose 2 * q ^ (1 + i).choose 2 * q ^ (b * h) * q ^ (C * E) * q ^ j *
          qPochhammer q (b + h) * (∏ x ∈ range j, (q ^ D * q⁻¹ ^ D - q ^ x * q⁻¹ ^ D)) *
          (-1) ^ e * (-1) ^ i) * e1

/-- The sum over the jumps below one upper jump. -/
theorem sum_jumpSummand_eq (hq : IsPrimitiveRoot q N) {b d : ℕ} (hL : b + d < N) {Y : K}
    (hY : Y ≠ 0) :
    ∑ w ∈ range (d + 1), ∑ p ∈ range (b + d - w + 1), jumpSummand q b d Y w p =
      ∑ n ∈ range (b + 1), (-1) ^ n * q ^ (n + 1).choose 2 /
        (qPochhammer q n * qPochhammer q (b - n) * qPochhammer q d) *
        (squareProductSum q (b + d - n) Y * Y⁻¹ ^ n) := by
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have hp : ∀ n, n < N → qPochhammer q n ≠ 0 := fun n => Kashaev.qPochhammer_ne_zero hq
  set c : ℕ → K := fun r => q ^ (b * r + r) * Y⁻¹ ^ r * qPoch q Y r ^ 2 /
    (qPochhammer q r * qPochhammer q (d - r)) with hc
  set k : ℕ → ℕ → K := fun r β => (-1) ^ β * q ^ (β + 1).choose 2 * qPochhammer q b /
    (qPochhammer q β ^ 2 * qPochhammer q (b - β)) * qPoch q (Y * q ^ r) β with hk
  set g : ℕ → ℕ → ℕ → ℕ → K := fun r β j i =>
    (-1) ^ (r + β) * q ^ ((r + β + 1).choose 2 + b * r) * Y⁻¹ ^ r * qPoch q Y (r + β) *
      qPochhammer q b /
      (qPochhammer q (r + β) * qPochhammer q (d - r) * qPochhammer q β * qPochhammer q (b - β)) *
      ((-1) ^ i * q ^ ((i + 1).choose 2 + j) / q ^ ((r + β) * i + (r - j - i) * β) *
        qPoch q Y j * Y ^ (r - j - i) /
        (qPochhammer q i * qPochhammer q j * qPochhammer q (r - j - i))) with hg
  have h1 : ∀ w ∈ range (d + 1), ∀ p ∈ range (b + d - w + 1), jumpSummand q b d Y w p =
      ∑ u ∈ (range (p + 1)).filter (fun u => u ≤ d - w ∧ p - u ≤ b), ∑ j ∈ range (w + 1),
        g (w + u) (p - u) j (w - j) := by
    intro w hw p hpp
    rw [mem_range] at hw hpp
    have hv := gaussian_add_div_eq_sum hq (show d - w < N by omega) (show b < N by omega) p
    rw [gaussian_eq_div hq (show p ≤ d - w + b by omega) (by omega),
      show d - w + b - p = b + d - (w + p) by omega, show d - w + b = b + d - w by omega] at hv
    have hcoef : qPochhammer q (b + d - w) / (qPochhammer q (w + p) * qPochhammer q (d - w) *
        qPochhammer q (b + d - (w + p)) * qPochhammer q p) =
        qPochhammer q b / qPochhammer q (w + p) * (qPochhammer q (b + d - w) /
          (qPochhammer q p * qPochhammer q (b + d - (w + p))) /
          (qPochhammer q (d - w) * qPochhammer q b)) := by
      have := hp b (by omega)
      field_simp
    rw [jumpSummand, hcoef, hv]
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun u hu => ?_
    refine sum_congr rfl fun j hj => ?_
    simp only [mem_filter, mem_range] at hu hj
    obtain ⟨i, rfl⟩ : ∃ i, w = j + i := ⟨w - j, by omega⟩
    obtain ⟨β, rfl⟩ : ∃ β, p = u + β := ⟨p - u, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = β + b' := ⟨b - β, by omega⟩
    simp only [hg]
    simp only [Nat.add_sub_cancel_left]
    rw [show j + i + u - j - i = u by omega, Nat.sub_sub d,
      show j + i + u + β = j + i + (u + β) by ring]
    have hy : Y⁻¹ ^ (j + i) = Y⁻¹ ^ (j + i + u) * Y ^ u := by
      rw [pow_add Y⁻¹ (j + i), mul_assoc, ← mul_pow, inv_mul_cancel₀ hY, one_pow, mul_one]
    have hu' : q ^ (u * b') = q ^ ((β + b') * u) * (q ^ (u * β))⁻¹ := by
      rw [show (β + b') * u = u * b' + u * β by ring, pow_add,
        mul_inv_cancel_right₀ (pow_ne_zero _ hq0)]
    rw [hy, hu']
    ring
  rw [sum_congr rfl fun w hw => sum_congr rfl (h1 w hw)]
  have h2 : ∑ w ∈ range (d + 1), ∑ p ∈ range (b + d - w + 1),
      ∑ u ∈ (range (p + 1)).filter (fun u => u ≤ d - w ∧ p - u ≤ b), ∑ j ∈ range (w + 1),
        g (w + u) (p - u) j (w - j) =
      ∑ r ∈ range (d + 1), ∑ β ∈ range (b + 1), ∑ j ∈ range (r + 1), ∑ i ∈ range (r - j + 1),
        g r β j i := by
    simp only [sum_sigma']
    refine sum_nbij' (fun x => ⟨x.1 + x.2.2.1, x.2.1 - x.2.2.1, x.2.2.2, x.1 - x.2.2.2⟩)
      (fun y => ⟨y.2.2.1 + y.2.2.2, y.2.1 + (y.1 - y.2.2.1 - y.2.2.2),
        y.1 - y.2.2.1 - y.2.2.2, y.2.2.1⟩) ?_ ?_ ?_ ?_ fun _ _ => rfl <;>
      rintro ⟨x₁, x₂, x₃, x₄⟩ hx <;>
      simp only [mem_sigma, mem_range, mem_filter] at hx ⊢
    · omega
    · omega
    · simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
      omega
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
      omega
  have h3 : ∀ r ∈ range (d + 1), ∀ β ∈ range (b + 1),
      ∑ j ∈ range (r + 1), ∑ i ∈ range (r - j + 1), g r β j i = c r * k r β := by
    intro r hr β hβ
    rw [mem_range] at hr hβ
    simp only [hg, ← mul_sum]
    rw [sum_inner hq (show r + β < N by omega) Y, qPoch_add]
    simp only [hc, hk, choose_two_runs]
    have := hp r (by omega)
    have := hp β (by omega)
    have := hp (d - r) (by omega)
    have := hp (b - β) (by omega)
    have := hp (r + β) (by omega)
    have hsign : (-1 : K) ^ (r + β) * (-1) ^ r = (-1) ^ β := by
      rw [← pow_add, show r + β + r = β + (r + r) by omega, pow_add,
        show (-1 : K) ^ (r + r) = 1 by rw [← two_mul, pow_mul]; simp, mul_one]
    rw [← hsign]
    simp only [inv_pow]
    field_simp
    ring_nf
    have e2 : q ^ ((1 + r).choose 2 * 2) = q ^ r ^ 2 * q ^ r := by
      rw [← pow_add, sq_add_self, ← mul_two, Nat.add_comm 1 r]
    simp only [e2]
    ring
  rw [h2, sum_congr rfl fun r hr => sum_congr rfl (h3 r hr)]
  set t : ℕ → ℕ → ℕ → K := fun r s n => (-1) ^ n * q ^ ((n + 1).choose 2 + (r + s)) *
    Y⁻¹ ^ (r + s + n) * qPoch q Y (r + s) ^ 2 * (q ^ (r * (b - n - s)) /
      (qPochhammer q r * qPochhammer q (d - r) * qPochhammer q s * qPochhammer q (b - n - s)) /
      qPochhammer q n) with ht
  have h4 : ∀ r ∈ range (d + 1), ∑ β ∈ range (b + 1), c r * k r β =
      ∑ s ∈ range (b + 1), ∑ n ∈ range (b - s + 1), t r s n := by
    intro r hr
    rw [← mul_sum, sum_twist_eq_squares hq (by omega) (mul_ne_zero hY (pow_ne_zero r hq0)),
      mul_sum]
    refine sum_congr rfl fun s hs => ?_
    rw [mul_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [mem_range] at hs hn
    obtain ⟨b', rfl⟩ : ∃ b', b = s + n + b' := ⟨b - s - n, by omega⟩
    simp only [hc, ht, show s + n + b' - s - n = b' by omega, show s + n + b' - n - s = b' by omega,
      qPoch_add q Y r s, mul_inv, inv_pow, mul_pow]
    have := pow_ne_zero r hq0
    field_simp
    ring
  rw [sum_congr rfl h4]
  have h5 : ∑ r ∈ range (d + 1), ∑ s ∈ range (b + 1), ∑ n ∈ range (b - s + 1), t r s n =
      ∑ n ∈ range (b + 1), ∑ R ∈ range (b + d - n + 1),
        ∑ r ∈ (range (R + 1)).filter (fun r => r ≤ d ∧ R - r ≤ b - n), t r (R - r) n := by
    simp only [sum_sigma']
    refine sum_nbij' (fun x => ⟨x.2.2, x.1 + x.2.1, x.1⟩)
      (fun y => ⟨y.2.2, y.2.1 - y.2.2, y.1⟩) ?_ ?_ ?_ ?_ ?_
    all_goals rintro ⟨x₁, x₂, x₃⟩ hx
    all_goals simp only [mem_sigma, mem_range, mem_filter] at hx ⊢
    · omega
    · omega
    · simp
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and, and_true]
      omega
    · simp
  rw [h5]
  refine sum_congr rfl fun n hn => ?_
  rw [mem_range] at hn
  rw [squareProductSum, sum_mul, mul_sum]
  refine sum_congr rfl fun R hR => ?_
  rw [mem_range] at hR
  have hv := gaussian_add_div_eq_sum hq (show d < N by omega) (show b - n < N by omega) R
  rw [show d + (b - n) = b + d - n by omega] at hv
  calc _ = (-1) ^ n * q ^ ((n + 1).choose 2 + R) * Y⁻¹ ^ (R + n) * qPoch q Y R ^ 2 /
      qPochhammer q n * ∑ r ∈ (range (R + 1)).filter (fun r => r ≤ d ∧ R - r ≤ b - n),
        q ^ (r * (b - n - (R - r))) / (qPochhammer q r * qPochhammer q (d - r) *
          qPochhammer q (R - r) * qPochhammer q (b - n - (R - r))) := by
        rw [mul_sum]
        refine sum_congr rfl fun r hr => ?_
        simp only [mem_filter, mem_range] at hr
        simp only [ht, show r + (R - r) = R by omega]
        ring
    _ = _ := by
        rw [← hv]
        ring

/-- The sum of the jumps at the labels `b` and `d`. -/
def jumpTotal (q : K) (N b d : ℕ) : K :=
  ∑ e ∈ range (N - (b + d)), ∑ h ∈ range (d + 1), ∑ E ∈ range (b + h + 1),
    ∑ B ∈ range (d - h + 1), (-1) ^ (e + (d - h)) *
        q ^ ((e + 1).choose 2 + (d - h - B + 1).choose 2 + (B + 1).choose 2) /
        q ^ ((e + E) * (B + (b + h - E)) + b * h) * qPochhammer q (b + h) /
        (qPochhammer q e * qPochhammer q (e + E) * qPochhammer q (d - h - B) *
          qPochhammer q (B + (b + h - E)) * qPochhammer q E * qPochhammer q (b + h - E) *
          qPochhammer q B * qPochhammer q h)

/-- **The sum of the jumps is the summand of the reduced sum.** -/
theorem jumpTotal_eq (hq : IsPrimitiveRoot q N) {b d : ℕ} (hL : b + d < N) :
    jumpTotal q N b d =
      qPochhammer q (b + d) / (q ^ (b * d) * qPochhammer q d * qPochhammer q b ^ 2) *
        ∑ a ∈ range (N - b),
          (-1) ^ a * q ^ (a + 1).choose 2 * qPochhammer q (a + b) / qPochhammer q a ^ 3 := by
  rw [jumpTotal]
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have hp : ∀ n, n < N → qPochhammer q n ≠ 0 := fun n => Kashaev.qPochhammer_ne_zero hq
  have : NeZero N := ⟨by omega⟩
  set G : ℕ → K := fun D => rootWeight q D * qPoch q (q ^ D)⁻¹ (b + d) / q ^ (b * d) *
    ∑ w ∈ range (d + 1), ∑ p ∈ range (b + d - w + 1), jumpSummand q b d (q ^ D)⁻¹ w p with hG
  have h0 : ∀ D, D < b + d → G D = 0 := fun D hD => by
    have h := qPoch_inv_pow_mul hq0 D (b + d)
    rw [gaussian_eq_zero_of_lt q hD, mul_zero, mul_zero] at h
    simp [hG, (mul_eq_zero.1 h).resolve_right (pow_ne_zero _ hq0)]
  trans ∑ D ∈ range N, G D
  · conv_rhs => rw [show N = b + d + (N - (b + d)) by omega, sum_range_add,
      sum_eq_zero fun D hD => h0 D (mem_range.1 hD), zero_add]
    refine sum_congr rfl fun e he => ?_
    rw [mem_range] at he
    simp only [hG, mul_sum]
    conv_rhs => rw [← sum_range_reflect]
    simp only [Nat.add_sub_cancel]
    refine sum_congr rfl fun h hh => ?_
    rw [mem_range] at hh
    conv_rhs => rw [← sum_range_reflect]
    simp only [Nat.add_sub_cancel, show b + d - (d - h) = b + h by omega]
    refine sum_congr rfl fun E hE => ?_
    rw [mem_range] at hE
    exact sum_crossing hq (by omega) (by omega) (by omega)
  calc ∑ D ∈ range N, G D = ∑ n ∈ range (b + 1), (-1) ^ n * q ^ (n + 1).choose 2 /
        (qPochhammer q n * qPochhammer q (b - n) * qPochhammer q d * q ^ (b * d)) *
      (qPochhammer q (b + d) / qPochhammer q n *
        ∑ D ∈ range N, rootWeight q D * qPoch q (q ^ D)⁻¹ n * (q ^ D)⁻¹⁻¹ ^ n) := by
        simp only [hG]
        rw [sum_congr rfl fun D _ => by
          rw [sum_jumpSummand_eq hq hL (inv_ne_zero (pow_ne_zero D hq0)), mul_sum], sum_comm]
        refine sum_congr rfl fun n hn => ?_
        rw [mem_range] at hn
        have h := sum_rootWeight_squareProductSum hq (n := n) (M := b + d - n) (by omega)
        rw [show n + (b + d - n) = b + d by omega] at h
        rw [← h, mul_sum]
        refine sum_congr rfl fun D _ => ?_
        simp only [div_eq_mul_inv, mul_inv]
        ring
    _ = qPochhammer q (b + d) / (q ^ (b * d) * qPochhammer q d) * ∑ D ∈ range N,
        (-1) ^ D * q ^ (D + 1).choose 2 / qPochhammer q D ^ 2 *
          ∑ n ∈ range (b + 1), q ^ (n * n) * gaussian q D n /
            (qPochhammer q n * qPochhammer q (b - n)) := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun D _ => sum_congr rfl fun n hn => ?_
        rw [mem_range] at hn
        have h := qPoch_inv_pow_mul hq0 D n
        rw [← eq_div_iff (pow_ne_zero _ hq0)] at h
        rw [h, rootWeight, inv_inv, ← pow_mul, ← sq n, choose_two_succ n]
        have := hp n (by omega)
        have := pow_ne_zero (D * n) hq0
        field_simp
        ring_nf
        simp only [pow_sq_eq q n, show (-1 : K) ^ (n * 2) = 1 by rw [mul_comm, pow_mul]; simp]
        ring
    _ = _ := by
        conv_lhs => rw [show N = N - b + b by omega, sum_range_add]
        have hk : ∀ D, D < N → ∑ n ∈ range (b + 1), q ^ (n * n) * gaussian q D n /
            (qPochhammer q n * qPochhammer q (b - n)) = gaussian q (D + b) b / qPochhammer q b := by
          intro D _
          rw [gaussian_add_eq_sum, sum_div]
          refine sum_congr rfl fun n hn => ?_
          rw [mem_range] at hn
          rw [gaussian_eq_div hq (show b - n ≤ b by omega) (by omega),
            show b - (b - n) = n by omega]
          have := hp b (by omega)
          field_simp
        have hzero : ∀ i ∈ range b, gaussian q (N - b + i + b) b = 0 := fun i hi => by
          rw [mem_range] at hi
          have h := Kashaev.gaussian_mul_qPochhammer q (N - b + i + b) b (by omega)
          rw [show N - b + i + b - b = N - b + i by omega,
            show qPochhammer q (N - b + i + b) = 0 from prod_eq_zero
              (mem_range.2 (show N - 1 < N - b + i + b by omega))
              (by rw [Nat.sub_add_cancel NeZero.one_le, hq.pow_eq_one, sub_self])] at h
          exact (mul_eq_zero.1 h).resolve_right (mul_ne_zero (hp b (by omega))
            (hp _ (by omega)))
        rw [sum_eq_zero (s := range b) fun i hi => by
          rw [hk _ (by have := mem_range.1 hi; omega), hzero i hi]; ring, add_zero, mul_sum,
          mul_sum]
        refine sum_congr rfl fun D hD => ?_
        rw [mem_range] at hD
        rw [hk D (by omega), gaussian_eq_div hq (Nat.le_add_left b D) (by omega),
          Nat.add_sub_cancel]
        field_simp

end Field

end VolumeConjecture.Expansion.SevenSix

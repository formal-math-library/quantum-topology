import Canon.Lemmas.VolumeConjecture.FigureEightValue.Sum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# Products of sines behind the figure-eight polynomials off the diagonal

At `q = exp (2πi/N)` the terms of the figure-eight polynomial of the colour `a` are products of
differences `2 cos (2π x/N) - 2 cos (2π j/N)`, where `x` is the distance of `a` to the multiples
of `N`.  They are quotients of the products `∏_{m ≤ t} 2 sin (π m/N)`, and so are bounded by the
sum of the squares of these products, which is the value for the colour `N`.

## Main definitions

* `ConjectureProofs.VolumeConjecture.Cable.sine`, `sineProd`, `cosDiff`: the factors and
  products.
* `ConjectureProofs.VolumeConjecture.Cable.diagSum`: the value for the colour `N`.

## Main results

* `ConjectureProofs.VolumeConjecture.Cable.sine_mul_prod_cosDiff`,
  `sine_mul_prod_erase_cosDiff`: the two closed forms.
-/

open Finset Real

noncomputable section

namespace ConjectureProofs.VolumeConjecture.Cable

/-- The number `2 sin (π m / N)`. -/
def sine (N m : ℕ) : ℝ :=
  2 * sin (π * m / N)

/-- The product of `2 sin (π m / N)` for `m = 1, …, t`. -/
def sineProd (N t : ℕ) : ℝ :=
  ∏ i ∈ range t, sine N (i + 1)

/-- The difference `2 cos (2π x / N) - 2 cos (2π j / N)`. -/
def cosDiff (N x j : ℕ) : ℝ :=
  2 * cos (2 * π * x / N) - 2 * cos (2 * π * j / N)

/-- The value of the figure-eight polynomial of the colour `N`: the sum of the squares of the
products of sines. -/
def diagSum (N : ℕ) : ℝ :=
  ∑ t ∈ range N, sineProd N t ^ 2

variable {N : ℕ}

/-- The factors `2 sin (π m / N)`, `1 ≤ m < N`, are positive. -/
theorem sine_pos {m : ℕ} (h0 : 0 < m) (h : m < N) : 0 < sine N m := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine mul_pos two_pos (sin_pos_of_pos_of_lt_pi (by positivity) ?_)
  rw [div_lt_iff₀ hN]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast h) pi_pos

/-- The factors are symmetric under `m ↦ N - m`. -/
theorem sine_sub {m : ℕ} (h : m ≤ N) : sine N (N - m) = sine N m := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [sine]
  rw [sine, sine, Nat.cast_sub h,
    show π * ((N : ℝ) - m) / N = π - π * m / N by field_simp, sin_pi_sub]

/-- The factors are at least `4 / N`. -/
theorem four_div_le_sine {m : ℕ} (h0 : 0 < m) (h : m < N) : 4 / (N : ℝ) ≤ sine N m := by
  wlog hm : 2 * m ≤ N generalizing m
  · rw [← sine_sub h.le]
    exact this (by omega) (by omega) (by omega)
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hle : π * m / N ≤ π / 2 := by
    rw [div_le_div_iff₀ hN two_pos, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show m * 2 ≤ N by omega)) pi_pos.le
  have h1 := Real.mul_le_sin (by positivity) hle
  calc 4 / (N : ℝ) ≤ 4 * m / N := by
        gcongr
        exact le_mul_of_one_le_right (by norm_num) (by exact_mod_cast h0)
    _ = 2 * (2 / π * (π * m / N)) := by field_simp; ring
    _ ≤ sine N m := mul_le_mul_of_nonneg_left h1 zero_le_two


/-- The products of sines are positive. -/
theorem sineProd_pos {t : ℕ} (h : t < N) : 0 < sineProd N t :=
  prod_pos fun i hi => sine_pos (Nat.succ_pos i) (by rw [mem_range] at hi; omega)

/-- The next product of sines. -/
theorem sineProd_succ (N t : ℕ) : sineProd N (t + 1) = sineProd N t * sine N (t + 1) :=
  prod_range_succ _ t

/-- The product of all the sines is `N`. -/
theorem sineProd_pred (hN : 0 < N) : sineProd N (N - 1) = N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have h := congrArg (fun z : ℂ => ‖z‖)
    (Complex.isPrimitiveRoot_exp (n + 1) (by omega)).prod_one_sub_pow_eq_order
  simp only [norm_prod] at h
  rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast] at h
  rw [Nat.add_sub_cancel, ← h, sineProd]
  refine prod_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [norm_sub_rev, ← Complex.exp_nat_mul,
    show (((i + 1 : ℕ) : ℂ) * (2 * π * Complex.I / ((n + 1 : ℕ) : ℂ))) =
      Complex.I * ((2 * π * ((i + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, sine]
  rw [show 2 * π * ((i + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) / 2 =
    π * ((i + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) by ring, abs_of_pos]
  exact sine_pos (Nat.succ_pos i) (Nat.succ_lt_succ hi)

/-- Complementary products of sines multiply to `N`. -/
theorem sineProd_mul_sineProd {t : ℕ} (h : t < N) :
    sineProd N t * sineProd N (N - 1 - t) = N := by
  rw [← sineProd_pred (by omega : 0 < N), sineProd, sineProd, sineProd]
  conv_rhs => rw [show N - 1 = t + (N - 1 - t) by omega, prod_range_add]
  congr 1
  rw [← prod_range_reflect (fun i => sine N (t + i + 1))]
  refine prod_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [← sine_sub (show i + 1 ≤ N by omega)]
  congr 1
  omega

/-- A product of two products of sines is at most the value for the colour `N`. -/
theorem sineProd_mul_le_diagSum {t u : ℕ} (ht : t < N) (hu : u < N) :
    sineProd N t * sineProd N u ≤ diagSum N := by
  have h1 : sineProd N t ^ 2 ≤ diagSum N :=
    single_le_sum (fun i _ => sq_nonneg (sineProd N i)) (mem_range.2 ht)
  have h2 : sineProd N u ^ 2 ≤ diagSum N :=
    single_le_sum (fun i _ => sq_nonneg (sineProd N i)) (mem_range.2 hu)
  nlinarith [two_mul_le_add_sq (sineProd N t) (sineProd N u)]

/-- The value for the colour `N` is at least `1`. -/
theorem one_le_diagSum (hN : 0 < N) : 1 ≤ diagSum N := by
  have h := sineProd_mul_le_diagSum hN hN
  simpa [sineProd] using h

/-- A difference of cosines is, up to sign, a product of two sines. -/
theorem abs_cosDiff {x j : ℕ} (hxj : x + j < N) :
    |cosDiff N x j| = sine N (x + j) * sine N (max x j - min x j) := by
  wlog hjx : j ≤ x generalizing x j
  · rw [max_comm x j, min_comm x j, add_comm x j, ← this (by omega) (by omega), cosDiff, cosDiff,
      abs_sub_comm]
  rw [max_eq_left hjx, min_eq_right hjx, cosDiff, ← mul_sub, cos_sub_cos]
  have e1 : (2 * π * x / N + 2 * π * j / N) / 2 = π * ((x + j : ℕ) : ℝ) / N := by
    push_cast
    ring
  have e2 : (2 * π * x / N - 2 * π * j / N) / 2 = π * ((x - j : ℕ) : ℝ) / N := by
    push_cast [Nat.cast_sub hjx]
    ring
  rw [e1, e2, sine, sine, mul_assoc, abs_mul, abs_mul, abs_two, abs_neg, abs_two, abs_mul,
    abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_),
    abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)]
  · ring
  all_goals
    refine div_le_of_le_mul₀ (Nat.cast_nonneg N) pi_pos.le ?_
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega)) pi_pos.le

/-- The products of cosine differences before the vanishing one, in products of sines. -/
theorem sine_mul_prod_cosDiff {x : ℕ} (hx : 2 * x ≤ N) :
    ∀ n < x, (N : ℝ) * sine N x * |∏ i ∈ range n, cosDiff N x (i + 1)| =
      sineProd N (x + n) * sineProd N (N - x + n) := by
  intro n
  induction n with
  | zero =>
    intro h
    have hN1 : N - x = (N - 1 - x) + 1 := by omega
    rw [prod_range_zero, abs_one, mul_one, add_zero, add_zero, hN1, sineProd_succ, ← mul_assoc,
      sineProd_mul_sineProd (by omega), ← hN1, sine_sub (by omega)]
  | succ n ih =>
    intro h
    rw [prod_range_succ, abs_mul, ← mul_assoc, ih (by omega), abs_cosDiff (by omega),
      max_eq_left (by omega), min_eq_right (by omega), ← add_assoc x, ← add_assoc (N - x),
      sineProd_succ, sineProd_succ, ← sine_sub (show x - (n + 1) ≤ N by omega),
      show N - (x - (n + 1)) = N - x + n + 1 by omega]
    ring

/-- The products of cosine differences without the vanishing one, in products of sines. -/
theorem sine_mul_prod_erase_cosDiff {x : ℕ} (hx0 : 0 < x) :
    ∀ n, x ≤ n → n + x < N →
      sine N x * sine N (2 * x) * |∏ i ∈ (range n).erase (x - 1), cosDiff N x (i + 1)| =
        sineProd N (x + n) * sineProd N (n - x) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro h
    have hset : (range x).erase (x - 1) = range (x - 1) := by
      ext i
      rw [mem_erase, mem_range, mem_range]
      omega
    have h1 := sine_mul_prod_cosDiff (N := N) (x := x) (by omega) (x - 1) (by omega)
    rw [show N - x + (x - 1) = N - 1 by omega, sineProd_pred (by omega)] at h1
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have h2 : sine N x * |∏ i ∈ range (x - 1), cosDiff N x (i + 1)| =
        sineProd N (x + (x - 1)) := mul_left_cancel₀ hN (by linear_combination h1)
    rw [hset, mul_right_comm, h2, Nat.sub_self, show x + x = x + (x - 1) + 1 by omega,
      sineProd_succ, show x + (x - 1) + 1 = 2 * x by omega]
    simp [sineProd]
  | succ n hn ih =>
    intro h
    rw [range_add_one, erase_insert_of_ne (by omega), prod_insert (by simp [mem_erase]), abs_mul,
      mul_left_comm, ih (by omega), abs_cosDiff (by omega), max_eq_right (by omega),
      min_eq_left (by omega), show x + (n + 1) = x + n + 1 by omega,
      show n + 1 - x = n - x + 1 by omega, sineProd_succ, sineProd_succ]
    ring

/-- The difference of cosines with equal arguments vanishes. -/
theorem cosDiff_self (N x : ℕ) : cosDiff N x x = 0 :=
  sub_self _

/-- The products of cosine differences from the vanishing one on vanish. -/
theorem prod_cosDiff_eq_zero {x n : ℕ} (hx0 : 0 < x) (hn : x ≤ n) :
    ∏ i ∈ range n, cosDiff N x (i + 1) = 0 :=
  prod_eq_zero (i := x - 1) (mem_range.2 (by omega))
    (by rw [show x - 1 + 1 = x by omega, cosDiff_self])

end ConjectureProofs.VolumeConjecture.Cable

/-
Tests for `Canon.Published2.KauffmanSMatrix`.
-/
import Canon.AffineSl2.ModularInvariant
import Canon.Lemmas.QuantumSl2.BalancedInversion
import Canon.Published2.KauffmanSMatrix
import Canon.TuraevViro.Admissible
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Tests for the S-matrix of the Kauffman bracket

* The entries are symmetric, and `q - q⁻¹` times an entry is a difference of two powers of `q`; for
  `q = exp (π i / (k + 2))` they are those of affine `sl₂` divided by the one at the vacuum.
* At the level five the S-matrix of the even colours is that of the Fibonacci anyons; at any odd
  level `r` its square is a number.
* Verlinde's rule: at the level `r` the columns of the S-matrix multiply by the truncated
  Clebsch–Gordan rule, whose terms are the admissible triples of colours.
-/

noncomputable section

namespace Published2.KauffmanSMatrix.Sanity

open Finset

variable {R : Type*} [CommRing R]

/-- The S-matrix is symmetric. -/
theorem entry_comm (q : Rˣ) (i j : ℕ) : entry q i j = entry q j i := by
  rw [entry, entry, mul_comm]

/-- The even colours at the level five, over the field with eleven elements, in which `4` is a
primitive fifth root of unity and also a solution `φ` of `φ² = φ + 1`: the S-matrix is the one of
the Fibonacci anyons, with the rows `1, φ` and `φ, -1`. -/
theorem entry_fibonacci :
    let q : (ZMod 11)ˣ := ⟨4, 3, by decide, by decide⟩
    entry q 0 0 = 1 ∧ entry q 0 2 = 4 ∧ entry q 2 0 = 4 ∧ entry q 2 2 = -1 := by
  decide

/-- Test helper: the entry multiplied by `q - q⁻¹`. -/
def numerator (q : Rˣ) (i j : ℕ) : R :=
  (q : R) ^ ((i + 1) * (j + 1)) - ((q⁻¹ : Rˣ) : R) ^ ((i + 1) * (j + 1))

/-- Multiplied by `q - q⁻¹` the entry is `q ^ ((i + 1) (j + 1)) - q ^ (-(i + 1) (j + 1))`. -/
theorem entry_mul_sub (q : Rˣ) (i j : ℕ) :
    entry q i j * ((q : R) - ((q⁻¹ : Rˣ) : R)) = numerator q i j :=
  balancedInt_natCast_mul_sub q _

/-- For `q = exp (π i / (k + 2))` the entries are those of the S-matrix of affine `sl₂` at level
`k`, divided by its entry at the vacuum. -/
theorem entry_eq_sMatrix (k : ℕ) (i j : Fin (k + 1)) {q : ℂˣ}
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / (k + 2))) :
    entry q i j = AffineSl2.sMatrix k i j / AffineSl2.sMatrix k 0 0 := by
  have h (i j : Fin (k + 1)) : numerator q i j =
      2 * Complex.I * (Real.sqrt (2 / (k + 2)) : ℂ)⁻¹ * AffineSl2.sMatrix k i j := by
    have h1 : ((q⁻¹ : ℂˣ) : ℂ) = Complex.exp (-(Real.pi * Complex.I / (k + 2))) := by
      rw [Units.val_inv_eq_inv_val, hq, Complex.exp_neg]
    have h2 : (Real.sqrt (2 / (k + 2)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
    set z : ℂ := Real.pi * (((i : ℕ) + 1) * ((j : ℕ) + 1)) / (k + 2) with hz
    have h3 : ((((i : ℕ) + 1) * ((j : ℕ) + 1) : ℕ) : ℂ) * (Real.pi * Complex.I / (k + 2)) =
        z * Complex.I := by
      rw [hz]
      push_cast
      ring
    have h4 : ((Real.sin (Real.pi * (((i : ℕ) + 1) * ((j : ℕ) + 1)) / (k + 2)) : ℝ) : ℂ) =
        Complex.sin z := by
      rw [Complex.ofReal_sin, hz]
      push_cast
      rfl
    rw [numerator, hq, h1, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_neg, h3,
      AffineSl2.sMatrix, Matrix.of_apply, Complex.ofReal_mul, mul_assoc, inv_mul_cancel_left₀ h2, h4,
      Complex.sin, neg_mul]
    linear_combination (Complex.exp (z * Complex.I) - Complex.exp (-(z * Complex.I))) *
      Complex.I_sq
  have h0 : ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) = numerator q 0 0 := by simp [numerator]
  have hne : (q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ) ≠ 0 := by
    have hk : (0 : ℝ) < Real.pi / (k + 2) := by positivity
    have hk' : Real.pi / (k + 2) < Real.pi := div_lt_self Real.pi_pos (by norm_cast; omega)
    have hsin := (Real.sin_pos_of_pos_of_lt_pi hk hk').ne'
    rw [Units.val_inv_eq_inv_val, hq, ← Complex.exp_neg,
      show (Real.pi * Complex.I / (k + 2) : ℂ) = ((Real.pi / (k + 2) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
    intro h5
    refine Complex.ofReal_ne_zero.2 hsin ?_
    rw [Complex.ofReal_sin, Complex.sin, neg_mul]
    linear_combination (-Complex.I / 2) * h5
  have h1 := h i j
  have h2 := h0.trans (h 0 0)
  set c : ℂ := 2 * Complex.I * (Real.sqrt (2 / (k + 2)) : ℂ)⁻¹
  have hc : c ≠ 0 := fun h3 => hne (h2.trans (by rw [h3, zero_mul]))
  rw [eq_div_iff fun h3 => hne (h2.trans (by rw [h3, mul_zero])), ← mul_right_inj' hc, ← h1,
    ← entry_mul_sub, h2]
  ring

/-- Test helper: the powers with odd exponents below `2 m`, and their inverses, are all the powers
of `y` but the trivial one when `y ^ (2 m + 1) = 1`. -/
theorem sum_odd_powers (m : ℕ) {y : Rˣ} (hy : y ^ (2 * m + 1) = 1) :
    ∑ a ∈ range m, ((y : R) ^ (2 * a + 1) + ((y⁻¹ : Rˣ) : R) ^ (2 * a + 1)) =
      ∑ n ∈ range (2 * m + 1), (y : R) ^ n - 1 := by
  have h1 : ∀ a ∈ range m, ((y⁻¹ : Rˣ) : R) ^ (2 * a + 1) = (y : R) ^ (2 * (m - 1 - a) + 2) := by
    intro a ha
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow]
    congr 1
    rw [inv_eq_iff_mul_eq_one, ← pow_add, ← hy]
    congr 1
    have := mem_range.1 ha
    omega
  rw [sum_add_distrib, sum_congr rfl h1, sum_range_reflect (fun a => (y : R) ^ (2 * a + 2)) m,
    ← sum_add_distrib, sum_range_succ', pow_zero, add_sub_cancel_right]
  clear h1 hy
  induction m with
  | zero => rfl
  | succ m ih => rw [sum_range_succ, ih, mul_add, mul_one, sum_range_succ, sum_range_succ]; ring

/-- Test helper: the same sum for the numerators. -/
theorem sum_numerator_mul_numerator [IsDomain R] (m : ℕ) {q : Rˣ}
    (hq : IsPrimitiveRoot q (2 * m + 1)) {a b : ℕ} (ha : a < m) (hb : b < m) :
    ∑ l ∈ range m, numerator q (2 * a) (2 * l) * numerator q (2 * l) (2 * b) =
      if a = b then -(2 * m + 1 : R) else 0 := by
  set u : Rˣ := q ^ (2 * a + 1) with hu
  set v : Rˣ := q ^ (2 * b + 1) with hv
  have hpow : ∀ n : ℕ, (q ^ n) ^ (2 * m + 1) = 1 := fun n => by
    rw [← pow_mul, mul_comm, pow_mul, hq.pow_eq_one, one_pow]
  have hv' : v⁻¹ ^ (2 * m + 1) = 1 := by rw [inv_pow, hpow, inv_one]
  have h1 : ∀ l ∈ range m, numerator q (2 * a) (2 * l) * numerator q (2 * l) (2 * b) =
      (((u * v : Rˣ) : R) ^ (2 * l + 1) + (((u * v)⁻¹ : Rˣ) : R) ^ (2 * l + 1)) -
        (((u * v⁻¹ : Rˣ) : R) ^ (2 * l + 1) + (((u * v⁻¹)⁻¹ : Rˣ) : R) ^ (2 * l + 1)) := by
    intro l _
    rw [numerator, numerator, mul_comm (2 * l + 1), pow_mul, pow_mul, pow_mul, pow_mul, mul_inv,
      mul_inv, inv_inv, hu, hv]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, ← inv_pow]
    ring
  rw [sum_congr rfl h1, sum_sub_distrib,
    sum_odd_powers m (by rw [mul_pow, hpow, hpow, one_mul]),
    sum_odd_powers m (by rw [mul_pow, hpow, hv', one_mul])]
  have h2 : ∀ y : Rˣ, y ^ (2 * m + 1) = 1 → y ≠ 1 → ∑ n ∈ range (2 * m + 1), (y : R) ^ n = 0 := by
    intro y hy hy1
    have h3 := geom_sum_mul (y : R) (2 * m + 1)
    rw [← Units.val_pow_eq_pow_val, hy, Units.val_one, sub_self] at h3
    exact (mul_eq_zero.1 h3).resolve_right fun h => hy1 (Units.ext (sub_eq_zero.1 h))
  have h4 : u * v ≠ 1 := by
    rw [hu, hv, ← pow_add]
    intro h
    have h5 := (hq.pow_eq_one_iff_dvd _).1 h
    have h6 : 2 * m + 1 ∣ a + b + 1 := by
      refine (Nat.coprime_two_right.2 ⟨m, rfl⟩).dvd_of_dvd_mul_left ?_
      convert h5 using 1
      ring
    have := Nat.le_of_dvd (by omega) h6
    omega
  rw [h2 _ (by rw [mul_pow, hpow, hpow, one_mul]) h4]
  split_ifs with hab
  · subst hab
    rw [hu, hv, mul_inv_cancel]
    simp only [Units.val_one, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    push_cast
    ring
  · rw [h2 _ (by rw [mul_pow, hpow, hv', one_mul]) fun h => hab ?_]
    · ring
    · have h7 := hq.pow_inj (by omega) (by omega) (mul_inv_eq_one.1 h)
      omega

/-- At an odd level `r = 2 m + 1`, for `q = A²` a primitive root of unity of order `r`, the square
of the S-matrix of the even colours `0, 2, …, r - 3` is `-r / (q - q⁻¹)²`: in particular this matrix
is invertible. -/
theorem sum_entry_mul_entry [IsDomain R] (m : ℕ) {q : Rˣ} (hq : IsPrimitiveRoot q (2 * m + 1))
    {a b : ℕ} (ha : a < m) (hb : b < m) :
    (∑ l ∈ range m, entry q (2 * a) (2 * l) * entry q (2 * l) (2 * b)) *
      ((q : R) - ((q⁻¹ : Rˣ) : R)) ^ 2 = if a = b then -(2 * m + 1 : R) else 0 := by
  rw [← sum_numerator_mul_numerator m hq ha hb, sum_mul]
  refine sum_congr rfl fun l _ => ?_
  rw [← entry_mul_sub, ← entry_mul_sub]
  ring

/-- Test helper: Verlinde's rule for the numerators. -/
theorem numerator_mul_numerator {r : ℕ} {q : Rˣ} (hq : q ^ (2 * r) = 1) {i j : ℕ} (hi : i + 2 ≤ r)
    (hj : j + 2 ≤ r) (l : ℕ) :
    numerator q i l * numerator q j l =
      numerator q 0 l * ∑ k ∈ range (r - 1) with TuraevViro.Admissible r i j k, numerator q k l := by
  wlog hji : j ≤ i generalizing i j
  · rw [mul_comm, this hj hi (by omega)]
    congr 2
    refine filter_congr fun k _ => ?_
    simp only [TuraevViro.Admissible, add_comm j i]
    constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ <;>
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, h7, by omega⟩
  set x : R := (q : R) ^ (l + 1) with hx
  set y : R := ((q⁻¹ : Rˣ) : R) ^ (l + 1) with hy
  have hxy : x * y = 1 := by rw [hx, hy, ← mul_pow, Units.mul_inv, one_pow]
  have he : ∀ k, numerator q k l = x ^ (k + 1) - y ^ (k + 1) := fun k => by
    rw [numerator, hx, hy, ← pow_mul, ← pow_mul, mul_comm (k + 1)]
  -- the admissible colours are `i - j, i - j + 2, …`
  have hs : (range (r - 1)).filter (TuraevViro.Admissible r i j) =
      (range (min j (r - 2 - i) + 1)).image fun t => i - j + 2 * t := by
    ext k
    simp only [mem_filter, mem_range, mem_image, TuraevViro.Admissible, Nat.even_iff]
    constructor
    · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
      exact ⟨(k - (i - j)) / 2, by omega, by omega⟩
    · rintro ⟨t, ht, rfl⟩
      omega
  have ht : ∀ n N, (x - y) * ∑ t ∈ range N, (x ^ (n + 2 * t + 1) - y ^ (n + 2 * t + 1)) =
      x ^ (n + 2 * N) + y ^ (n + 2 * N) - (x ^ n + y ^ n) := fun n N => by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, mul_add, ih, show n + 2 * (N + 1) = n + 2 * N + 2 by ring]
      linear_combination (-(x ^ (n + 2 * N)) - y ^ (n + 2 * N)) * hxy
  rw [hs, sum_image fun _ _ _ _ h => by omega, he i, he j, he 0, zero_add, pow_one, pow_one]
  simp only [he]
  rw [ht]
  have h1 : (x ^ (i + 1) - y ^ (i + 1)) * (x ^ (j + 1) - y ^ (j + 1)) =
      x ^ (i + j + 2) + y ^ (i + j + 2) - (x ^ (i - j) + y ^ (i - j)) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hji
    have h2 : (x * y) ^ (j + 1) = 1 := by rw [hxy, one_pow]
    rw [Nat.add_sub_cancel_left]
    rw [mul_pow] at h2
    linear_combination (-(x ^ n) - y ^ n) * h2
  rw [h1]
  congr 1
  rcases le_total j (r - 2 - i) with h | h
  · rw [min_eq_left h, show i - j + 2 * (j + 1) = i + j + 2 by omega]
  · rw [min_eq_right h]
    have h3 : (x * y) ^ (i + j + 2) = 1 := by rw [hxy, one_pow]
    have h4 : x ^ (2 * r) = 1 := by
      rw [hx, ← pow_mul, mul_comm, pow_mul, ← Units.val_pow_eq_pow_val, hq, Units.val_one, one_pow]
    have h5 : y ^ (2 * r) = 1 := by
      have := congrArg (· ^ (2 * r)) hxy
      simpa [mul_pow, h4] using this
    have h6 : i - j + 2 * (r - 2 - i + 1) + (i + j + 2) = 2 * r := by omega
    rw [← h6, pow_add] at h4 h5
    rw [mul_pow] at h3
    set c := i - j + 2 * (r - 2 - i + 1)
    linear_combination (-(y ^ (i + j + 2))) * h4 + (-(x ^ (i + j + 2))) * h5 +
      (x ^ c + y ^ c) * h3

/-- Verlinde's rule at the level `r`, for `q = A²` with `q ^ (2 r) = 1` and `q² ≠ 1`: every column of
the S-matrix, divided by its entry at the colour zero, is a character of the truncated
Clebsch–Gordan rule, in which the colour `k` occurs in the product of `i` and `j` when the triple is
admissible. -/
theorem entry_mul_entry [IsDomain R] {r : ℕ} {q : Rˣ} (hq : q ^ (2 * r) = 1) (hq2 : q ^ 2 ≠ 1)
    {i j : ℕ} (hi : i + 2 ≤ r) (hj : j + 2 ≤ r) (l : ℕ) :
    entry q i l * entry q j l =
      entry q 0 l * ∑ k ∈ range (r - 1) with TuraevViro.Admissible r i j k, entry q k l := by
  have hne : (q : R) - ((q⁻¹ : Rˣ) : R) ≠ 0 := fun h => hq2 (by
    rw [pow_two, ← eq_inv_iff_mul_eq_one]
    exact Units.ext (sub_eq_zero.1 h))
  refine mul_right_cancel₀ (pow_ne_zero 2 hne) ?_
  have h := numerator_mul_numerator hq hi hj l
  simp only [← entry_mul_sub, ← sum_mul] at h
  linear_combination h

end Published2.KauffmanSMatrix.Sanity

end

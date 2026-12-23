import Canon.RepresentationTheory.QuantumGroup.AkutsuDeguchiOhtsukiBracket
import Canon.Lemmas.AkutsuDeguchiOhtsuki.Bracket

/-!
# Tests for the powers `s^k` and the numbers `[k]` of Akutsu, Deguchi and Ohtsuki

* Values of `s^k`: `s = √-1` for `N = 2`, `s = 1/2 + (√3/2)√-1` for `N = 3`, `s^N = -1`, a
  half-integer and a non-real exponent; `s` is a primitive `2N`-th root of unity, so `s^N ≠ 1`.
* Properties of `s^k`: the exponential laws, agreement with the powers of `s` at natural numbers
  and with the complex power of `exp(π√-1/N)`.
* Values of `[k]`: `[0] = 0`, `[1] = 1`, `[N] = 0`, `[2] = 1` for `N = 3`, `[2] = √2` for
  `N = 4`, `[3] = 2` for `N = 6`, `[1/2] = √2/2` for `N = 2`; `[2] ≠ 2` for `N = 4`.
* Properties of `[k]`: the quotient of sines, the expansion of `[n]` as a sum of powers of `s`,
  oddness, the two symmetries, the recursion, the identity `[a][b+1] - [a+1][b] = [a-b]`,
  positivity on the real interval from `0` to `N`.
* The values at `N = 0` and `N = 1`, which the source leaves out.
-/

namespace AkutsuDeguchiOhtsukiBracketSanity

open AkutsuDeguchiOhtsuki

/-! ### The powers `s^k` -/

/-- Value: for `N = 2`, `s = √-1`. -/
theorem sPow_two_one : sPow 2 1 = Complex.I :=
  AkutsuDeguchiOhtsuki.sPow_two_one

/-- Value: for `N = 3`, `s = 1/2 + (√3/2)√-1`. -/
theorem sPow_three_one : sPow 3 1 = 1 / 2 + (Real.sqrt 3 / 2 : ℝ) * Complex.I :=
  AkutsuDeguchiOhtsuki.sPow_three_one

/-- Value at an exponent that is not an integer: for `N = 2`,
`s^(1/2) = √2/2 + (√2/2)√-1`. -/
theorem sPow_two_half :
    sPow 2 (1 / 2) = (Real.sqrt 2 / 2 : ℝ) + (Real.sqrt 2 / 2 : ℝ) * Complex.I :=
  AkutsuDeguchiOhtsuki.sPow_two_half

/-- Value at an exponent that is not real: `s^(√-1)` is the real number `exp(-π/N)`. -/
theorem sPow_I : ∀ N : ℕ, sPow N Complex.I = (Real.exp (-(Real.pi / N)) : ℝ) :=
  AkutsuDeguchiOhtsuki.sPow_I

/-- Value: `s^N = -1` for `N ≥ 1`. -/
theorem sPow_self : ∀ N : ℕ, N ≠ 0 → sPow N N = -1 :=
  fun _ hN => AkutsuDeguchiOhtsuki.sPow_self hN

/-- The number `s` is a primitive `2N`-th root of unity, for `N ≥ 1`. -/
theorem isPrimitiveRoot_sPow_one : ∀ N : ℕ, N ≠ 0 → IsPrimitiveRoot (sPow N 1) (2 * N) :=
  fun _ hN => AkutsuDeguchiOhtsuki.isPrimitiveRoot_sPow_one hN

/-- Something that fails: `s` is not an `N`-th root of unity, for `N ≥ 1`. -/
theorem sPow_one_pow_ne_one : ∀ N : ℕ, N ≠ 0 → sPow N 1 ^ N ≠ 1 := by
  intro N hN h
  rw [← AkutsuDeguchiOhtsuki.sPow_natCast, AkutsuDeguchiOhtsuki.sPow_self hN] at h
  norm_num at h

/-- Property: `s^(a+b) = s^a s^b`. -/
theorem sPow_add : ∀ (N : ℕ) (a b : ℂ), sPow N (a + b) = sPow N a * sPow N b :=
  AkutsuDeguchiOhtsuki.sPow_add

/-- Property: `s^(-a)` is the inverse of `s^a`, and `s^0 = 1`. -/
theorem sPow_neg : ∀ (N : ℕ) (a : ℂ), sPow N (-a) = (sPow N a)⁻¹ ∧ sPow N 0 = 1 :=
  fun N a => ⟨AkutsuDeguchiOhtsuki.sPow_neg N a, AkutsuDeguchiOhtsuki.sPow_zero N⟩

/-- Property: at a natural number `n` the power `s^n` is the `n`-th power of `s`. -/
theorem sPow_natCast : ∀ N n : ℕ, sPow N n = sPow N 1 ^ n :=
  AkutsuDeguchiOhtsuki.sPow_natCast

/-- Property: the `N` powers `s^{p-i}` with `0 ≤ i < N` are pairwise different, for every
complex number `p`. -/
theorem sPow_sub_injective :
    ∀ (N : ℕ) (p : ℂ) (i j : Fin N), sPow N (p - (i : ℕ)) = sPow N (p - (j : ℕ)) → i = j :=
  fun N p _ _ h => AkutsuDeguchiOhtsuki.sPow_sub_injective N p h

/-- The source's reading: for `N ≥ 1`, `s^k` is the power of the complex number `exp(π√-1/N)`
with the complex exponent `k`, taken with the principal value of the logarithm. -/
theorem sPow_eq_cpow :
    ∀ N : ℕ, N ≠ 0 → ∀ k : ℂ, sPow N k = Complex.exp (Real.pi * Complex.I / N) ^ k :=
  fun _ hN k => AkutsuDeguchiOhtsuki.sPow_eq_cpow hN k

/-- The value outside the source's range: at `N = 0` every power is `1`. -/
theorem sPow_zero_left : ∀ k : ℂ, sPow 0 k = 1 :=
  AkutsuDeguchiOhtsuki.sPow_zero_left

/-! ### The numbers `[k]` -/

/-- Values: `[0] = 0` and `[N] = 0`. -/
theorem qBracket_zero : ∀ N : ℕ, qBracket N 0 = 0 ∧ qBracket N N = 0 :=
  fun N => ⟨AkutsuDeguchiOhtsuki.qBracket_zero N, AkutsuDeguchiOhtsuki.qBracket_self N⟩

/-- Value: `[1] = 1` for `N ≥ 2`. -/
theorem qBracket_one : ∀ N : ℕ, 2 ≤ N → qBracket N 1 = 1 :=
  fun _ hN => AkutsuDeguchiOhtsuki.qBracket_one hN

/-- Value: `[2] = s + s^{-1}` for `N ≥ 2`. -/
theorem qBracket_two : ∀ N : ℕ, 2 ≤ N → qBracket N 2 = sPow N 1 + sPow N (-1) :=
  fun _ hN => AkutsuDeguchiOhtsuki.qBracket_two hN

/-- Value: for `N = 3`, `[2] = 1`. -/
theorem qBracket_three_two : qBracket 3 2 = 1 :=
  AkutsuDeguchiOhtsuki.qBracket_three_two

/-- Value: for `N = 4`, `[2] = √2`. -/
theorem qBracket_four_two : qBracket 4 2 = (Real.sqrt 2 : ℝ) :=
  AkutsuDeguchiOhtsuki.qBracket_four_two

/-- Value: for `N = 6`, `[3] = 2`. -/
theorem qBracket_six_three : qBracket 6 3 = 2 :=
  AkutsuDeguchiOhtsuki.qBracket_six_three

/-- Value at an argument that is not an integer: for `N = 2`, `[1/2] = √2/2`. -/
theorem qBracket_two_half : qBracket 2 (1 / 2) = (Real.sqrt 2 / 2 : ℝ) :=
  AkutsuDeguchiOhtsuki.qBracket_two_half

/-- Something that fails: `[k]` is not `k`; for `N = 4`, `[2] ≠ 2`. -/
theorem qBracket_four_two_ne : qBracket 4 2 ≠ 2 := by
  rw [AkutsuDeguchiOhtsuki.qBracket_four_two]
  intro h
  have h2 : Real.sqrt 2 = 2 := by exact_mod_cast h
  have h3 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [h2] at h3
  norm_num at h3

/-- Property: `[k] = sin(kπ/N)/sin(π/N)`. -/
theorem qBracket_eq_sin_div :
    ∀ (N : ℕ) (k : ℂ), qBracket N k = Complex.sin (k * Real.pi / N) / Complex.sin (Real.pi / N) :=
  AkutsuDeguchiOhtsuki.qBracket_eq_sin_div

/-- Property: for a natural number `n` and `N ≥ 2`, `[n] = s^{n-1} + s^{n-3} + ⋯ + s^{1-n}`. -/
theorem qBracket_natCast :
    ∀ N : ℕ, 2 ≤ N → ∀ n : ℕ, qBracket N n = ∑ j ∈ Finset.range n, sPow N ((n : ℂ) - 1 - 2 * j) :=
  fun _ hN n => AkutsuDeguchiOhtsuki.qBracket_natCast hN n

/-- Property: `[-k] = -[k]`. -/
theorem qBracket_neg : ∀ (N : ℕ) (k : ℂ), qBracket N (-k) = -qBracket N k :=
  AkutsuDeguchiOhtsuki.qBracket_neg

/-- Property: `[k + N] = -[k]` and `[N - k] = [k]`, for `N ≥ 1`. -/
theorem qBracket_add_self :
    ∀ N : ℕ, N ≠ 0 → ∀ k : ℂ,
      qBracket N (k + N) = -qBracket N k ∧ qBracket N (N - k) = qBracket N k :=
  fun _ hN k => ⟨AkutsuDeguchiOhtsuki.qBracket_add_self hN k,
    AkutsuDeguchiOhtsuki.qBracket_self_sub hN k⟩

/-- Property: the recursion `[k + 1] = [2][k] - [k - 1]`, for `N ≥ 2`. -/
theorem qBracket_add_one :
    ∀ N : ℕ, 2 ≤ N → ∀ k : ℂ,
      qBracket N (k + 1) = qBracket N 2 * qBracket N k - qBracket N (k - 1) :=
  fun _ hN k => AkutsuDeguchiOhtsuki.qBracket_add_one hN k

/-- Property: `[a][b + 1] - [a + 1][b] = [a - b]`, for `N ≥ 2`. -/
theorem qBracket_mul_sub_mul :
    ∀ N : ℕ, 2 ≤ N → ∀ a b : ℂ,
      qBracket N a * qBracket N (b + 1) - qBracket N (a + 1) * qBracket N b = qBracket N (a - b) :=
  fun _ hN a b => AkutsuDeguchiOhtsuki.qBracket_mul_sub_mul hN a b

/-- Property: for `N ≥ 2` and a real number `0 < x < N`, `[x]` is a positive real number. -/
theorem qBracket_pos :
    ∀ N : ℕ, 2 ≤ N → ∀ x : ℝ, 0 < x → x < N → ∃ r : ℝ, 0 < r ∧ qBracket N x = r :=
  fun N hN x h0 hx => ⟨_, AkutsuDeguchiOhtsuki.sin_div_sin_pos hN h0 hx,
    AkutsuDeguchiOhtsuki.qBracket_ofReal N x⟩

/-- The values outside the source's range: at `N = 0` and at `N = 1` the denominator
`s - s^{-1}` is `0` and `[k] = 0`. -/
theorem qBracket_zero_left : ∀ k : ℂ, qBracket 0 k = 0 ∧ qBracket 1 k = 0 :=
  fun k => ⟨AkutsuDeguchiOhtsuki.qBracket_zero_left k, AkutsuDeguchiOhtsuki.qBracket_one_left k⟩

end AkutsuDeguchiOhtsukiBracketSanity

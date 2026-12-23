import Canon.Slope.QuasiPolynomial
import Mathlib

/-!
# Tests for quadratic quasi-polynomials

Examples from Garoufalidis's paper (the period-two degree `n²(1+(−1)ⁿ)/2 + 17`, the degree of the
coloured Jones polynomial of the `(−2,3,7)` pretzel knot), functions that are not quadratic
quasi-polynomials (the cube, and the source's degree sequence with its finitely many exceptions),
uniqueness of the coefficient functions, and the basic properties of the period.
-/

namespace QuadraticQuasiPolynomial

open Filter Topology

/-! ### The period -/

/-- The period is a positive common period of the three coefficient functions. -/
theorem period_mem (P : QuadraticQuasiPolynomial) :
    0 < P.period ∧ Function.Periodic P.a P.period ∧ Function.Periodic P.b P.period ∧
      Function.Periodic P.c P.period :=
  Nat.sInf_mem (s := {π : ℕ | 0 < π ∧
    Function.Periodic P.a π ∧ Function.Periodic P.b π ∧ Function.Periodic P.c π}) P.exists_period

/-- The period is positive. -/
theorem period_pos (P : QuadraticQuasiPolynomial) : 0 < P.period := P.period_mem.1

/-- The period is at most any positive common period of the coefficients. -/
theorem period_le (P : QuadraticQuasiPolynomial) {π : ℕ} (hπ : 0 < π)
    (ha : Function.Periodic P.a π) (hb : Function.Periodic P.b π) (hc : Function.Periodic P.c π) :
    P.period ≤ π :=
  Nat.sInf_le (s := {π : ℕ | 0 < π ∧
    Function.Periodic P.a π ∧ Function.Periodic P.b π ∧ Function.Periodic P.c π}) ⟨hπ, ha, hb, hc⟩

/-- A function on `ℕ` with periods `p` and `q` has period `gcd p q`. -/
theorem periodic_gcd {f : ℕ → ℚ} {p q : ℕ} (hp : Function.Periodic f p)
    (hq : Function.Periodic f q) : Function.Periodic f (Nat.gcd p q) := by
  intro x
  rcases Nat.eq_zero_or_pos p with rfl | hppos
  · simpa using hq x
  rcases (Nat.le_of_dvd hppos (Nat.gcd_dvd_right q p)).lt_or_eq with hlt | heq
  · obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_gcd hlt
    have e : q * m = p * (q * m / p) + Nat.gcd q p := by
      have := Nat.div_add_mod (q * m) p
      rw [hm] at this
      exact this.symm
    have h1 : f (x + Nat.gcd q p + (q * m / p : ℕ) * p) = f (x + Nat.gcd q p) := by
      simpa using (hp.nat_mul (q * m / p)) (x + Nat.gcd q p)
    have h2 : f (x + (m : ℕ) * q) = f x := by simpa using (hq.nat_mul m) x
    have e2 : x + Nat.gcd q p + (q * m / p) * p = x + m * q := by
      rw [Nat.mul_comm m q]
      generalize q * m / p = t at e
      rw [e]; ring
    rw [Nat.gcd_comm p q, ← h1, e2, h2]
  · rw [Nat.gcd_comm p q, heq]
    exact hp x

/-- The period divides every common period of the coefficients. -/
theorem period_dvd (P : QuadraticQuasiPolynomial) {π : ℕ}
    (ha : Function.Periodic P.a π) (hb : Function.Periodic P.b π) (hc : Function.Periodic P.c π) :
    P.period ∣ π := by
  obtain ⟨h0, h1, h2, h3⟩ := P.period_mem
  have hg : 0 < Nat.gcd P.period π := Nat.gcd_pos_of_pos_left _ h0
  have hle := P.period_le hg (periodic_gcd h1 ha) (periodic_gcd h2 hb) (periodic_gcd h3 hc)
  have : Nat.gcd P.period π = P.period :=
    le_antisymm (Nat.le_of_dvd h0 (Nat.gcd_dvd_left _ _)) hle
  rw [← this]
  exact Nat.gcd_dvd_right _ _

/-- Period at most two means that `2` is a common period of the coefficients. -/
theorem period_le_two_iff (P : QuadraticQuasiPolynomial) :
    P.period ≤ 2 ↔
      Function.Periodic P.a 2 ∧ Function.Periodic P.b 2 ∧ Function.Periodic P.c 2 := by
  constructor
  · intro h
    obtain ⟨h0, h1, h2, h3⟩ := P.period_mem
    have : P.period = 1 ∨ P.period = 2 := by omega
    rcases this with h | h
    · rw [h] at h1 h2 h3
      exact ⟨by simpa using h1.nat_mul 2, by simpa using h2.nat_mul 2, by simpa using h3.nat_mul 2⟩
    · rw [h] at h1 h2 h3
      exact ⟨h1, h2, h3⟩
  · rintro ⟨ha, hb, hc⟩
    exact P.period_le two_pos ha hb hc

/-! ### Polynomials -/

/-- Constant coefficients: an honest polynomial of degree at most two. -/
def ofCoeffs (a b c : ℚ) : QuadraticQuasiPolynomial where
  a := fun _ => a
  b := fun _ => b
  c := fun _ => c
  exists_period := ⟨1, one_pos, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The value of a polynomial. -/
theorem eval_ofCoeffs (a b c : ℚ) (n : ℕ) :
    (ofCoeffs a b c).eval n = a * (n : ℚ) ^ 2 + b * n + c := rfl

/-- Garoufalidis, Example 1.2: the degree `2n² + 2n` of the knot `8₁₇` at `n = 3`. -/
theorem eval_ofCoeffs_eight_seventeen : (ofCoeffs 2 2 0).eval 3 = 24 := by
  norm_num [eval_ofCoeffs]

/-- Garoufalidis, Example 1.2: some quadratic quasi-polynomial takes the values `2n² + 2n`, the
highest degree of the coloured Jones polynomial of the knot `8₁₇`. -/
theorem exists_eval_eq_eight_seventeen :
    ∃ P : QuadraticQuasiPolynomial, ∀ n : ℕ, P.eval n = 2 * (n : ℚ) ^ 2 + 2 * n :=
  ⟨ofCoeffs 2 2 0, fun n => by simp [eval_ofCoeffs]⟩

/-- The value at `3` when the coefficients there are `2`, `2` and `0`: `2 · 9 + 2 · 3 = 24`. -/
theorem eval_three_of_coeffs (P : QuadraticQuasiPolynomial) (ha : P.a 3 = 2) (hb : P.b 3 = 2)
    (hc : P.c 3 = 0) : P.eval 3 = 24 := by
  rw [eval, ha, hb, hc]
  norm_num

/-- Polynomials are the quasi-polynomials of period one. -/
theorem period_ofCoeffs (a b c : ℚ) : (ofCoeffs a b c).period = 1 :=
  le_antisymm ((ofCoeffs a b c).period_le one_pos (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    (ofCoeffs a b c).period_pos

/-! ### A quasi-polynomial of period two -/

/-- Garoufalidis, after Theorem 1: `n²(1+(−1)ⁿ)/2 + 17`, the degree for `n ≥ 5` of the
sequence `(1+(−1)ⁿ) q^(n²) + q¹⁷`. -/
def garoufalidisExample : QuadraticQuasiPolynomial where
  a := fun n => (1 + (-1) ^ n) / 2
  b := fun _ => 0
  c := fun _ => 17
  exists_period := ⟨2, two_pos, fun n => by simp [pow_add], fun _ => rfl, fun _ => rfl⟩

/-- Its value in closed form. -/
theorem eval_garoufalidisExample (n : ℕ) :
    garoufalidisExample.eval n = (n : ℚ) ^ 2 * (1 + (-1) ^ n) / 2 + 17 := by
  simp only [eval, garoufalidisExample]
  ring

/-- At even arguments it is `n² + 17`. -/
theorem eval_garoufalidisExample_even (n : ℕ) :
    garoufalidisExample.eval (2 * n) = (2 * n : ℚ) ^ 2 + 17 := by
  simp [eval, garoufalidisExample, pow_mul]

/-- At odd arguments it is `17`. -/
theorem eval_garoufalidisExample_odd (n : ℕ) :
    garoufalidisExample.eval (2 * n + 1) = 17 := by
  simp [eval, garoufalidisExample, pow_mul, pow_succ]

/-- Its period is two, and not one. -/
theorem period_garoufalidisExample : garoufalidisExample.period = 2 := by
  refine le_antisymm (garoufalidisExample.period_le two_pos (fun n => by
    simp [garoufalidisExample, pow_add]) (fun _ => rfl) (fun _ => rfl)) ?_
  by_contra h
  have h1 : garoufalidisExample.period = 1 := by
    have := garoufalidisExample.period_pos
    omega
  have := garoufalidisExample.period_mem.2.1 0
  rw [h1] at this
  norm_num [garoufalidisExample] at this

/-! ### The pretzel knot `(−2,3,7)` -/

/-- The rounding term `0, 1/8, 1/2, 1/8` of period four in Garoufalidis's Example 1.3. -/
def pretzelRemainder (n : ℕ) : ℚ :=
  if n % 4 = 0 then 0 else if n % 4 = 2 then 1 / 2 else 1 / 8

/-- Garoufalidis, Example 1.3: the highest degree of the coloured Jones polynomial of the
`(−2,3,7)` pretzel knot, `37/8 n² + 17/2 n` rounded down to an integer. -/
def pretzelExample : QuadraticQuasiPolynomial where
  a := fun _ => 37 / 8
  b := fun _ => 17 / 2
  c := fun n => -pretzelRemainder n
  exists_period := ⟨4, by norm_num, fun _ => rfl, fun _ => rfl, fun n => by
    simp [pretzelRemainder, Nat.add_mod_right]⟩

/-- The pretzel example is the integer part of `37/8 n² + 17/2 n`; in particular it takes
integer values although its coefficients do not. -/
theorem eval_pretzelExample (n : ℕ) :
    pretzelExample.eval n = ⌊(37 / 8 : ℚ) * (n : ℚ) ^ 2 + 17 / 2 * n⌋ := by
  have h : ∀ k r : ℕ, r < 4 →
      pretzelExample.eval (4 * k + r) = (74 * k ^ 2 + 37 * k * r + 34 * k +
        (37 * r ^ 2 + 68 * r) / 8 : ℕ) := by
    intro k r hr
    interval_cases r <;> simp [eval, pretzelExample, pretzelRemainder, Nat.add_mod] <;>
      ring
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r : ℕ, r < 4 ∧ n = 4 * k + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 4).symm⟩
  rw [h k r hr]
  symm
  rw [show ((74 * k ^ 2 + 37 * k * r + 34 * k + (37 * r ^ 2 + 68 * r) / 8 : ℕ) : ℚ)
    = ((74 * k ^ 2 + 37 * k * r + 34 * k + (37 * r ^ 2 + 68 * r) / 8 : ℕ) : ℤ) by norm_cast]
  congr 1
  rw [Int.floor_eq_iff]
  interval_cases r <;> push_cast <;> constructor <;> norm_num <;> nlinarith [sq_nonneg (k : ℚ)]

/-- Garoufalidis, Example 1.3: some quadratic quasi-polynomial takes the values `37/8 n² + 17/2 n`
rounded down, the highest degree of the coloured Jones polynomial of the `(−2,3,7)` pretzel knot. -/
theorem exists_eval_eq_pretzel :
    ∃ P : QuadraticQuasiPolynomial, ∀ n : ℕ,
      P.eval n = ⌊(37 / 8 : ℚ) * (n : ℚ) ^ 2 + 17 / 2 * n⌋ :=
  ⟨pretzelExample, eval_pretzelExample⟩

/-- The first values `13, 35, 67, 108` of the pretzel example. -/
theorem eval_pretzelExample_values :
    pretzelExample.eval 1 = 13 ∧ pretzelExample.eval 2 = 35 ∧ pretzelExample.eval 3 = 67 ∧
      pretzelExample.eval 4 = 108 := by
  norm_num [eval, pretzelExample, pretzelRemainder]

/-- Its period is four. -/
theorem period_pretzelExample : pretzelExample.period = 4 := by
  have hle : pretzelExample.period ≤ 4 :=
    pretzelExample.period_le (by norm_num) (fun _ => rfl) (fun _ => rfl) (fun n => by
      simp [pretzelExample, pretzelRemainder, Nat.add_mod_right])
  have hpos := pretzelExample.period_pos
  have hc := pretzelExample.period_mem.2.2.2
  by_contra hne
  have h123 :
      pretzelExample.period = 1 ∨ pretzelExample.period = 2 ∨ pretzelExample.period = 3 := by
    omega
  rcases h123 with h | h | h
  · have := hc 0
    rw [h] at this
    norm_num [pretzelExample, pretzelRemainder] at this
  · have := hc 0
    rw [h] at this
    norm_num [pretzelExample, pretzelRemainder] at this
  · have := hc 0
    rw [h] at this
    norm_num [pretzelExample, pretzelRemainder] at this

/-! ### Coefficients are determined by the values -/

/-- Along an arithmetic progression whose step is a common period, the coefficients are
constant. -/
theorem eval_add_mul_period (P : QuadraticQuasiPolynomial) {π : ℕ}
    (ha : Function.Periodic P.a π) (hb : Function.Periodic P.b π) (hc : Function.Periodic P.c π)
    (n k : ℕ) :
    P.eval (n + k * π) =
      P.a n * ((n + k * π : ℕ) : ℚ) ^ 2 + P.b n * ((n + k * π : ℕ) : ℚ) + P.c n := by
  have h1 : P.a (n + k * π) = P.a n := by simpa using (ha.nat_mul k) n
  have h2 : P.b (n + k * π) = P.b n := by simpa using (hb.nat_mul k) n
  have h3 : P.c (n + k * π) = P.c n := by simpa using (hc.nat_mul k) n
  simp only [eval, h1, h2, h3]

/-- A polynomial of degree at most two with three roots in arithmetic progression is zero. -/
theorem coeffs_eq_zero_of_three_roots {α β γ m s : ℚ} (hs : s ≠ 0)
    (h0 : α * m ^ 2 + β * m + γ = 0)
    (h1 : α * (m + s) ^ 2 + β * (m + s) + γ = 0)
    (h2 : α * (m + 2 * s) ^ 2 + β * (m + 2 * s) + γ = 0) : α = 0 ∧ β = 0 ∧ γ = 0 := by
  have hα : α = 0 := by
    have : α * (2 * s ^ 2) = 0 := by linear_combination h0 - 2 * h1 + h2
    have h2s : (2 * s ^ 2 : ℚ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp this).resolve_right h2s
  subst hα
  have hβ : β = 0 := by
    have : β * s = 0 := by linear_combination h1 - h0
    exact (mul_eq_zero.mp this).resolve_right hs
  subst hβ
  refine ⟨rfl, rfl, ?_⟩
  linear_combination h0

/-- Two quadratic quasi-polynomials with the same values for all large `n` have the same
coefficient functions: the leading coefficient `a(n)` and the linear coefficient `b(n)` of a
degree sequence do not depend on the presentation. -/
theorem eq_of_eventually_eval_eq {P Q : QuadraticQuasiPolynomial}
    (h : ∀ᶠ n in atTop, P.eval n = Q.eval n) : P = Q := by
  obtain ⟨p, hp, hPa, hPb, hPc⟩ := P.exists_period
  obtain ⟨q, hq, hQa, hQb, hQc⟩ := Q.exists_period
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have hπ : 0 < p * q := Nat.mul_pos hp hq
  have hPa' : Function.Periodic P.a (p * q) := by simpa [mul_comm] using hPa.nat_mul q
  have hPb' : Function.Periodic P.b (p * q) := by simpa [mul_comm] using hPb.nat_mul q
  have hPc' : Function.Periodic P.c (p * q) := by simpa [mul_comm] using hPc.nat_mul q
  have hQa' : Function.Periodic Q.a (p * q) := by simpa using hQa.nat_mul p
  have hQb' : Function.Periodic Q.b (p * q) := by simpa using hQb.nat_mul p
  have hQc' : Function.Periodic Q.c (p * q) := by simpa using hQc.nat_mul p
  have key : ∀ n : ℕ, P.a n = Q.a n ∧ P.b n = Q.b n ∧ P.c n = Q.c n := by
    intro n
    have e : ∀ k : ℕ, N ≤ k → (P.a n - Q.a n) * ((n + k * (p * q) : ℕ) : ℚ) ^ 2 +
        (P.b n - Q.b n) * ((n + k * (p * q) : ℕ) : ℚ) + (P.c n - Q.c n) = 0 := by
      intro k hk
      have hle : N ≤ n + k * (p * q) := by nlinarith
      have := hN _ hle
      rw [P.eval_add_mul_period hPa' hPb' hPc', Q.eval_add_mul_period hQa' hQb' hQc'] at this
      linear_combination this
    have e0 := e N le_rfl
    have e1 := e (N + 1) (by omega)
    have e2 := e (N + 2) (by omega)
    have hs : ((p * q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hπ.ne'
    have := coeffs_eq_zero_of_three_roots hs e0
      (by rw [← e1]; push_cast; ring) (by rw [← e2]; push_cast; ring)
    exact ⟨sub_eq_zero.mp this.1, sub_eq_zero.mp this.2.1, sub_eq_zero.mp this.2.2⟩
  ext n
  · exact (key n).1
  · exact (key n).2.1
  · exact (key n).2.2

/-- The leading coefficient is a limit: along `n + kπ` the ratio `eval / m²` tends to `a(n)`. -/
theorem tendsto_eval_div_sq (P : QuadraticQuasiPolynomial) {π : ℕ} (hπ : 0 < π)
    (ha : Function.Periodic P.a π) (hb : Function.Periodic P.b π) (hc : Function.Periodic P.c π)
    (n : ℕ) :
    Tendsto (fun k : ℕ => (P.eval (n + (k + 1) * π) : ℝ) / ((n + (k + 1) * π : ℕ) : ℝ) ^ 2)
      atTop (𝓝 (P.a n : ℝ)) := by
  have hφ : Tendsto (fun k : ℕ => ((n + (k + 1) * π : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun k => ?_) tendsto_id)
    simp only [id]
    nlinarith
  have h1 : Tendsto (fun k : ℕ => (P.b n : ℝ) / ((n + (k + 1) * π : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hφ
  have h2 : Tendsto (fun k : ℕ => (P.c n : ℝ) / ((n + (k + 1) * π : ℕ) : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hφ)
  have := (tendsto_const_nhds (x := (P.a n : ℝ))).add (h1.add h2)
  simp only [add_zero] at this
  refine this.congr fun k => ?_
  have hk : (((n + (k + 1) * π : ℕ)) : ℝ) ≠ 0 := by
    have : 0 < n + (k + 1) * π := by nlinarith
    positivity
  rw [P.eval_add_mul_period ha hb hc]
  push_cast
  push_cast at hk
  field_simp
  ring

/-! ### A function that is not a quadratic quasi-polynomial -/

/-- The cube `n³` does not agree with any quadratic quasi-polynomial for large `n`. -/
theorem not_eventually_eval_eq_cube (P : QuadraticQuasiPolynomial) :
    ¬ ∀ᶠ n : ℕ in atTop, P.eval n = (n : ℚ) ^ 3 := by
  intro h
  obtain ⟨p, hp, hPa, hPb, hPc⟩ := P.exists_period
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  obtain ⟨S, hS⟩ : ∃ S : ℕ, |P.a 0| + |P.b 0| + |P.c 0| < S := exists_nat_gt _
  set k := N + S + 1 with hk
  have hle : N ≤ 0 + k * p := by nlinarith
  have := hN _ hle
  rw [P.eval_add_mul_period hPa hPb hPc] at this
  set m : ℚ := ((0 + k * p : ℕ) : ℚ) with hm
  have hmS : (S : ℚ) + 1 ≤ m := by
    have : S + 1 ≤ 0 + k * p := by nlinarith
    rw [hm]; exact_mod_cast this
  have hm1 : (1 : ℚ) ≤ m := by
    have : (0 : ℚ) ≤ S := Nat.cast_nonneg S
    linarith
  have b1 : P.a 0 * m ^ 2 ≤ |P.a 0| * m ^ 2 := by
    gcongr; exact le_abs_self _
  have b2 : P.b 0 * m ≤ |P.b 0| * m ^ 2 := by
    have : P.b 0 * m ≤ |P.b 0| * m := by gcongr; exact le_abs_self _
    have : |P.b 0| * m ≤ |P.b 0| * m ^ 2 := by
      gcongr
      nlinarith
    linarith
  have b3 : P.c 0 ≤ |P.c 0| * m ^ 2 := by
    have : P.c 0 ≤ |P.c 0| := le_abs_self _
    have : |P.c 0| * 1 ≤ |P.c 0| * m ^ 2 := by
      gcongr
      nlinarith
    linarith
  have hlt : (|P.a 0| + |P.b 0| + |P.c 0|) * m ^ 2 < m ^ 3 := by
    have : (|P.a 0| + |P.b 0| + |P.c 0|) < m := by linarith
    have hm2 : 0 < m ^ 2 := by positivity
    calc (|P.a 0| + |P.b 0| + |P.c 0|) * m ^ 2 < m * m ^ 2 := by gcongr
      _ = m ^ 3 := by ring
  nlinarith

/-- Garoufalidis, after Theorem 1: the degree of `(1+(−1)ⁿ) q^(n²) + q¹⁷`, which is `n²` for
even `n ≥ 5` and `17` otherwise, is not a quadratic quasi-polynomial: it agrees for `n ≥ 5`
with one whose value at `2` is `4` and not `17`. So "for large `n`" cannot be dropped. -/
theorem not_exists_eval_eq_degree_with_exceptions :
    ¬ ∃ P : QuadraticQuasiPolynomial, ∀ n : ℕ,
      P.eval n = if 5 ≤ n ∧ Even n then (n : ℚ) ^ 2 else 17 := by
  rintro ⟨P, hP⟩
  let Q : QuadraticQuasiPolynomial :=
    ⟨fun n => if Even n then 1 else 0, fun _ => 0, fun n => if Even n then 0 else 17, 2,
      two_pos, fun n => by simp [Nat.even_add], fun _ => rfl, fun n => by simp [Nat.even_add]⟩
  have hQ : P = Q := by
    refine eq_of_eventually_eval_eq (eventually_atTop.mpr ⟨5, fun n hn => ?_⟩)
    rw [hP n]
    by_cases he : Even n <;> simp [eval, Q, he, hn]
  have h2 := hP 2
  rw [hQ] at h2
  norm_num [eval, Q] at h2

end QuadraticQuasiPolynomial

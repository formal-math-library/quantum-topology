import Canon.RepresentationTheory.QuantumGroup.SixJ.Asymptotic.Statements
import Canon.Lemmas.Hyperbolic.SixJGrowth.Exponent
import Canon.Lemmas.Hyperbolic.OctahedronVolume
import Canon.Lemmas.QuantumGroup.SixJ.RootOfUnity
import Canon.Lemmas.QuantumGroup.SixJ.TriangleAtRoot

/-!
# The bound `v₈` on the growth of quantum `6j`-symbols

Every summand of the alternating sum, times the four triangle coefficients, is at most
`exp ((r/2π) v₈ + 515 log r)`, and there are at most `r` nonzero summands.
-/

open Real Filter Finset UpperHalfSpace VolumeConjecture
open scoped Topology

namespace QuantumGroup

/-- The product `|2 sin (2π/r)| ⋯ |2 sin (2πn/r)|`, the absolute value of `{n}!`. -/
noncomputable def absSineFactorial (r n : ℕ) : ℝ :=
  ∏ i ∈ range n, |2 * sin (((i : ℝ) + 1) * (2 * π / r))|

/-- The absolute value of `ζ_r [i + 1]`. -/
theorem norm_zeta_mul_balancedInt (r i : ℕ) :
    ‖(turaevViroZeta r : ℂ) * balancedInt (turaevViroRoot r) (i + 1 : ℤ)‖ =
      |2 * sin (((i : ℝ) + 1) * (2 * π / r))| := by
  rw [turaevViroZeta_mul_balancedInt_eq_two_sin, Complex.norm_real, Real.norm_eq_abs]
  congr 3
  push_cast
  ring

/-- The absolute value of `ζ_r^n [n]!` is the product of sines. -/
theorem norm_zeta_pow_mul_balancedFactorial (r n : ℕ) :
    ‖(turaevViroZeta r : ℂ) ^ n * balancedFactorial (turaevViroRoot r) n‖ =
      absSineFactorial r n := by
  rw [balancedFactorial, absSineFactorial]
  conv_lhs => rw [← card_range n, ← prod_const, card_range, ← prod_mul_distrib, norm_prod]
  exact prod_congr rfl fun i _ => norm_zeta_mul_balancedInt r i

/-- The absolute value of `{n}!` is the product of sines. -/
theorem norm_curlyFactorial_eq_absSineFactorial (r n : ℕ) :
    ‖curlyFactorial r n‖ = absSineFactorial r n := by
  have hI : ∀ n : ℕ, curlyFactorial r n = ∏ i ∈ range n,
      Complex.I * ((turaevViroZeta r : ℂ) * balancedInt (turaevViroRoot r) (i + 1 : ℤ)) := by
    intro n
    induction n with
    | zero => simp [curlyFactorial]
    | succ n ih =>
      rw [prod_range_succ, ← ih, curlyFactorial, curlyFactorial,
        prod_Icc_succ_top (by omega), ← sub_zpow_turaevViroRoot_eq_I_mul,
        show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
      rfl
  rw [hI, norm_prod, absSineFactorial]
  refine prod_congr rfl fun i _ => ?_
  rw [norm_mul, Complex.norm_I, one_mul, norm_zeta_mul_balancedInt]

/-- Below the level the product of sines is the exponential of the logarithmic factorial. -/
theorem absSineFactorial_eq_exp {r n : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) (hn : n < r) :
    absSineFactorial r n = exp (oddRootLogFactorial r n) := by
  rw [absSineFactorial, oddRootLogFactorial, exp_sum]
  refine prod_congr rfl fun i hi => (exp_log ?_).symm
  rw [← norm_zeta_mul_balancedInt, norm_pos_iff]
  refine mul_ne_zero (Complex.ofReal_ne_zero.2 (turaevViroZeta_pos_of_three_le r hr3).ne') ?_
  have := balancedInt_turaevViroRoot_ne_zero (n := i + 1) hr (Nat.succ_pos i)
    (by have := mem_range.1 hi; omega)
  push_cast at this
  exact this

/-- From the level on the product of sines vanishes. -/
theorem absSineFactorial_eq_zero {r n : ℕ} (hr : 0 < r) (hn : r ≤ n) :
    absSineFactorial r n = 0 := by
  refine prod_eq_zero (mem_range.2 (show r - 1 < n by omega)) ?_
  rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one, sub_add_cancel,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hr.ne'), sin_two_pi, mul_zero, abs_zero]

/-- The factor of a face: the square root of the quotient of products of sines. -/
noncomputable def sineTriangle (r a b c : ℕ) : ℝ :=
  √(absSineFactorial r ((a + b - c) / 2) * absSineFactorial r ((b + c - a) / 2) *
    absSineFactorial r ((a + c - b) / 2) / absSineFactorial r ((a + b + c) / 2 + 1))

/-- The magnitude of a triangle coefficient in the products of sines. -/
theorem triangleMagnitude_eq (r a b c : ℕ) : triangleMagnitude r a b c = sineTriangle r a b c := by
  simp only [triangleMagnitude, sineTriangle, norm_mul, norm_curlyFactorial_eq_absSineFactorial]

/-- What admissibility of a triple of halved colours says about the colours. -/
theorem admissibleTriple_half {r a b c : ℕ}
    (h : TuraevViro.HalfInteger.IsAdmissibleTriple r ((a : ℚ) / 2) ((b : ℚ) / 2) ((c : ℚ) / 2)) :
    (a + 2 ≤ r ∧ b + 2 ≤ r ∧ c + 2 ≤ r) ∧ (c ≤ a + b ∧ a ≤ b + c ∧ b ≤ a + c) ∧
      (a + b + c) % 2 = 0 ∧ a + b + c + 4 ≤ 2 * r := by
  obtain ⟨⟨a', b', c', ⟨ha, hb, hc⟩, ea, eb, ec⟩, ⟨t1, t2, t3⟩, ⟨s, hs⟩, hle⟩ := h
  obtain rfl : a = a' := by exact_mod_cast (show (a : ℚ) = a' by linarith)
  obtain rfl : b = b' := by exact_mod_cast (show (b : ℚ) = b' by linarith)
  obtain rfl : c = c' := by exact_mod_cast (show (c : ℚ) = c' by linarith)
  refine ⟨⟨ha, hb, hc⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact_mod_cast (show (c : ℚ) ≤ a + b by linarith)
  · exact_mod_cast (show (a : ℚ) ≤ b + c by linarith)
  · exact_mod_cast (show (b : ℚ) ≤ a + c by linarith)
  · have h2 : ((a + b + c : ℕ) : ℤ) = 2 * s := by
      exact_mod_cast (show ((a + b + c : ℕ) : ℚ) = 2 * s by push_cast; linarith)
    omega
  · exact_mod_cast (show ((a + b + c + 4 : ℕ) : ℚ) ≤ ((2 * r : ℕ) : ℚ) by push_cast; linarith)

/-- The twelve halved excesses of the four faces are the differences of the three sums over
opposite pairs and the four face sums. -/
theorem racahQuadSum_sub_racahFaceSum {i j k l m n : ℕ}
    (h₁ : k ≤ i + j ∧ i ≤ j + k ∧ j ≤ i + k) (e₁ : (i + j + k) % 2 = 0)
    (h₂ : n ≤ i + m ∧ i ≤ m + n ∧ m ≤ i + n) (e₂ : (i + m + n) % 2 = 0)
    (h₃ : n ≤ j + l ∧ j ≤ l + n ∧ l ≤ j + n) (e₃ : (j + l + n) % 2 = 0)
    (h₄ : m ≤ k + l ∧ k ≤ l + m ∧ l ≤ k + m) (e₄ : (k + l + m) % 2 = 0) :
    ((i + j - k) / 2 = (i + j + l + m) / 2 - (k + l + m) / 2 ∧
      (j + k - i) / 2 = (j + k + m + n) / 2 - (i + m + n) / 2 ∧
      (i + k - j) / 2 = (i + k + l + n) / 2 - (j + l + n) / 2) ∧
    ((i + m - n) / 2 = (i + j + l + m) / 2 - (j + l + n) / 2 ∧
      (m + n - i) / 2 = (j + k + m + n) / 2 - (i + j + k) / 2 ∧
      (i + n - m) / 2 = (i + k + l + n) / 2 - (k + l + m) / 2) ∧
    ((j + l - n) / 2 = (i + j + l + m) / 2 - (i + m + n) / 2 ∧
      (l + n - j) / 2 = (i + k + l + n) / 2 - (i + j + k) / 2 ∧
      (j + n - l) / 2 = (j + k + m + n) / 2 - (k + l + m) / 2) ∧
    ((k + l - m) / 2 = (i + k + l + n) / 2 - (i + m + n) / 2 ∧
      (l + m - k) / 2 = (i + j + l + m) / 2 - (i + j + k) / 2 ∧
      (k + m - l) / 2 = (j + k + m + n) / 2 - (j + l + n) / 2) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega

/-- For any factorials whose absolute values are the products of sines, the four face factors
times the alternating sum are at most `r exp ((r/2π) v₈ + 515 log r)`. -/
theorem faces_mul_norm_racahSum_le {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) {a : Fin 6 → ℕ}
    (ha : TuraevViro.HalfInteger.IsAdmissibleSixTuple r
      (a 0 / 2) (a 1 / 2) (a 2 / 2) (a 3 / 2) (a 4 / 2) (a 5 / 2))
    (fact : ℕ → ℂ) (hfact : ∀ n, ‖fact n‖ = absSineFactorial r n) :
    sineTriangle r (a 0) (a 1) (a 2) * sineTriangle r (a 0) (a 4) (a 5) *
        sineTriangle r (a 1) (a 3) (a 5) * sineTriangle r (a 2) (a 3) (a 4) *
        ‖racahSum fact (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)‖ ≤
      r * exp (r / (2 * π) * (8 * Hyperbolic.lobachevsky (π / 4)) + 515 * log r) := by
  obtain ⟨h012, h135, h045, h234⟩ := ha
  obtain ⟨-, g0, e0, s0⟩ := admissibleTriple_half h012
  obtain ⟨-, g1, e1, s1⟩ := admissibleTriple_half h135
  obtain ⟨-, g2, e2, s2⟩ := admissibleTriple_half h045
  obtain ⟨-, g3, e3, s3⟩ := admissibleTriple_half h234
  obtain ⟨⟨b0, b1, b2⟩, -⟩ := admissibleTriple_half h012
  obtain ⟨⟨-, b3, b5⟩, -⟩ := admissibleTriple_half h135
  obtain ⟨⟨-, b4, -⟩, -⟩ := admissibleTriple_half h045
  set T := racahFaceSum (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) with hTdef
  set Q := racahQuadSum (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) with hQdef
  have T0 : T 0 = (a 0 + a 1 + a 2) / 2 := rfl
  have T1 : T 1 = (a 0 + a 4 + a 5) / 2 := rfl
  have T2 : T 2 = (a 1 + a 3 + a 5) / 2 := rfl
  have T3 : T 3 = (a 2 + a 3 + a 4) / 2 := rfl
  have Q0 : Q 0 = (a 0 + a 1 + a 3 + a 4) / 2 := rfl
  have Q1 : Q 1 = (a 0 + a 2 + a 3 + a 5) / 2 := rfl
  have Q2 : Q 2 = (a 1 + a 2 + a 4 + a 5) / 2 := rfl
  clear_value T Q
  have hsum : T 0 + T 1 + T 2 + T 3 = Q 0 + Q 1 + Q 2 := by omega
  have hT : ∀ i, T i + 2 ≤ r := fun i => by fin_cases i <;> simp [T0, T1, T2, T3] <;> omega
  have hQT : ∀ i j, Q j < r + T i := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [T0, T1, T2, T3, Q0, Q1, Q2] <;> omega
  set L := oddRootLogFactorial r
  have hP : ∀ {n}, n < r → absSineFactorial r n = exp (L n) := fun {n} hn =>
    absSineFactorial_eq_exp hr hr3 hn
  have tri : ∀ x y w u, x < r → y < r → w < r → u < r →
      √(absSineFactorial r x * absSineFactorial r y * absSineFactorial r w / absSineFactorial r u) =
        exp ((L x + L y + L w - L u) / 2) := fun x y w u hx hy hw hu => by
    rw [hP hx, hP hy, hP hw, hP hu, ← exp_add, ← exp_add, ← exp_sub, ← exp_half]
  have lt : ∀ i j, Q j - T i < r := fun i j => by have := hQT i j; have := hT i; omega
  have lt' : ∀ i, T i + 1 < r := fun i => by have := hT i; omega
  have hD : sineTriangle r (a 0) (a 1) (a 2) * sineTriangle r (a 0) (a 4) (a 5) *
      sineTriangle r (a 1) (a 3) (a 5) * sineTriangle r (a 2) (a 3) (a 4) =
      exp ((∑ i, ∑ j, L (Q j - T i)) / 2 - (∑ i, L (T i + 1)) / 2) := by
    simp only [sineTriangle]
    obtain ⟨⟨A1, A2, A3⟩, ⟨B1, B2, B3⟩, ⟨C1, C2, C3⟩, D1, D2, D3⟩ :=
      racahQuadSum_sub_racahFaceSum g0 e0 g2 e2 g1 e1 g3 e3
    simp only [← T0, ← T1, ← T2, ← T3, ← Q0, ← Q1, ← Q2] at A1 A2 A3 B1 B2 B3 C1 C2 C3 D1 D2 D3
    rw [A1, A2, A3, ← T0, B1, B2, B3, ← T1, C1, C2, C3, ← T2, D1, D2, D3, ← T3,
      tri (Q 0 - T 3) (Q 2 - T 1) (Q 1 - T 2) (T 0 + 1) (lt 3 0) (lt 1 2) (lt 2 1) (lt' 0),
      tri (Q 0 - T 2) (Q 2 - T 0) (Q 1 - T 3) (T 1 + 1) (lt 2 0) (lt 0 2) (lt 3 1) (lt' 1),
      tri (Q 0 - T 1) (Q 1 - T 0) (Q 2 - T 3) (T 2 + 1) (lt 1 0) (lt 0 1) (lt 3 2) (lt' 2),
      tri (Q 1 - T 1) (Q 0 - T 0) (Q 2 - T 2) (T 3 + 1) (lt 1 1) (lt 0 0) (lt 2 2) (lt' 3),
      ← exp_add, ← exp_add, ← exp_add,
      Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [Fin.sum_univ_three]
    congr 1
    ring
  rw [hD]
  simp only [racahSum, ← hTdef, ← hQdef]
  set E := r / (2 * π) * (8 * Hyperbolic.lobachevsky (π / 4)) + 515 * log r
  set D := exp ((∑ i, ∑ j, L (Q j - T i)) / 2 - (∑ i, L (T i + 1)) / 2) with hDdef
  set I := Finset.Icc (max (max (T 0) (T 1)) (max (T 2) (T 3))) (min (Q 0) (min (Q 1) (Q 2)))
    with hI
  have hterm : ∀ z ∈ I, D * ‖(-1 : ℂ) ^ z * fact (z + 1) /
      ((∏ i, fact (z - T i)) * ∏ j, fact (Q j - z))‖ ≤ if z + 1 < r then exp E else 0 := by
    intro z hzI
    simp only [hI, Finset.mem_Icc, max_le_iff, le_min_iff] at hzI
    have hTz : ∀ i, T i ≤ z := fun i => by fin_cases i <;> simp <;> omega
    have hzQ : ∀ j, z ≤ Q j := fun j => by fin_cases j <;> simp <;> omega
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_prod, norm_prod]
    simp only [hfact]
    split_ifs with hz
    · rw [hP hz, prod_congr rfl fun i _ => hP (show z - T i < r by omega),
        prod_congr rfl fun j _ => hP (show Q j - z < r by
          have := lt 0 j; have := hTz 0; omega),
        ← exp_sum, ← exp_sum, ← exp_add, ← exp_sub, hDdef, ← exp_add]
      refine exp_le_exp.2 ?_
      have h := sixJExponent_le hr hr3 hTz hzQ hz hsum hT hQT
      unfold sixJExponent at h
      linarith
    · rw [absSineFactorial_eq_zero (by omega) (show r ≤ z + 1 by omega)]
      simp
  calc D * ‖∑ z ∈ I, (-1 : ℂ) ^ z * fact (z + 1) /
        ((∏ i, fact (z - T i)) * ∏ j, fact (Q j - z))‖
      ≤ ∑ z ∈ I, D * ‖(-1 : ℂ) ^ z * fact (z + 1) /
          ((∏ i, fact (z - T i)) * ∏ j, fact (Q j - z))‖ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (exp_pos _).le
    _ ≤ ∑ z ∈ I, if z + 1 < r then exp E else 0 := sum_le_sum hterm
    _ = (I.filter fun z => z + 1 < r).card * exp E := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ r * exp E := by
        refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (exp_pos _).le
        refine le_trans (card_le_card fun z hz => ?_) (card_range r).le
        exact mem_range.2 (by have := (Finset.mem_filter.1 hz).2; omega)

/-- For an admissible 6-tuple at odd level both magnitudes are at most
`exp ((r/2π) v₈ + 517 log r)`. -/
theorem magnitudes_le {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) {a : Fin 6 → ℕ}
    (ha : TuraevViro.HalfInteger.IsAdmissibleSixTuple r
      (a 0 / 2) (a 1 / 2) (a 2 / 2) (a 3 / 2) (a 4 / 2) (a 5 / 2)) :
    sixJMagnitude r a / (2 * sin (2 * π / r)) ≤
        exp (r / (2 * π) * (8 * Hyperbolic.lobachevsky (π / 4)) + 517 * log r) ∧
      sixJMagnitude r a ≤
        exp (r / (2 * π) * (8 * Hyperbolic.lobachevsky (π / 4)) + 517 * log r) := by
  obtain ⟨h012, h135, h045, h234⟩ := id ha
  obtain ⟨-, ⟨p0, p0', p0''⟩, e0, -⟩ := admissibleTriple_half h012
  obtain ⟨-, ⟨p1, p1', p1''⟩, e1, -⟩ := admissibleTriple_half h135
  obtain ⟨-, ⟨p2, p2', p2''⟩, e2, -⟩ := admissibleTriple_half h045
  obtain ⟨-, ⟨p3, p3', p3''⟩, e3, -⟩ := admissibleTriple_half h234
  set A := r / (2 * π) * (8 * Hyperbolic.lobachevsky (π / 4))
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr3
  have e515 : ∀ k : ℕ, (r : ℝ) ^ k * exp (A + 515 * log r) = exp (A + (515 + k) * log r) :=
    fun k => by
      rw [← exp_log (show (0 : ℝ) < (r : ℝ) ^ k by positivity), ← exp_add, log_pow]
      congr 1
      ring
  have hlog : 0 ≤ log (r : ℝ) := log_natCast_nonneg r
  have hζ := turaevViroZeta_pos_of_three_le r hr3
  have hζ2 : turaevViroZeta r ≤ 2 := by
    unfold turaevViroZeta; linarith [sin_le_one (2 * π / r)]
  have h := faces_mul_norm_racahSum_le hr hr3 ha _ (norm_curlyFactorial_eq_absSineFactorial r)
  rw [sixJMagnitude, triangleMagnitude_eq, triangleMagnitude_eq, triangleMagnitude_eq,
    triangleMagnitude_eq]
  constructor
  · rw [show 2 * sin (2 * π / r) = turaevViroZeta r from rfl, mul_div_assoc,
      mul_div_cancel₀ _ hζ.ne']
    refine h.trans ?_
    have h1 := e515 1
    rw [pow_one] at h1
    rw [h1]
    exact exp_le_exp.2 (by push_cast; linarith)
  · refine (mul_le_mul (show turaevViroZeta r ≤ r by linarith) h ?_ (by positivity)).trans ?_
    · unfold sineTriangle
      positivity
    · rw [← mul_assoc, ← pow_two, e515]
      exact exp_le_exp.2 (by push_cast; linarith)

/-- `(c log x) ≤ c A` in the extended reals for `x ≤ exp A`, with `log 0 = -∞`. -/
theorem ereal_mul_log_ofReal_le {c x A : ℝ} (hc : 0 ≤ c) (h : x ≤ exp A) :
    (c : EReal) * ENNReal.log (ENNReal.ofReal x) ≤ ((c * A : ℝ) : EReal) := by
  rw [EReal.coe_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by exact_mod_cast hc)
  refine (ENNReal.log_monotone (ENNReal.ofReal_le_ofReal h)).trans ?_
  rw [ENNReal.log_ofReal_of_pos (exp_pos A), log_exp]

/-- **The upper bound `v₈` on the growth of quantum `6j`-symbols.**

Route: follows Belletti, Detcherry, Kalfagianni and Yang with their estimate of `log |{n}!|`
(`VolumeConjecture.abs_oddRootLogFactorial_add_le`).  Instead of their reduction by the symmetry
of the symbol, their three technical lemmas and the volume formula of Murakami and Yano, the
maximum of the exponent is found by splitting it into two pairs of four-angle blocks, each
bounded by concavity (`Hyperbolic.sum_lobachevsky_sub_half_sum_le`).  The value of `v₈` is
`UpperHalfSpace.volRegularIdealOctahedron_eq`. -/
theorem sixJMagnitude_growth_le_proved :
    volRegularIdealOctahedron = 8 * Hyperbolic.lobachevsky (π / 4) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (a : Fin 6 → ℕ), 3 ≤ r → Odd r →
      TuraevViro.HalfInteger.IsAdmissibleSixTuple r
        (a 0 / 2) (a 1 / 2) (a 2 / 2) (a 3 / 2) (a 4 / 2) (a 5 / 2) →
      ((2 * π / r : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (sixJMagnitude r a / (2 * sin (2 * π / r)))) ≤
          ((volRegularIdealOctahedron + C * (log r / r) : ℝ) : EReal) ∧
        ((2 * π / r : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (sixJMagnitude r a)) ≤
          ((volRegularIdealOctahedron + C * (log r / r) : ℝ) : EReal)) ∧
    ∀ a : ℕ → Fin 6 → ℕ,
      (∀ r, 3 ≤ r → Odd r → TuraevViro.HalfInteger.IsAdmissibleSixTuple r
        (a r 0 / 2) (a r 1 / 2) (a r 2 / 2) (a r 3 / 2) (a r 4 / 2) (a r 5 / 2)) →
      limsup (fun r : ℕ => ((2 * π / r : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (sixJMagnitude r (a r) / (2 * sin (2 * π / r)))))
        (atTop ⊓ 𝓟 {r | Odd r}) ≤
        (volRegularIdealOctahedron : EReal) := by
  have hv := volRegularIdealOctahedron_eq
  have key : ∀ (r : ℕ), 3 ≤ r →
      2 * π / r * (r / (2 * π) * (8 * Hyperbolic.lobachevsky (π / 4)) + 517 * log r) =
        volRegularIdealOctahedron + 2 * π * 517 * (log r / r) := fun r hr3 => by
    rw [hv]
    have : (r : ℝ) ≠ 0 := by positivity
    field_simp
  have bound : ∀ (r : ℕ) (a : Fin 6 → ℕ), 3 ≤ r → Odd r →
      TuraevViro.HalfInteger.IsAdmissibleSixTuple r
        (a 0 / 2) (a 1 / 2) (a 2 / 2) (a 3 / 2) (a 4 / 2) (a 5 / 2) →
      ((2 * π / r : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (sixJMagnitude r a / (2 * sin (2 * π / r)))) ≤
          ((volRegularIdealOctahedron + 2 * π * 517 * (log r / r) : ℝ) : EReal) ∧
        ((2 * π / r : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (sixJMagnitude r a)) ≤
          ((volRegularIdealOctahedron + 2 * π * 517 * (log r / r) : ℝ) : EReal) := by
    intro r a hr3 hr ha
    obtain ⟨h1, h2⟩ := magnitudes_le hr hr3 ha
    rw [← key r hr3]
    exact ⟨ereal_mul_log_ofReal_le (by positivity) h1, ereal_mul_log_ofReal_le (by positivity) h2⟩
  refine ⟨hv, ⟨2 * π * 517, by positivity, bound⟩, fun a ha => ?_⟩
  refine EReal.le_of_forall_lt_iff_le.1 fun v hv' => ?_
  have hlim : Tendsto (fun r : ℕ => 2 * π * 517 * (log r / r)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun r : ℕ => log r / (r : ℝ)) atTop (𝓝 0) :=
      ((tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop).congr fun r => by simp
    simpa using h2.const_mul (2 * π * 517)
  have hlt : 0 < v - volRegularIdealOctahedron := by
    have := EReal.coe_lt_coe_iff.1 hv'
    linarith
  refine limsup_le_of_le ?_ ?_
  · exact isCobounded_le_of_bot
  rw [eventually_inf_principal]
  filter_upwards [eventually_ge_atTop 3, (tendsto_order.1 hlim).2 _ hlt] with r hr3 hr' hodd
  exact ((bound r (a r) hr3 hodd (ha r hr3 hodd)).1).trans (EReal.coe_le_coe_iff.2 (by linarith))

end QuantumGroup

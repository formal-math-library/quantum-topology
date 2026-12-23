/-
Tests for the size of quantum 6j-symbols at roots of unity.
-/
import Canon.RepresentationTheory.QuantumGroup.SixJ.Asymptotic
import Canon.Lemmas.FurtherTheory.RacahFunction
import Canon.Lemmas.QuantumGroup.SixJ.LeadingCoefficient
import Canon.Lemmas.QuantumGroup.SixJ.RootOfUnity
import Canon.Lemmas.QuantumGroup.SixJ.SquareRational
import Canon.Lemmas.QuantumGroup.SixJ.TriangleAtRoot
import Canon.RepresentationTheory.QuantumGroup.SixJ.Racah.Sanity
import Canon.TuraevViro.HalfIntegerAdmissible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Tests of the size of quantum 6j-symbols

* admissible and inadmissible 6-tuples of half-integers; at a level `r` the admissible 6-tuples
  are those whose four sums are at most `r - 2`;
* values of `S(b)`, of `|ev_n|` at `n = 2` and `n = 4`, where at `n = 2` the lowest coefficient in
  `q` is neither the value nor the one in `q^{1/2}`, and the symbol with all colours `0`;
* the symmetries of the tetrahedron, the classical values `{1 1 1; 1 1 1} = 1/6` and
  `{1/2 1 3/2; 3/2 1 1/2} = √10/12`, and the symbol with a colour `0`;
* the default `0` of the symbol is taken exactly where its formula has no value, and does not
  matter to `|ev_n|`;
* the square of the symbol is rational, and every meromorphic square root of it has the same
  `|ev_n|`;
* `‖turaevViroSixJSymbol‖` is `sixJMagnitude`, and values of the latter.
-/

noncomputable section

open Real Finset Filter Topology

namespace QuantumGroup.SixJAsymptoticSanity

/-! ### Admissible 6-tuples -/

theorem admissible_one : IsAdmissibleSpinTuple fun _ => 1 :=
  ⟨⟨⟨2, 2, 2, by norm_num⟩, by norm_num, by norm_num, by norm_num, 3, by norm_num⟩,
    ⟨⟨2, 2, 2, by norm_num⟩, by norm_num, by norm_num, by norm_num, 3, by norm_num⟩,
    ⟨⟨2, 2, 2, by norm_num⟩, by norm_num, by norm_num, by norm_num, 3, by norm_num⟩,
    ⟨⟨2, 2, 2, by norm_num⟩, by norm_num, by norm_num, by norm_num, 3, by norm_num⟩⟩

/-- The four triads are `012`, `045`, `315`, `342`: here `015` has the sum `3/2`. -/
theorem admissible_asymmetric : IsAdmissibleSpinTuple ![1 / 2, 1 / 2, 1, 0, 1, 1 / 2] := by
  refine ⟨⟨⟨1, 1, 2, ?_⟩, ?_, ?_, ?_, 2, ?_⟩, ⟨⟨1, 2, 1, ?_⟩, ?_, ?_, ?_, 2, ?_⟩,
    ⟨⟨0, 1, 1, ?_⟩, ?_, ?_, ?_, 1, ?_⟩, ⟨⟨0, 2, 2, ?_⟩, ?_, ?_, ?_, 2, ?_⟩⟩ <;>
    simp <;> norm_num

theorem admissibleTriple_of_eq {a b c : ℚ} (n₀ n₁ n₂ n : ℕ) (h₀ : a = n₀ / 2) (h₁ : b = n₁ / 2)
    (h₂ : c = n₂ / 2) (h : n₀ + n₁ + n₂ = 2 * n) (h3 : n₂ ≤ n₀ + n₁) (h4 : n₁ ≤ n₀ + n₂)
    (h5 : n₀ ≤ n₁ + n₂) : IsAdmissibleSpinTriple a b c := by
  subst h₀ h₁ h₂
  have e : (n₀ : ℚ) + n₁ + n₂ = 2 * n := by exact_mod_cast h
  have e3 : (n₂ : ℚ) ≤ n₀ + n₁ := by exact_mod_cast h3
  have e4 : (n₁ : ℚ) ≤ n₀ + n₂ := by exact_mod_cast h4
  have e5 : (n₀ : ℚ) ≤ n₁ + n₂ := by exact_mod_cast h5
  exact ⟨⟨n₀, n₁, n₂, by ring, by ring, by ring⟩, by linarith, by linarith, by linarith, n,
    by linarith⟩

theorem admissible_zero : IsAdmissibleSpinTuple 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact admissibleTriple_of_eq 0 0 0 0 (by simp) (by simp) (by simp)
    rfl le_rfl le_rfl le_rfl

theorem admissible_half : IsAdmissibleSpinTuple ![1 / 2, 1 / 2, 0, 1 / 2, 1 / 2, 0] :=
  ⟨admissibleTriple_of_eq 1 1 0 1 (by simp) (by simp) (by simp) rfl (by decide) (by decide)
      (by decide),
    admissibleTriple_of_eq 1 1 0 1 (by simp) (by simp) (by simp) rfl (by decide) (by decide)
      (by decide),
    admissibleTriple_of_eq 1 1 0 1 (by simp) (by simp) (by simp) rfl (by decide) (by decide)
      (by decide),
    admissibleTriple_of_eq 1 1 0 1 (by simp) (by simp) (by simp) rfl (by decide) (by decide)
      (by decide)⟩

theorem admissible_integral : IsAdmissibleSpinTuple ![1, 1, 0, 1, 1, 0] :=
  ⟨admissibleTriple_of_eq 2 2 0 2 (by simp) (by simp) (by simp) rfl (by decide) (by decide)
      (by decide),
    admissibleTriple_of_eq 2 2 0 2 (by simp) (by simp) (by simp) rfl (by decide) (by decide)
      (by decide),
    admissibleTriple_of_eq 2 2 0 2 (by simp) (by simp) (by simp) rfl (by decide) (by decide)
      (by decide),
    admissibleTriple_of_eq 2 2 0 2 (by simp) (by simp) (by simp) rfl (by decide) (by decide)
      (by decide)⟩

theorem admissible_asymmetric_first : IsAdmissibleSpinTuple ![0, 1 / 2, 1 / 2, 1 / 2, 1, 1] :=
  ⟨admissibleTriple_of_eq 0 1 1 1 (by simp) (by simp) (by simp) rfl (by decide) (by decide)
      (by decide),
    admissibleTriple_of_eq 0 2 2 2 (by simp) (by simp) (by simp) rfl (by decide) (by decide)
      (by decide),
    admissibleTriple_of_eq 1 1 2 2 (by simp) (by simp) (by simp) rfl (by decide) (by decide)
      (by decide),
    admissibleTriple_of_eq 1 2 1 2 (by simp) (by simp) (by simp) rfl (by decide) (by decide)
      (by decide)⟩

theorem not_admissible_odd : ¬IsAdmissibleSpinTuple ![1 / 2, 0, 0, 1 / 2, 0, 0] := by
  rintro ⟨⟨-, -, -, h, -⟩, -⟩
  simp at h
  linarith

theorem not_admissible_triangle : ¬IsAdmissibleSpinTuple ![2, 0, 0, 0, 0, 0] := by
  rintro ⟨⟨-, -, -, h, -⟩, -⟩
  simp at h
  linarith

theorem not_admissible_parity :
    ¬IsAdmissibleSpinTuple ![1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2] := by
  rintro ⟨⟨-, -, -, -, n, h⟩, -⟩
  have h2 : (2 * n : ℚ) = 3 := by simp at h ⊢; linarith
  have : 2 * n = 3 := by exact_mod_cast h2
  omega

/-- Each triad is needed: in each tuple only the triad named fails. -/
theorem not_admissible_012 : ¬IsAdmissibleSpinTuple ![1, 2, 0, 1, 1, 1] := by
  rintro ⟨⟨-, -, h, -⟩, -⟩
  simp at h

theorem not_admissible_045 : ¬IsAdmissibleSpinTuple ![1, 1, 1, 1, 2, 0] := by
  rintro ⟨-, ⟨-, -, h, -⟩, -⟩
  simp at h

theorem not_admissible_315 : ¬IsAdmissibleSpinTuple ![1, 2, 1, 1, 1, 0] := by
  rintro ⟨-, -, ⟨-, -, h, -⟩, -⟩
  simp at h

theorem not_admissible_342 : ¬IsAdmissibleSpinTuple ![1, 1, 0, 1, 2, 1] := by
  rintro ⟨-, -, -, -, -, h, -⟩
  simp at h

theorem admissibleTriple_level (r : ℕ) (i j k : ℚ) :
    TuraevViro.HalfInteger.IsAdmissibleTriple r i j k ↔
      IsAdmissibleSpinTriple i j k ∧ i + j + k ≤ r - 2 := by
  constructor
  · rintro ⟨⟨a, b, c, -, rfl, rfl, rfl⟩, ⟨h1, h2, h3⟩, ⟨s, hs⟩, hr⟩
    refine ⟨⟨⟨a, b, c, by ring, by ring, by ring⟩, h1, by linarith, h2, s.toNat, ?_⟩, hr⟩
    rw [hs]
    have : (0 : ℚ) ≤ s := by rw [← hs]; positivity
    exact_mod_cast (Int.toNat_of_nonneg (by exact_mod_cast this)).symm
  · rintro ⟨⟨⟨a, b, c, ha, hb, hc⟩, h1, h2, h3, n, hn⟩, hr⟩
    refine ⟨⟨a, b, c, ⟨?_, ?_, ?_⟩, by linarith, by linarith, by linarith⟩,
      ⟨h1, h3, by linarith⟩, ⟨n, by exact_mod_cast hn⟩, hr⟩
    all_goals
      have : (0 : ℚ) ≤ i ∧ (0 : ℚ) ≤ j ∧ (0 : ℚ) ≤ k := by
        refine ⟨?_, ?_, ?_⟩ <;> linarith
      first
        | (have : ((a + 2 : ℕ) : ℚ) ≤ r := by push_cast; linarith
           exact_mod_cast this)
        | (have : ((b + 2 : ℕ) : ℚ) ≤ r := by push_cast; linarith
           exact_mod_cast this)
        | (have : ((c + 2 : ℕ) : ℚ) ≤ r := by push_cast; linarith
           exact_mod_cast this)

/-- The level-free notion and the one at a level `r`. -/
theorem admissibleSixTuple_level (r : ℕ) (i j k l m n : ℚ) :
    TuraevViro.HalfInteger.IsAdmissibleSixTuple r i j k l m n ↔
      IsAdmissibleSpinTuple ![i, j, k, l, m, n] ∧ i + j + k ≤ r - 2 ∧ i + m + n ≤ r - 2 ∧
        l + j + n ≤ r - 2 ∧ l + m + k ≤ r - 2 := by
  have s1 : IsAdmissibleSpinTriple j l n ↔ IsAdmissibleSpinTriple l j n :=
    ⟨fun ⟨⟨a, b, c, ha, hb, hc⟩, h1, h2, h3, x, hx⟩ =>
      ⟨⟨b, a, c, hb, ha, hc⟩, by linarith, by linarith, by linarith, x, by linarith⟩,
    fun ⟨⟨a, b, c, ha, hb, hc⟩, h1, h2, h3, x, hx⟩ =>
      ⟨⟨b, a, c, hb, ha, hc⟩, by linarith, by linarith, by linarith, x, by linarith⟩⟩
  have s2 : IsAdmissibleSpinTriple k l m ↔ IsAdmissibleSpinTriple l m k :=
    ⟨fun ⟨⟨a, b, c, ha, hb, hc⟩, h1, h2, h3, x, hx⟩ =>
      ⟨⟨b, c, a, hb, hc, ha⟩, by linarith, by linarith, by linarith, x, by linarith⟩,
    fun ⟨⟨a, b, c, ha, hb, hc⟩, h1, h2, h3, x, hx⟩ =>
      ⟨⟨c, a, b, hc, ha, hb⟩, by linarith, by linarith, by linarith, x, by linarith⟩⟩
  simp only [TuraevViro.HalfInteger.IsAdmissibleSixTuple, admissibleTriple_level,
    IsAdmissibleSpinTuple, Matrix.cons_val, s1, s2, add_comm j l, add_assoc k l m,
    add_comm k (l + m)]
  tauto

/-! ### The lowest coefficients -/

/-- The quantum integer `[2] = t + t⁻¹`. -/
def twoInt (t : ℂ) : ℂ := t + t⁻¹

/-- The lowest coefficient in `q` at `q_n` of a function of `q^{1/2}`, in absolute value. -/
def coeffAbs (n : ℕ) (f : ℂ → ℂ) : ℝ :=
  ‖meromorphicTrailingCoeffAt (fun q => f (sqrtNearRoot n q))
    (Complex.exp (2 * π * Complex.I / n))‖

theorem racahSumFunction_zero {t : ℂ} (ht : t ≠ 0) : racahSumFunction 0 t = 1 := by
  simp [racahSumFunction, ht, racahSum, racahFaceSum, racahQuadSum, balancedFactorial,
    balancedInt, Fin.prod_univ_three]

theorem racahSumFunction_half {t : ℂ} (ht : t ≠ 0) :
    racahSumFunction ![1 / 2, 1 / 2, 0, 1 / 2, 1 / 2, 0] t = -twoInt t := by
  simp [racahSumFunction, ht, racahSum, racahFaceSum, racahQuadSum, Fin.prod_univ_four,
    Fin.prod_univ_three, balancedFactorial, balancedInt, prod_range_succ, sum_range_succ,
    Units.val_zpow_eq_zpow_val, twoInt]

theorem racahSumFunction_asymmetric {t : ℂ} (ht : t ≠ 0) :
    racahSumFunction ![1 / 2, 1 / 2, 1, 0, 1, 1 / 2] t = twoInt t * (t ^ 2 + 1 + (t ^ 2)⁻¹) := by
  simp [racahSumFunction, ht, racahSum, racahFaceSum, racahQuadSum, Fin.prod_univ_four,
    Fin.prod_univ_three, balancedFactorial, balancedInt, prod_range_succ, sum_range_succ,
    Units.val_zpow_eq_zpow_val, twoInt]

theorem triangleSqFunction_half {t : ℂ} (ht : t ≠ 0) :
    triangleSqFunction (1 / 2) (1 / 2) 0 t = (twoInt t)⁻¹ := by
  simp [triangleSqFunction, ht, spinTriangleCoefficient, balancedFactorial, balancedInt,
    prod_range_succ, Units.val_zpow_eq_zpow_val, twoInt]
  norm_num [sum_range_succ]

/-- On the admissible tuples the function is the symbol of half-integers at the parameter `t`. -/
theorem racahFunction_eq_spinSixJSymbol {b : Fin 6 → ℚ} (hb : IsAdmissibleSpinTuple b) {t : ℂ}
    (ht : t ≠ 0) : racahFunction b t =
      spinSixJSymbol (Units.mk0 t ht) (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) :=
  FurtherTheory.racahFunction_eq_spinSixJSymbol hb ht

/-- The symbol with all colours `0` is `1`. -/
theorem racahFunction_zero {t : ℂ} (ht : t ≠ 0) : racahFunction 0 t = 1 := by
  simp [racahFunction, ht, admissible_zero, spinSixJSymbol, spinTriangleCoefficient, racahSum,
    racahFaceSum, racahQuadSum, balancedFactorial, balancedInt, Fin.prod_univ_three]

/-- With two colours `0` and four `1/2` the whole symbol is `-1/[2]`: the sum alone is `-[2]`. -/
theorem racahFunction_half {t : ℂ} (ht : t ≠ 0) :
    racahFunction ![1 / 2, 1 / 2, 0, 1 / 2, 1 / 2, 0] t = -(twoInt t)⁻¹ := by
  have hT : ∀ a b c : ℚ, a = 1 / 2 → (b, c) = (1 / 2, 0) ∨ (b, c) = (0, 1 / 2) ∨
      (b, c) = (1 / 2, 0) → spinTriangleCoefficient (Units.mk0 t ht) a b c =
        ((twoInt t)⁻¹) ^ (1 / 2 : ℂ) := by
    intro a b c ha h
    subst ha
    rcases h with h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h <;>
      simp [spinTriangleCoefficient, balancedFactorial, balancedInt, prod_range_succ,
        Units.val_zpow_eq_zpow_val, twoInt] <;>
      norm_num [sum_range_succ]
  have hS : sixJSymbol (Units.mk0 t ht) 1 1 0 1 1 0 = -twoInt t := by
    simp [sixJSymbol, racahSum, racahFaceSum, racahQuadSum, Fin.prod_univ_four,
      Fin.prod_univ_three, balancedFactorial, balancedInt, prod_range_succ, sum_range_succ,
      Units.val_zpow_eq_zpow_val, twoInt]
  have e : ⌊2 * ((1 : ℚ) / 2 + 1 / 2 + 0 + 1 / 2 + 1 / 2 + 0)⌋ = ((4 : ℕ) : ℤ) := by norm_num
  rw [racahFunction_eq_spinSixJSymbol admissible_half ht, spinSixJSymbol]
  simp only [Matrix.cons_val]
  rw [hT _ _ _ rfl (by simp), e]
  norm_num
  rw [hS]
  have h4 : ((twoInt t)⁻¹ ^ (1 / 2 : ℂ)) ^ 4 = (twoInt t)⁻¹ ^ 2 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, cpow_half_sq]
  rcases eq_or_ne (twoInt t) 0 with h | h
  · simp [h]
  · linear_combination (norm := (field_simp; ring_nf)) (-twoInt t) * h4

/-- The tuple `(1/2, 1/2, 1, 0, 1, 1/2)` has the sign `(√-1)^(-7) = √-1` and at `t = 1` the symbol
`√-1/√6`, as `[2] = 2` and `[3] = 3` there. -/
theorem racahFunction_asymmetric :
    racahFunction ![1 / 2, 1 / 2, 1, 0, 1, 1 / 2] 1 = Complex.I * ((√6)⁻¹ : ℝ) := by
  have hr : ∀ x : ℝ, 0 ≤ x → (x : ℂ) ^ (1 / 2 : ℂ) = ((√x : ℝ) : ℂ) := fun x hx => by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]
    norm_num
  have h0 : spinTriangleCoefficient 1 (1 / 2) (1 / 2) 1 = ((√(1 / 6) : ℝ) : ℂ) ∧
      spinTriangleCoefficient 1 (1 / 2) 1 (1 / 2) = ((√(1 / 6) : ℝ) : ℂ) ∧
      spinTriangleCoefficient 1 0 (1 / 2) (1 / 2) = ((√(1 / 2) : ℝ) : ℂ) ∧
      spinTriangleCoefficient 1 0 1 1 = ((√(1 / 3) : ℝ) : ℂ) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [← hr _ (by norm_num)] <;>
      simp [spinTriangleCoefficient, balancedFactorial, balancedInt, prod_range_succ] <;>
      norm_num [prod_range_succ, sum_range_succ]
  have hS : sixJSymbol 1 1 1 2 0 2 1 = 6 := by
    simp [sixJSymbol, racahSum, racahFaceSum, racahQuadSum, Fin.prod_univ_four,
      Fin.prod_univ_three, balancedFactorial, balancedInt, prod_range_succ]
    norm_num
  have e : ⌊2 * ((1 : ℚ) / 2 + 1 / 2 + 1 + 0 + 1 + 1 / 2)⌋ = ((7 : ℕ) : ℤ) := by norm_num
  have hm : √(1 / 6) * √(1 / 6) * √(1 / 2) * √(1 / 3) * 6 = (√6)⁻¹ := by
    have h1 : √(1 / 2) * √(1 / 3) = (√6)⁻¹ := by
      rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_inv]
      norm_num
    rw [Real.mul_self_sqrt (by norm_num), mul_assoc (1 / 6), h1]
    ring
  rw [racahFunction_eq_spinSixJSymbol admissible_asymmetric one_ne_zero, spinSixJSymbol]
  simp only [Matrix.cons_val, e, Units.mk0_one, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, ← hm]
  norm_num [hS, zpow_neg, Complex.I_pow_eq_pow_mod, pow_succ, Complex.I_mul_I]
  ring

/-- The sign `(√-1)^(-2∑bᵢ)` of the tuple `(1/2, 1/2, 1, 0, 1, 1/2)` is `√-1`: the square of the
symbol is negative at `t = 1`, where `[2] = 2` and `[3] = 3`. -/
theorem racahFunction_sq_asymmetric :
    racahFunction ![1 / 2, 1 / 2, 1, 0, 1, 1 / 2] 1 ^ 2 = -(1 / 6) := by
  have h0 : triangleSqFunction (1 / 2) (1 / 2) 1 1 = 1 / 6 ∧
      triangleSqFunction (1 / 2) 1 (1 / 2) 1 = 1 / 6 ∧
      triangleSqFunction 0 (1 / 2) (1 / 2) 1 = 1 / 2 ∧ triangleSqFunction 0 1 1 1 = 1 / 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [triangleSqFunction, spinTriangleCoefficient, balancedFactorial, balancedInt,
        prod_range_succ] <;>
      norm_num [prod_range_succ, sum_range_succ]
  rw [racahFunction_sq admissible_asymmetric one_ne_zero, racahSumFunction_asymmetric one_ne_zero]
  simp only [Matrix.cons_val]
  rw [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]
  norm_num [twoInt, zpow_neg, Complex.I_pow_eq_pow_mod, pow_succ, Complex.I_mul_I]

/-- The branch is a square root: `(q^{1/2})² = q` for every `q`. -/
theorem sqrtNearRoot_sq (n : ℕ) (q : ℂ) : sqrtNearRoot n q ^ 2 = q := by
  have h : Complex.exp (π * Complex.I / n) ^ 2 = Complex.exp (2 * π * Complex.I / n) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [sqrtNearRoot, mul_pow, h, cpow_half_sq, mul_div_cancel₀ _ (Complex.exp_ne_zero _)]

theorem coeffAbs_congr {n : ℕ} {f g : ℂ → ℂ} (h : ∀ t : ℂ, t ≠ 0 → f t = g t) :
    coeffAbs n f = coeffAbs n g := by
  rw [coeffAbs, coeffAbs, meromorphicTrailingCoeffAt_congr_nhdsNE]
  filter_upwards [(tendsto_sqrtNearRoot n).eventually (eventually_nhdsWithin_of_eventually_nhds
    (eventually_ne_nhds (halfRoot_ne_zero n)))] with q hq using h _ hq

/-- The lowest coefficient of an analytic function that is not zero at the point. -/
theorem coeffAbs_of_analyticAt {n : ℕ} {f g : ℂ → ℂ} (h : ∀ t : ℂ, t ≠ 0 → f t = g t)
    (hg : AnalyticAt ℂ g (Complex.exp (π * Complex.I / n)))
    (h0 : g (Complex.exp (π * Complex.I / n)) ≠ 0) :
    coeffAbs n f = ‖g (Complex.exp (π * Complex.I / n))‖ := by
  have hs : sqrtNearRoot n (Complex.exp (2 * π * Complex.I / n)) =
      Complex.exp (π * Complex.I / n) := sqrtNearRoot_self n
  rw [coeffAbs_congr h, coeffAbs, AnalyticAt.meromorphicTrailingCoeffAt_of_ne_zero
    ((hs.symm ▸ hg).fun_comp (analyticAt_sqrtNearRoot n)) (by simpa [hs] using h0), hs]

theorem sixJLeadingAbs_eq_coeffAbs (n : ℕ) {b : Fin 6 → ℚ} (hb : IsAdmissibleSpinTuple b) :
    sixJLeadingAbs n b =
    coeffAbs n (racahSumFunction b) * (√(coeffAbs n (triangleSqFunction (b 0) (b 1) (b 2))) *
      √(coeffAbs n (triangleSqFunction (b 0) (b 4) (b 5))) *
      √(coeffAbs n (triangleSqFunction (b 3) (b 1) (b 5))) *
      √(coeffAbs n (triangleSqFunction (b 3) (b 4) (b 2)))) :=
  sixJLeadingAbs_eq n hb

theorem sixJLeadingAbs_zero (n : ℕ) : sixJLeadingAbs n 0 = 1 := by
  have h : ∀ t : ℂ, t ≠ 0 → triangleSqFunction 0 0 0 t = 1 := fun t ht => by
    simp [triangleSqFunction, ht, spinTriangleCoefficient, balancedFactorial, balancedInt]
  simp only [sixJLeadingAbs_eq_coeffAbs n admissible_zero, Pi.zero_apply, coeffAbs_congr h,
    coeffAbs_congr fun _ ht => racahSumFunction_zero ht]
  simp [coeffAbs, meromorphicTrailingCoeffAt_const]

theorem sixJLeadingAbs_half (n : ℕ) :
    sixJLeadingAbs n ![1 / 2, 1 / 2, 0, 1 / 2, 1 / 2, 0] =
      coeffAbs n twoInt * (coeffAbs n twoInt)⁻¹ ^ 2 := by
  have hS : coeffAbs n (fun t => -twoInt t) = coeffAbs n twoInt := by
    simp [coeffAbs, meromorphicTrailingCoeffAt_fun_neg]
  have hD : coeffAbs n (fun t => (twoInt t)⁻¹) = (coeffAbs n twoInt)⁻¹ := by
    simp [coeffAbs, meromorphicTrailingCoeffAt_fun_inv]
  have hp : 0 ≤ (coeffAbs n twoInt)⁻¹ := inv_nonneg.2 (norm_nonneg _)
  rw [sixJLeadingAbs_eq_coeffAbs n admissible_half,
    coeffAbs_congr fun _ ht => racahSumFunction_half ht, hS]
  simp only [Matrix.cons_val]
  rw [coeffAbs_congr fun _ ht => triangleSqFunction_half ht, hD,
    Real.mul_self_sqrt hp, mul_assoc _ (√_) (√_), Real.mul_self_sqrt hp, sq]

/-- The lowest coefficient of `[2]` in `t - i` has absolute value `2`. -/
theorem norm_trailingCoeff_twoInt_t : ‖meromorphicTrailingCoeffAt twoInt Complex.I‖ = 2 ∧
    meromorphicOrderAt twoInt Complex.I = 1 ∧ MeromorphicAt twoInt Complex.I := by
  have hg : AnalyticAt ℂ (fun t : ℂ => (t + Complex.I) / t) Complex.I :=
    (analyticAt_id.add analyticAt_const).div analyticAt_id Complex.I_ne_zero
  have hev : twoInt =ᶠ[𝓝[≠] Complex.I]
      fun t => (t - Complex.I) ^ (1 : ℤ) • ((t + Complex.I) / t) := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (eventually_ne_nhds Complex.I_ne_zero)] with t ht
    simp only [twoInt, zpow_one, smul_eq_mul]
    field_simp
    linear_combination Complex.I_sq
  have hm : MeromorphicAt twoInt Complex.I :=
    (analyticAt_id.add (analyticAt_id.inv Complex.I_ne_zero)).meromorphicAt
  have ho : meromorphicOrderAt twoInt Complex.I = 1 := by
    exact_mod_cast (meromorphicOrderAt_eq_int_iff hm).2 ⟨_, hg, by simp, hev⟩
  have ht : ‖meromorphicTrailingCoeffAt twoInt Complex.I‖ = 2 := by
    rw [hg.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE (by simp) hev]
    simp [← two_mul]
  exact ⟨ht, ho, hm⟩

/-- At `n = 2` the sum vanishes at `q = -1` to the first order and each `Δ²` has a pole.  The lowest
coefficient of `[2]` is `1` in `q + 1` and `2` in `t - i`: expanding in `t` would give `1/2`. -/
theorem sixJLeadingAbs_two :
    sixJLeadingAbs 2 ![1 / 2, 1 / 2, 0, 1 / 2, 1 / 2, 0] = 1 := by
  have e : halfRoot 2 = Complex.I :=
    (congrArg Complex.exp (by push_cast; ring)).trans Complex.exp_pi_div_two_mul_I
  obtain ⟨ht, ho, hm⟩ := norm_trailingCoeff_twoInt_t
  have h : coeffAbs 2 twoInt = 1 := by
    rw [coeffAbs, norm_trailingCoeff_sqrtNearRoot (e ▸ hm), e, ho, ht]
    norm_num
  rw [sixJLeadingAbs_half, h]
  norm_num

/-- At `n = 4` nothing vanishes: `|ev_4| = √2 · (1/√2)² = 1/√2`. -/
theorem sixJLeadingAbs_four :
    sixJLeadingAbs 4 ![1 / 2, 1 / 2, 0, 1 / 2, 1 / 2, 0] = 1 / √2 := by
  set z := Complex.exp (π * Complex.I / (4 : ℕ)) with hz
  have e : z + z⁻¹ = ((√2 : ℝ) : ℂ) := by
    have : Complex.cos (π / 4 : ℝ) = ((√2 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cos, Real.cos_pi_div_four]
    rw [Complex.cos] at this
    rw [hz, ← Complex.exp_neg]
    push_cast at this ⊢
    linear_combination (norm := ring_nf) 2 * this
  have h2 : (0 : ℝ) < √2 := by positivity
  have h : coeffAbs 4 twoInt = √2 := by
    have ha : AnalyticAt ℂ twoInt z :=
      analyticAt_id.add (analyticAt_id.inv (Complex.exp_ne_zero _))
    rw [coeffAbs_of_analyticAt (fun _ _ => rfl) ha
        (by rw [← hz, twoInt, e]; exact_mod_cast h2.ne'), ← hz,
      twoInt, e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2]
  rw [sixJLeadingAbs_half, h]
  field_simp

/-- At `n = 6` the tuple `(1, 1, 0, 1, 1, 0)` gives `[3] · [3]⁻² = 1/2`. -/
theorem sixJLeadingAbs_six : sixJLeadingAbs 6 ![1, 1, 0, 1, 1, 0] = 1 / 2 := by
  set z := Complex.exp (π * Complex.I / (6 : ℕ)) with hz
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have cube : z ^ 2 + (z ^ 2)⁻¹ = 1 := by
    have : Complex.cos (π / 3 : ℝ) = ((1 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cos, Real.cos_pi_div_three]
    rw [Complex.cos] at this
    rw [hz, ← Complex.exp_nat_mul, ← Complex.exp_neg]
    push_cast at this ⊢
    linear_combination (norm := ring_nf) 2 * this
  have hs : z + z⁻¹ ≠ 0 := by
    intro h
    have : z ^ 2 + (z ^ 2)⁻¹ = -2 := by
      rw [← inv_pow]
      linear_combination (z + z⁻¹) * h - 2 * mul_inv_cancel₀ hz0
    rw [cube] at this
    norm_num at this
  have hS : coeffAbs 6 (racahSumFunction ![1, 1, 0, 1, 1, 0]) = 2 := by
    rw [coeffAbs_congr
      (g := fun t => (t + t⁻¹) * (t ^ 2 + 1 + (t ^ 2)⁻¹) / (t + t⁻¹)) fun t ht => by
      simp [racahSumFunction, ht, racahSum, racahFaceSum, racahQuadSum,
        Fin.prod_univ_four, Fin.prod_univ_three, balancedFactorial, balancedInt, prod_range_succ,
        sum_range_succ, Units.val_zpow_eq_zpow_val]]
    rw [coeffAbs_of_analyticAt (fun _ _ => rfl) ?_ ?_, ← hz]
    · rw [mul_div_cancel_left₀ _ hs, show z ^ 2 + 1 + (z ^ 2)⁻¹ = 2 by linear_combination cube]
      norm_num
    · exact ((analyticAt_id.add (analyticAt_id.inv hz0)).mul
        (((analyticAt_id.pow 2).add analyticAt_const).add
          ((analyticAt_id.pow 2).inv (pow_ne_zero 2 hz0)))).div
          (analyticAt_id.add (analyticAt_id.inv hz0)) hs
    · rw [mul_div_cancel_left₀ _ hs, show z ^ 2 + 1 + (z ^ 2)⁻¹ = 2 by linear_combination cube]
      norm_num
  have hD : coeffAbs 6 (triangleSqFunction 1 1 0) = 1 / 2 := by
    rw [coeffAbs_congr
      (g := fun t => (t + t⁻¹) / ((t + t⁻¹) * (t ^ 2 + 1 + (t ^ 2)⁻¹))) fun t ht => by
      simp [triangleSqFunction, ht, spinTriangleCoefficient, balancedFactorial, balancedInt,
        prod_range_succ, Units.val_zpow_eq_zpow_val]
      norm_num [prod_range_succ, sum_range_succ]]
    have hd : (z + z⁻¹) * (z ^ 2 + 1 + (z ^ 2)⁻¹) ≠ 0 :=
      mul_ne_zero hs (by rw [show z ^ 2 + 1 + (z ^ 2)⁻¹ = 2 by linear_combination cube]; norm_num)
    rw [coeffAbs_of_analyticAt (fun _ _ => rfl) ?_ ?_, ← hz]
    · rw [div_mul_cancel_left₀ hs, show z ^ 2 + 1 + (z ^ 2)⁻¹ = 2 by linear_combination cube]
      norm_num
    · exact (analyticAt_id.add (analyticAt_id.inv hz0)).div
        ((analyticAt_id.add (analyticAt_id.inv hz0)).mul
          (((analyticAt_id.pow 2).add analyticAt_const).add
            ((analyticAt_id.pow 2).inv (pow_ne_zero 2 hz0)))) hd
    · exact div_ne_zero hs hd
  rw [sixJLeadingAbs_eq_coeffAbs 6 admissible_integral]
  simp only [Matrix.cons_val]
  rw [hS, hD, Real.mul_self_sqrt (by norm_num), mul_assoc _ (√_) (√_),
    Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- At `n = 6` one has `[2] = √3` and `[3] = 2`: the sum `[2][3]` and the squares `1/([2][3])`,
`1/[2]`, `1/[3]` of the triangle coefficients. -/
theorem coeffAbs_six_factors :
    (∀ f : ℂ → ℂ, (∀ t : ℂ, t ≠ 0 → f t = twoInt t * (t ^ 2 + 1 + (t ^ 2)⁻¹)) →
      coeffAbs 6 f = √3 * 2) ∧
    (∀ a b c : ℚ, (a, b, c) = (1 / 2, 1 / 2, 1) ∨ (a, b, c) = (1 / 2, 1, 1 / 2) →
      coeffAbs 6 (triangleSqFunction a b c) = (√3 * 2)⁻¹) ∧
    coeffAbs 6 (triangleSqFunction 0 (1 / 2) (1 / 2)) = (√3)⁻¹ ∧
    coeffAbs 6 (triangleSqFunction 0 1 1) = 2⁻¹ := by
  set z := Complex.exp (π * Complex.I / (6 : ℕ)) with hz
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have cube : z ^ 2 + (z ^ 2)⁻¹ = 1 := by
    have : Complex.cos (π / 3 : ℝ) = ((1 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cos, Real.cos_pi_div_three]
    rw [Complex.cos] at this
    rw [hz, ← Complex.exp_nat_mul, ← Complex.exp_neg]
    push_cast at this ⊢
    linear_combination (norm := ring_nf) 2 * this
  have hB : z ^ 2 + 1 + (z ^ 2)⁻¹ = 2 := by linear_combination cube
  have hB0 : (fun t : ℂ => t ^ 2 + 1 + (t ^ 2)⁻¹) z ≠ 0 := by simp only; rw [hB]; norm_num
  have hA2 : twoInt z ^ 2 = 3 := by
    have : twoInt z ^ 2 = z ^ 2 + (z ^ 2)⁻¹ + 2 := by rw [twoInt]; field_simp; ring
    rw [this, cube]; norm_num
  have hA : ‖twoInt z‖ = √3 := by
    rw [← Real.sqrt_sq (norm_nonneg (twoInt z)), ← norm_pow, hA2]; simp
  have hA0 : twoInt z ≠ 0 := fun h => by simp [h] at hA2
  have aA : AnalyticAt ℂ twoInt z := analyticAt_id.add (analyticAt_id.inv hz0)
  have aB : AnalyticAt ℂ (fun t : ℂ => t ^ 2 + 1 + (t ^ 2)⁻¹) z :=
    ((analyticAt_id.pow 2).add analyticAt_const).add
      ((analyticAt_id.pow 2).inv (pow_ne_zero 2 hz0))
  have hS : ∀ f : ℂ → ℂ, (∀ t : ℂ, t ≠ 0 → f t = twoInt t * (t ^ 2 + 1 + (t ^ 2)⁻¹)) →
      coeffAbs 6 f = √3 * 2 := fun f h => by
    rw [coeffAbs_of_analyticAt h (aA.mul aB) (mul_ne_zero hA0 hB0), ← hz, hB, norm_mul, hA]
    norm_num
  have hsame : ∀ a b c : ℚ, (a, b, c) = (1 / 2, 1 / 2, 1) ∨ (a, b, c) = (1 / 2, 1, 1 / 2) →
      coeffAbs 6 (triangleSqFunction a b c) = (√3 * 2)⁻¹ := fun a b c h => by
    rw [coeffAbs_of_analyticAt
      (g := fun t => (twoInt t * (t ^ 2 + 1 + (t ^ 2)⁻¹))⁻¹) (fun t ht => ?_)
      ((aA.mul aB).inv (mul_ne_zero hA0 hB0))
      (inv_ne_zero (mul_ne_zero hA0 hB0)), ← hz, hB, norm_inv, norm_mul,
      hA]
    · norm_num
    · rcases h with h | h <;> obtain ⟨rfl, rfl, rfl⟩ := by simpa using h
      all_goals
        simp [triangleSqFunction, ht, spinTriangleCoefficient, balancedFactorial, balancedInt,
          prod_range_succ, Units.val_zpow_eq_zpow_val, twoInt]
        norm_num [prod_range_succ, sum_range_succ]
  have hC : coeffAbs 6 (triangleSqFunction 0 (1 / 2) (1 / 2)) = (√3)⁻¹ := by
    rw [coeffAbs_of_analyticAt (g := fun t => (twoInt t)⁻¹) (fun t ht => ?_) (aA.inv hA0)
      (inv_ne_zero hA0), ← hz, norm_inv, hA]
    simp [triangleSqFunction, ht, spinTriangleCoefficient, balancedFactorial, balancedInt,
      prod_range_succ, Units.val_zpow_eq_zpow_val, twoInt]
    norm_num [prod_range_succ, sum_range_succ]
  have hD : coeffAbs 6 (triangleSqFunction 0 1 1) = 2⁻¹ := by
    rw [coeffAbs_of_analyticAt
      (g := fun t => twoInt t / (twoInt t * (t ^ 2 + 1 + (t ^ 2)⁻¹))) (fun t ht => ?_)
      (aA.div (aA.mul aB) (mul_ne_zero hA0 hB0))
      (div_ne_zero hA0 (mul_ne_zero hA0 hB0)), ← hz, hB,
      div_mul_cancel_left₀ hA0]
    · simp
    · simp [triangleSqFunction, ht, spinTriangleCoefficient, balancedFactorial, balancedInt,
        prod_range_succ, Units.val_zpow_eq_zpow_val, twoInt]
      norm_num [prod_range_succ, sum_range_succ]
  exact ⟨hS, hsame, hC, hD⟩

theorem racahSumFunction_asymmetric_first {t : ℂ} (ht : t ≠ 0) :
    racahSumFunction ![0, 1 / 2, 1 / 2, 1 / 2, 1, 1] t = twoInt t * (t ^ 2 + 1 + (t ^ 2)⁻¹) := by
  simp [racahSumFunction, ht, racahSum, racahFaceSum, racahQuadSum, Fin.prod_univ_four,
    Fin.prod_univ_three, balancedFactorial, balancedInt, prod_range_succ, sum_range_succ,
    Units.val_zpow_eq_zpow_val, twoInt]

/-- Four different triads: at `n = 6` the tuple `(1/2, 1/2, 1, 0, 1, 1/2)` has the sum `[2][3]` and
the squares `1/([2][3])`, `1/([2][3])`, `1/[2]`, `1/[3]`, in this order, with `[2] = √3`,
`[3] = 2`. -/
theorem sixJLeadingAbs_asymmetric :
    sixJLeadingAbs 6 ![1 / 2, 1 / 2, 1, 0, 1, 1 / 2] = (√(2 * √3))⁻¹ := by
  obtain ⟨hS, hsame, hC, hD⟩ := coeffAbs_six_factors
  rw [sixJLeadingAbs_eq_coeffAbs 6 admissible_asymmetric]
  simp only [Matrix.cons_val]
  rw [hS _ fun _ ht => racahSumFunction_asymmetric ht, hsame _ _ _ (Or.inl rfl),
    hsame _ _ _ (Or.inr rfl), hC, hD]
  simp only [Real.sqrt_inv]
  rw [mul_comm 2 √3, Real.sqrt_mul (Real.sqrt_nonneg 3)]
  have h1 : √(√3) ^ 2 = √3 := Real.sq_sqrt (Real.sqrt_nonneg 3)
  have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1' : (0 : ℝ) < √(√3) := by positivity
  have h2' : (0 : ℝ) < √2 := by positivity
  field_simp
  rw [show (√(√3) : ℝ) ^ 2 = √3 from h1, h2]

/-- The tuple `(0, 1/2, 1/2, 1/2, 1, 1)` has the same value, with the squares `1/[2]`, `1/[3]`,
`1/([2][3])`, `1/([2][3])` in this order: the first two triads differ. -/
theorem sixJLeadingAbs_asymmetric_first :
    sixJLeadingAbs 6 ![0, 1 / 2, 1 / 2, 1 / 2, 1, 1] = (√(2 * √3))⁻¹ := by
  obtain ⟨hS, hsame, hC, hD⟩ := coeffAbs_six_factors
  rw [sixJLeadingAbs_eq_coeffAbs 6 admissible_asymmetric_first]
  simp only [Matrix.cons_val]
  rw [hS _ fun _ ht => racahSumFunction_asymmetric_first ht, hC, hD, hsame _ _ _ (Or.inl rfl),
    hsame _ _ _ (Or.inr rfl)]
  simp only [Real.sqrt_inv]
  rw [mul_comm 2 √3, Real.sqrt_mul (Real.sqrt_nonneg 3)]
  have h1 : √(√3) ^ 2 = √3 := Real.sq_sqrt (Real.sqrt_nonneg 3)
  have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1' : (0 : ℝ) < √(√3) := by positivity
  have h2' : (0 : ℝ) < √2 := by positivity
  field_simp
  rw [show (√(√3) : ℝ) ^ 2 = √3 from h1, h2]

/-! ### The function of the parameter -/

/-- Off the admissible tuples the symbol is `0`. -/
theorem racahFunction_not_admissible {b : Fin 6 → ℚ} (hb : ¬IsAdmissibleSpinTuple b) (t : ℂ) :
    racahFunction b t = 0 := by
  simp [racahFunction, hb]

/-- The square of the symbol is a rational function of `t = q^{1/2}`. -/
theorem racahFunction_sq_rational (b : Fin 6 → ℚ) :
    ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧
      ∀ᶠ t in cofinite, racahFunction b t ^ 2 = P.eval t / Q.eval t :=
  exists_rational_racahFunction_sq b

/-- The choice of square roots is harmless: every function meromorphic at `q_n` whose square is
that of the symbol has the lowest coefficient of absolute value `|ev_n|`. -/
theorem norm_trailingCoeff_squareRoot (n : ℕ) (b : Fin 6 → ℚ) {φ : ℂ → ℂ}
    (hφ : MeromorphicAt φ (Complex.exp (2 * π * Complex.I / n)))
    (h : ∀ᶠ q in 𝓝[≠] Complex.exp (2 * π * Complex.I / n),
      φ q ^ 2 = racahFunction b (sqrtNearRoot n q) ^ 2) :
    ‖meromorphicTrailingCoeffAt φ (Complex.exp (2 * π * Complex.I / n))‖ = sixJLeadingAbs n b := by
  rw [sixJLeadingAbs, ← meromorphicTrailingCoeffAt_congr_nhdsNE h,
    hφ.meromorphicTrailingCoeffAt_fun_pow, norm_pow, Real.sqrt_sq (norm_nonneg _)]

/-! ### Symmetries and values of the symbol -/

/-- The order of the colours in a triple is immaterial. -/
theorem isAdmissibleSpinTriple_swap {a b c : ℚ} :
    IsAdmissibleSpinTriple a b c ↔ IsAdmissibleSpinTriple b a c :=
  ⟨fun ⟨⟨k, l, m, hk, hl, hm⟩, h1, h2, h3, x, hx⟩ =>
    ⟨⟨l, k, m, hl, hk, hm⟩, by linarith, by linarith, by linarith, x, by linarith⟩,
  fun ⟨⟨k, l, m, hk, hl, hm⟩, h1, h2, h3, x, hx⟩ =>
    ⟨⟨l, k, m, hl, hk, hm⟩, by linarith, by linarith, by linarith, x, by linarith⟩⟩

theorem isAdmissibleSpinTriple_rotate {a b c : ℚ} :
    IsAdmissibleSpinTriple a b c ↔ IsAdmissibleSpinTriple b c a :=
  ⟨fun ⟨⟨k, l, m, hk, hl, hm⟩, h1, h2, h3, x, hx⟩ =>
    ⟨⟨l, m, k, hl, hm, hk⟩, by linarith, by linarith, by linarith, x, by linarith⟩,
  fun ⟨⟨k, l, m, hk, hl, hm⟩, h1, h2, h3, x, hx⟩ =>
    ⟨⟨m, k, l, hm, hk, hl⟩, by linarith, by linarith, by linarith, x, by linarith⟩⟩

/-- A symmetry of the symbol of half-integers that respects admissibility is one of the function. -/
theorem racahFunction_congr {b c : Fin 6 → ℚ}
    (hbc : IsAdmissibleSpinTuple b ↔ IsAdmissibleSpinTuple c)
    (h : ∀ v : ℂˣ, spinSixJSymbol v (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) =
      spinSixJSymbol v (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)) (t : ℂ) :
    racahFunction b t = racahFunction c t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [racahFunction]
  · by_cases hb : IsAdmissibleSpinTuple b
    · rw [racahFunction_eq_spinSixJSymbol hb ht, racahFunction_eq_spinSixJSymbol (hbc.1 hb) ht, h]
    · rw [racahFunction, racahFunction, dif_neg fun x => hb x.2, dif_neg fun x => hb (hbc.2 x.2)]

/-- The symbol does not change when its first two columns are exchanged. -/
theorem racahFunction_swap (b : Fin 6 → ℚ) (t : ℂ) :
    racahFunction ![b 1, b 0, b 2, b 4, b 3, b 5] t = racahFunction b t := by
  refine racahFunction_congr ?_ (fun v => by
    simpa only [Matrix.cons_val] using
      (SixJSymbolSanity.spinSixJSymbol_swap v (b 0) (b 1) (b 2) (b 3) (b 4) (b 5)).symm) t
  simp only [IsAdmissibleSpinTuple, Matrix.cons_val]
  rw [isAdmissibleSpinTriple_swap, isAdmissibleSpinTriple_swap (a := b 1) (b := b 3),
    isAdmissibleSpinTriple_swap (a := b 4) (b := b 0),
    isAdmissibleSpinTriple_swap (a := b 4) (b := b 3)]
  tauto

/-- The symbol does not change when its columns are permuted cyclically. -/
theorem racahFunction_rotate (b : Fin 6 → ℚ) (t : ℂ) :
    racahFunction ![b 1, b 2, b 0, b 4, b 5, b 3] t = racahFunction b t := by
  refine racahFunction_congr ?_ (fun v => by
    simpa only [Matrix.cons_val] using
      (SixJSymbolSanity.spinSixJSymbol_rotate v (b 0) (b 1) (b 2) (b 3) (b 4) (b 5)).symm) t
  simp only [IsAdmissibleSpinTuple, Matrix.cons_val]
  rw [isAdmissibleSpinTriple_rotate (a := b 0) (b := b 1),
    isAdmissibleSpinTriple_rotate (a := b 0), isAdmissibleSpinTriple_rotate (a := b 3) (b := b 1),
    isAdmissibleSpinTriple_rotate (a := b 3) (b := b 4),
    ← isAdmissibleSpinTriple_rotate (a := b 3) (b := b 4)]
  tauto

/-- The symbol does not change when the two rows are exchanged in the first two columns. -/
theorem racahFunction_flip (b : Fin 6 → ℚ) (t : ℂ) :
    racahFunction ![b 3, b 4, b 2, b 0, b 1, b 5] t = racahFunction b t := by
  refine racahFunction_congr ?_ (fun v => by
    simpa only [Matrix.cons_val] using
      (SixJSymbolSanity.spinSixJSymbol_flip v (b 0) (b 1) (b 2) (b 3) (b 4) (b 5)).symm) t
  simp only [IsAdmissibleSpinTuple, Matrix.cons_val]
  tauto

/-- The classical value `{1 1 1; 1 1 1} = 1/6`, from a sum of two terms, `-4! + 5!`. -/
theorem racahFunction_one_one : racahFunction (fun _ => 1) 1 = 1 / 6 := by
  have hT : spinTriangleCoefficient 1 1 1 1 ^ 2 = 1 / 24 := by
    rw [SixJSymbolSanity.spinTriangleCoefficient_sq 1 (x := 1) (y := 1) (w := 1) (s := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    simp [balancedFactorial, balancedInt, prod_range_succ]
    norm_num
  have hS : sixJSymbol 1 2 2 2 2 2 2 = 96 := by
    simp [sixJSymbol, racahSum, racahFaceSum, racahQuadSum, Fin.prod_univ_four,
      Fin.prod_univ_three, sum_Icc_succ_top, balancedFactorial, balancedInt, prod_range_succ]
    norm_num
  have e : ⌊(2 : ℚ) * (1 + 1 + 1 + 1 + 1 + 1)⌋ = ((12 : ℕ) : ℤ) := by norm_num
  have h4 : ∀ x : ℂ, x * x * x * x = (x ^ 2) ^ 2 := fun x => by ring
  rw [racahFunction_eq_spinSixJSymbol admissible_one one_ne_zero, spinSixJSymbol, Units.mk0_one, e,
    h4, hT]
  norm_num [hS, zpow_neg, Complex.I_pow_eq_pow_mod]

theorem admissible_distinct : IsAdmissibleSpinTuple ![1 / 2, 1, 3 / 2, 3 / 2, 1, 1 / 2] :=
  ⟨admissibleTriple_of_eq 1 2 3 3 (by simp) (by simp) (by simp) rfl (by decide) (by decide)
      (by decide),
    admissibleTriple_of_eq 1 2 1 2 (by simp) (by simp) (by simp) rfl (by decide) (by decide)
      (by decide),
    admissibleTriple_of_eq 3 2 1 3 (by simp) (by simp) (by simp) rfl (by decide) (by decide)
      (by decide),
    admissibleTriple_of_eq 3 2 3 4 (by simp) (by simp) (by simp) rfl (by decide) (by decide)
      (by decide)⟩

/-- The classical value `{1/2 1 3/2; 3/2 1 1/2} = √10/12`.  The sum is `60`, and depends on the
order of the lower row: with two of its colours exchanged it would be `-24`, `-12` or `0`. -/
theorem racahFunction_distinct :
    racahFunction ![1 / 2, 1, 3 / 2, 3 / 2, 1, 1 / 2] 1 = ((√10 / 12 : ℝ) : ℂ) := by
  have hr : ∀ x : ℝ, 0 ≤ x → (x : ℂ) ^ (1 / 2 : ℂ) = ((√x : ℝ) : ℂ) := fun x hx => by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]
    norm_num
  have h0 : spinTriangleCoefficient 1 (1 / 2) 1 (3 / 2) = ((√(1 / 12) : ℝ) : ℂ) ∧
      spinTriangleCoefficient 1 (1 / 2) 1 (1 / 2) = ((√(1 / 6) : ℝ) : ℂ) ∧
      spinTriangleCoefficient 1 (3 / 2) 1 (1 / 2) = ((√(1 / 12) : ℝ) : ℂ) ∧
      spinTriangleCoefficient 1 (3 / 2) 1 (3 / 2) = ((√(1 / 60) : ℝ) : ℂ) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [← hr _ (by norm_num)] <;>
      simp [spinTriangleCoefficient, balancedFactorial, balancedInt, prod_range_succ] <;>
      norm_num [prod_range_succ, sum_range_succ]
  have hS : sixJSymbol 1 1 2 3 3 2 1 = 60 := by
    simp [sixJSymbol, racahSum, racahFaceSum, racahQuadSum, Fin.prod_univ_four,
      Fin.prod_univ_three, balancedFactorial, balancedInt, prod_range_succ]
    norm_num
  have e : ⌊2 * ((1 : ℚ) / 2 + 1 + 3 / 2 + 3 / 2 + 1 + 1 / 2)⌋ = ((12 : ℕ) : ℤ) := by norm_num
  have hm : √(1 / 12) * √(1 / 6) * √(1 / 12) * √(1 / 60) * 60 = √10 / 12 := by
    have h1 : √(1 / 6) * √(1 / 60) = √10 / 60 := by
      rw [← Real.sqrt_mul (by norm_num), show (1 : ℝ) / 6 * (1 / 60) = 10 / 60 ^ 2 by norm_num,
        Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    have h2 : √(1 / 12 : ℝ) * √(1 / 12) = 1 / 12 := Real.mul_self_sqrt (by norm_num)
    linear_combination 60 * (√(1 / 12) * √(1 / 12)) * h1 + √10 * h2
  rw [racahFunction_eq_spinSixJSymbol admissible_distinct one_ne_zero, spinSixJSymbol]
  simp only [Matrix.cons_val, e, Units.mk0_one, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, ← hm]
  norm_num [hS, zpow_neg, Complex.I_pow_eq_pow_mod]

/-- With a colour `0`: for a natural number `b ≤ a` the symbol `|a/2 a/2 0; a/2 a/2 b|` is
`(-1)^a / [a + 1]`, whatever `b`. -/
theorem racahFunction_zero_colour {a b : ℕ} (hb : b ≤ a) {t : ℂ} (ht : t ≠ 0)
    (hv : ∀ n : ℕ, 0 < n → n ≤ a + b + 1 → qInt (Units.mk0 t ht) n ≠ 0) :
    racahFunction ![a / 2, a / 2, 0, a / 2, a / 2, b] t =
      (-1) ^ a / qInt (Units.mk0 t ht) (a + 1) := by
  have h0 : IsAdmissibleSpinTriple ((a : ℚ) / 2) (a / 2) 0 :=
    admissibleTriple_of_eq a a 0 a (by simp) (by simp) (by simp) (by omega) (by omega) (by omega)
      (by omega)
  have h1 : IsAdmissibleSpinTriple ((a : ℚ) / 2) (a / 2) b :=
    admissibleTriple_of_eq a a (2 * b) (a + b) (by simp) (by simp) (by push_cast; ring) (by omega)
      (by omega) (by omega) (by omega)
  have hab : IsAdmissibleSpinTuple ![(a : ℚ) / 2, a / 2, 0, a / 2, a / 2, b] := ⟨h0, h1, h1, h0⟩
  rw [racahFunction_eq_spinSixJSymbol hab ht]
  exact SixJSymbolSanity.spinSixJSymbol_zero_colour _ hb hv

/-- For even colours the symbol of Turaev and Viro at the level `r` is the value at
`t = e^{2πi/r}` for the halved colours. -/
theorem racahFunction_turaevViroRoot {r : ℕ} (hr : 3 ≤ r) (a : Fin 6 → ℕ)
    (h₁ : IsAdmissibleTuraevViroTriple r (a 0) (a 1) (a 2))
    (h₂ : IsAdmissibleTuraevViroTriple r (a 1) (a 3) (a 5))
    (h₃ : IsAdmissibleTuraevViroTriple r (a 0) (a 4) (a 5))
    (h₄ : IsAdmissibleTuraevViroTriple r (a 2) (a 3) (a 4)) :
    racahFunction (fun i => (a i : ℚ) / 2) (turaevViroRoot r) =
      turaevViroSixJSymbol r (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) := by
  have key : ∀ {x y w : ℕ}, IsAdmissibleTuraevViroTriple r x y w →
      IsAdmissibleSpinTriple ((x : ℚ) / 2) ((y : ℚ) / 2) ((w : ℚ) / 2) := fun {x y w} h => by
    obtain ⟨cx, cy, cw, -, h1, h2, h3⟩ := h
    have ev : ∀ {a}, a ∈ turaevViroColors r → Even a := fun h => (mem_filter.1 h).2
    obtain ⟨k, hk⟩ := ((ev cx).add (ev cy)).add (ev cw)
    exact admissibleTriple_of_eq x y w k rfl rfl rfl (by omega) (by omega) (by omega) (by omega)
  have hb : IsAdmissibleSpinTuple fun i => (a i : ℚ) / 2 := by
    refine ⟨key h₁, key h₃, ?_, ?_⟩
    · obtain ⟨⟨k, l, m, hk, hl, hm⟩, h1, h2, h3, x, hx⟩ := key h₂
      exact ⟨⟨l, k, m, hl, hk, hm⟩, by linarith, by linarith, by linarith, x, by linarith⟩
    · obtain ⟨⟨k, l, m, hk, hl, hm⟩, h1, h2, h3, x, hx⟩ := key h₄
      exact ⟨⟨l, m, k, hl, hm, hk⟩, by linarith, by linarith, by linarith, x, by linarith⟩
  rw [racahFunction_eq_spinSixJSymbol hb (turaevViroRoot r).ne_zero, Units.mk0_val,
    SixJSymbolSanity.turaevViroSixJSymbol_eq_spinSixJSymbol r _ _ _ _ _ _ hr h₁ h₂ h₃ h₄]

/-! ### The default value -/

/-- The sums `T₀, …, T₃` of the four triads. -/
def triadSum (b : Fin 6 → ℚ) : Fin 4 → ℚ :=
  ![b 0 + b 1 + b 2, b 0 + b 4 + b 5, b 3 + b 1 + b 5, b 3 + b 4 + b 2]

/-- The sums `Q₁, Q₂, Q₃` of two pairs of opposite colours. -/
def squareSum (b : Fin 6 → ℚ) : Fin 3 → ℚ :=
  ![b 0 + b 3 + b 1 + b 4, b 0 + b 3 + b 2 + b 5, b 1 + b 4 + b 2 + b 5]

/-- A triangle coefficient with a vanishing denominator has the value `0`. -/
theorem qFactorial_ne_zero_of_triangleCoefficient {v : ℂˣ} {a b c : ℚ}
    (h : triangleCoefficient v a b c ≠ 0) {n : ℕ} (hn : (n : ℚ) ≤ a + b + c + 1) :
    qFactorial v n ≠ 0 := by
  rw [triangleCoefficient_eq_spin, spinTriangleCoefficient] at h
  have h1 : balancedFactorial v (⌊a + b + c⌋₊ + 1) ≠ 0 := fun h0 => h (by simp [h0])
  have h2 : n ≤ ⌊a + b + c⌋₊ + 1 := by
    rcases n with _ | n
    · omega
    · have : (n : ℚ) ≤ a + b + c := by push_cast at hn; linarith
      exact Nat.succ_le_succ (Nat.le_floor this)
  rw [qFactorial_eq_balanced]
  unfold balancedFactorial at h1 ⊢
  exact prod_ne_zero_iff.2 fun k hk =>
    prod_ne_zero_iff.1 h1 k (mem_range.2 ((mem_range.1 hk).trans_le h2))

/-- The default `0` is taken wherever a denominator of the formula vanishes: where the symbol is not
`0`, no factorial `[T + 1]!`, `[z - T]!` or `[Q - z]!` does. -/
theorem qFactorial_ne_zero_of_racahFunction {b : Fin 6 → ℚ} {t : ℂ} (ht : t ≠ 0)
    (h : racahFunction b t ≠ 0) (i : Fin 4) (j : Fin 3) {z n : ℕ} (h1 : triadSum b i ≤ z)
    (h2 : z ≤ squareSum b j)
    (hn : (n : ℚ) = triadSum b i + 1 ∨ (n : ℚ) = z - triadSum b i ∨ (n : ℚ) = squareSum b j - z) :
    qFactorial (Units.mk0 t ht) n ≠ 0 := by
  have hb : IsAdmissibleSpinTuple b := by
    by_contra hb
    exact h (by simp [racahFunction, hb])
  rw [racahFunction, dif_pos ⟨ht, hb⟩] at h
  simp only [mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, -⟩ := h
  have key : (n : ℚ) ≤ b 0 + b 1 + b 2 + 1 ∨ (n : ℚ) ≤ b 0 + b 4 + b 5 + 1 ∨
      (n : ℚ) ≤ b 3 + b 1 + b 5 + 1 ∨ (n : ℚ) ≤ b 3 + b 4 + b 2 + 1 := by
    obtain ⟨⟨-, a1, a2, a3, -⟩, ⟨-, a4, a5, a6, -⟩, ⟨-, a7, a8, a9, -⟩, -, a10, a11, a12, -⟩ := hb
    by_contra hc
    simp only [not_or, not_le] at hc
    obtain ⟨d0, d1, d2, d3⟩ := hc
    fin_cases i <;> fin_cases j <;> simp [triadSum, squareSum] at h1 h2 hn <;>
      rcases hn with hn | hn | hn <;> linarith
  rcases key with hk | hk | hk | hk
  exacts [qFactorial_ne_zero_of_triangleCoefficient c0 hk,
    qFactorial_ne_zero_of_triangleCoefficient c1 hk,
    qFactorial_ne_zero_of_triangleCoefficient c2 hk,
    qFactorial_ne_zero_of_triangleCoefficient c3 hk]

theorem qInt_two {t : ℂ} (ht : t ≠ 0) : qInt (Units.mk0 t ht) 2 = t + t⁻¹ := by
  simp [qInt, sum_range_succ, Units.val_zpow_eq_zpow_val, Int.sign_eq_one_of_pos]

theorem qInt_three {t : ℂ} (ht : t ≠ 0) : qInt (Units.mk0 t ht) 3 = t ^ 2 + 1 + (t ^ 2)⁻¹ := by
  simp [qInt, sum_range_succ, Units.val_zpow_eq_zpow_val, Int.sign_eq_one_of_pos]

/-- The default is harmless.  At `t = √-1`, where `[2] = 0`, the quotients of factorials for
`(1, 1, 0, 1, 1, 0)` have no value, and the function has its default `0`.  Near that point it is
`1/[3]`, and the source evaluates it there by its Laurent series: `|ev_2|` is `1`. -/
theorem racahFunction_default :
    racahFunction ![1, 1, 0, 1, 1, 0] Complex.I = 0 ∧ sixJLeadingAbs 2 ![1, 1, 0, 1, 1, 0] = 1 := by
  constructor
  · by_contra h
    refine qFactorial_ne_zero_of_racahFunction Complex.I_ne_zero h 0 0 (z := 2) (n := 3)
      (by simp [triadSum]; norm_num) (by simp [squareSum]; norm_num)
      (Or.inl (by simp [triadSum]; norm_num)) ?_
    have h2 := qInt_two Complex.I_ne_zero
    simp only [qFactorial, prod_range_succ]
    norm_num [h2]
  · have e : halfRoot 2 = Complex.I :=
      (congrArg Complex.exp (by push_cast; ring)).trans Complex.exp_pi_div_two_mul_I
    have hs : sqrtNearRoot 2 (Complex.exp (2 * π * Complex.I / (2 : ℕ))) = Complex.I :=
      (sqrtNearRoot_self 2).trans e
    have hg : AnalyticAt ℂ (fun t : ℂ => t ^ 2 + 1 + (t ^ 2)⁻¹) Complex.I :=
      ((analyticAt_id.pow 2).add analyticAt_const).add
        ((analyticAt_id.pow 2).inv (pow_ne_zero 2 Complex.I_ne_zero))
    have h3 : (fun t : ℂ => t ^ 2 + 1 + (t ^ 2)⁻¹) Complex.I ≠ 0 := by norm_num
    have ht := tendsto_sqrtNearRoot 2
    rw [e] at ht
    have hev : (fun q => racahFunction ![1, 1, 0, 1, 1, 0] (sqrtNearRoot 2 q) ^ 2)
        =ᶠ[𝓝[≠] Complex.exp (2 * π * Complex.I / (2 : ℕ))]
          fun q => (((fun t : ℂ => t ^ 2 + 1 + (t ^ 2)⁻¹) (sqrtNearRoot 2 q))⁻¹) ^ 2 := by
      filter_upwards [ht.eventually (eventually_nhdsWithin_of_eventually_nhds
          (eventually_ne_nhds Complex.I_ne_zero)),
        ht.eventually (eventually_nhdsWithin_of_eventually_nhds (hg.continuousAt.eventually_ne h3)),
        ht.eventually (nhdsNE_le_cofinite _
          ((Set.toFinite {Complex.I, -Complex.I}).compl_mem_cofinite))] with q h0 h3 h2
      have h2' : sqrtNearRoot 2 q + (sqrtNearRoot 2 q)⁻¹ ≠ 0 := fun h => by
        have h4 : (sqrtNearRoot 2 q - Complex.I) * (sqrtNearRoot 2 q + Complex.I) = 0 := by
          have := congrArg (· * sqrtNearRoot 2 q) h
          simp only [add_mul, inv_mul_cancel₀ h0, zero_mul] at this
          linear_combination this - Complex.I_sq
        rcases mul_eq_zero.1 h4 with h4 | h4
        · exact h2 (Or.inl (sub_eq_zero.1 h4))
        · exact h2 (Or.inr (eq_neg_of_add_eq_zero_left h4))
      have key := racahFunction_zero_colour (a := 2) (b := 0) (by omega) h0 fun n hn hn' => by
        interval_cases n
        · simp [qInt]
        · exact_mod_cast (qInt_two h0).trans_ne h2'
        · exact_mod_cast (qInt_three h0).trans_ne h3
      have e3 : qInt (Units.mk0 (sqrtNearRoot 2 q) h0) ((2 : ℕ) + 1) =
          (sqrtNearRoot 2 q) ^ 2 + 1 + ((sqrtNearRoot 2 q) ^ 2)⁻¹ := qInt_three h0
      rw [e3] at key
      norm_num at key
      rw [key]
    have ha : AnalyticAt ℂ (fun t : ℂ => ((t ^ 2 + 1 + (t ^ 2)⁻¹)⁻¹) ^ 2) Complex.I :=
      (hg.inv h3).pow 2
    rw [sixJLeadingAbs, meromorphicTrailingCoeffAt_congr_nhdsNE hev,
      AnalyticAt.meromorphicTrailingCoeffAt_of_ne_zero
        ((hs.symm ▸ ha).fun_comp (analyticAt_sqrtNearRoot 2)) (by simp only [hs]; norm_num)]
    simp only [hs]
    norm_num

/-! ### The magnitude at an odd level -/

theorem curlyFactorial_eq (r n : ℕ) : curlyFactorial r n =
    (Complex.I * (turaevViroZeta r : ℂ)) ^ n * balancedFactorial (turaevViroRoot r) n := by
  induction n with
  | zero => simp [curlyFactorial, balancedFactorial]
  | succ n ih =>
    have h : curlyFactorial r (n + 1) = curlyFactorial r n *
        (((turaevViroRoot r : ℂˣ) : ℂ) ^ ((n + 1 : ℕ) : ℤ) -
          ((turaevViroRoot r : ℂˣ) : ℂ) ^ (-((n + 1 : ℕ) : ℤ))) := by
      rw [curlyFactorial, prod_Icc_succ_top (by omega), zpow_neg, zpow_natCast]
      simp [curlyFactorial, turaevViroRoot, Complex.expPrimitiveRoot]
    rw [h, ih, sub_zpow_turaevViroRoot_eq_I_mul, balancedFactorial, balancedFactorial,
      prod_range_succ, pow_succ]
    push_cast
    ring

theorem norm_curlyFactorial {r : ℕ} (hr : 3 ≤ r) (n : ℕ) : ‖curlyFactorial r n‖ =
    turaevViroZeta r ^ n * ‖balancedFactorial (turaevViroRoot r) n‖ := by
  simp [curlyFactorial_eq, abs_of_pos (turaevViroZeta_pos_of_three_le r hr)]

theorem triangleMagnitude_mul_sqrt {r a b c : ℕ} (hr : 3 ≤ r) (hc : c ≤ a + b) (ha : a ≤ b + c)
    (hb : b ≤ a + c) (he : Even (a + b + c)) :
    triangleMagnitude r a b c * √(turaevViroZeta r) =
      ‖triangleCoefficient (turaevViroRoot r) ((a : ℚ) / 2) ((b : ℚ) / 2) ((c : ℚ) / 2)‖ := by
  have hζ := turaevViroZeta_pos_of_three_le r hr
  obtain ⟨k, hk⟩ := he
  have hs : (a + b + c) / 2 + 1 =
      (a + b - c) / 2 + (b + c - a) / 2 + (a + c - b) / 2 + 1 := by omega
  have key := congrArg norm (cpow_half_sq
    (balancedFactorial (turaevViroRoot r) ((a + b - c) / 2) *
      balancedFactorial (turaevViroRoot r) ((b + c - a) / 2) *
      balancedFactorial (turaevViroRoot r) ((a + c - b) / 2) /
      balancedFactorial (turaevViroRoot r) ((a + b + c) / 2 + 1)))
  rw [norm_pow] at key
  rw [triangleCoefficient_turaevViroRoot, ← Real.sqrt_sq (norm_nonneg _), key,
    triangleMagnitude, ← Real.sqrt_mul' _ hζ.le]
  congr 1
  simp only [norm_mul, norm_div, norm_curlyFactorial hr]
  rw [hs, pow_add, pow_add, pow_add, pow_one]
  field_simp

/-- Multiplying `{n}!` by `x ^ n` multiplies the alternating sum by `x`, for colours with the
parities of an admissible 6-tuple. -/
theorem racahSum_scale {F : ℕ → ℂ} {x : ℂ} (hx : x ≠ 0) {i j k l m n : ℕ}
    (h1 : Even (i + j + k)) (h2 : Even (i + m + n)) (h3 : Even (j + l + n))
    (h4 : Even (k + l + m)) :
    racahSum (fun t => x ^ t * F t) i j k l m n = x * racahSum F i j k l m n := by
  obtain ⟨p, hp⟩ := h1
  obtain ⟨q, hq⟩ := h2
  obtain ⟨u, hu⟩ := h3
  obtain ⟨w, hw⟩ := h4
  simp only [racahSum, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [mem_Icc] at hz
  simp only [racahFaceSum, racahQuadSum, Fin.prod_univ_four, Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.tail_cons, Matrix.head_cons, max_le_iff, le_min_iff] at hz ⊢
  obtain ⟨⟨⟨a0, a1⟩, a2, a3⟩, b0, b1, b2⟩ := hz
  have e : x ^ (z + 1) = x * (x ^ (z - (i + j + k) / 2) * x ^ (z - (i + m + n) / 2) *
      x ^ (z - (j + l + n) / 2) * x ^ (z - (k + l + m) / 2) *
      (x ^ ((i + j + l + m) / 2 - z) * x ^ ((i + k + l + n) / 2 - z) *
        x ^ ((j + k + m + n) / 2 - z))) := by
    simp only [← pow_add, ← pow_succ']
    congr 1
    omega
  rw [e]
  have h0 : ∀ m : ℕ, x ^ m ≠ 0 := fun m => pow_ne_zero m hx
  have cancel : ∀ A B C D E G H a b c d e g h s f : ℂ,
      A ≠ 0 → B ≠ 0 → C ≠ 0 → D ≠ 0 → E ≠ 0 → G ≠ 0 → H ≠ 0 →
      s * (x * (A * B * C * D * (E * G * H)) * f) /
          (A * a * (B * b) * (C * c) * (D * d) * (E * e * (G * g) * (H * h))) =
        x * (s * f / (a * b * c * d * (e * g * h))) := by
    intros A B C D E G H a b c d e g h s f hA hB hC hD hE hG hH
    rw [show A * a * (B * b) * (C * c) * (D * d) * (E * e * (G * g) * (H * h)) =
        A * B * C * D * (E * G * H) * (a * b * c * d * (e * g * h)) by ring,
      show s * (x * (A * B * C * D * (E * G * H)) * f) =
        A * B * C * D * (E * G * H) * (x * (s * f)) by ring,
      mul_div_mul_left _ _ (by simp [hA, hB, hC, hD, hE, hG, hH]), mul_div_assoc]
  exact cancel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (h0 _) (h0 _) (h0 _) (h0 _) (h0 _) (h0 _) (h0 _)

/-- `‖turaevViroSixJSymbol‖ = ζ_r J_r` on colours with the parities and the triangle
inequalities of an admissible 6-tuple. -/
theorem norm_turaevViroSixJSymbol {r : ℕ} (hr : 3 ≤ r) (a : Fin 6 → ℕ)
    (h1 : a 2 ≤ a 0 + a 1 ∧ a 0 ≤ a 1 + a 2 ∧ a 1 ≤ a 0 + a 2 ∧ Even (a 0 + a 1 + a 2))
    (h2 : a 5 ≤ a 0 + a 4 ∧ a 0 ≤ a 4 + a 5 ∧ a 4 ≤ a 0 + a 5 ∧ Even (a 0 + a 4 + a 5))
    (h3 : a 5 ≤ a 1 + a 3 ∧ a 1 ≤ a 3 + a 5 ∧ a 3 ≤ a 1 + a 5 ∧ Even (a 1 + a 3 + a 5))
    (h4 : a 4 ≤ a 2 + a 3 ∧ a 2 ≤ a 3 + a 4 ∧ a 3 ≤ a 2 + a 4 ∧ Even (a 2 + a 3 + a 4)) :
    ‖turaevViroSixJSymbol r (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)‖ = sixJMagnitude r a := by
  have hζ := turaevViroZeta_pos_of_three_le r hr
  have hs : racahSum (curlyFactorial r) (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) = Complex.I *
      racahSum (fun n => (turaevViroZeta r : ℂ) ^ n * balancedFactorial (turaevViroRoot r) n)
        (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) := by
    rw [← racahSum_scale Complex.I_ne_zero h1.2.2.2 h2.2.2.2 h3.2.2.2 h4.2.2.2]
    congr 1
    funext n
    rw [curlyFactorial_eq, mul_pow, mul_assoc]
  rw [turaevViroSixJSymbol, sixJMagnitude, hs]
  simp only [norm_mul, norm_inv, norm_pow, Complex.norm_I, one_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hζ,
    ← triangleMagnitude_mul_sqrt hr h1.1 h1.2.1 h1.2.2.1 h1.2.2.2,
    ← triangleMagnitude_mul_sqrt hr h2.1 h2.2.1 h2.2.2.1 h2.2.2.2,
    ← triangleMagnitude_mul_sqrt hr h3.1 h3.2.1 h3.2.2.1 h3.2.2.2,
    ← triangleMagnitude_mul_sqrt hr h4.1 h4.2.1 h4.2.2.1 h4.2.2.2]
  field_simp
  rw [show √(turaevViroZeta r) ^ 4 = (√(turaevViroZeta r) ^ 2) ^ 2 by ring, Real.sq_sqrt hζ.le]
  ring

/-- The value is never negative: `sin (2π/r) ≥ 0` for every natural `r`. -/
theorem sixJMagnitude_nonneg (r : ℕ) (a : Fin 6 → ℕ) : 0 ≤ sixJMagnitude r a := by
  have hζ : 0 ≤ turaevViroZeta r := by
    rcases (show r ≤ 1 ∨ 2 ≤ r by omega) with h | h
    · interval_cases r <;> simp [turaevViroZeta]
    · have h2 : (2 : ℝ) ≤ r := by exact_mod_cast h
      exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos]))
  unfold sixJMagnitude triangleMagnitude
  positivity

/-- The symbol of the zero colours is `1`. -/
theorem sixJMagnitude_zero {r : ℕ} (hr : 3 ≤ r) :
    sixJMagnitude r 0 = 1 := by
  have hζ := turaevViroZeta_pos_of_three_le r hr
  have h0 : ‖curlyFactorial r 0‖ = 1 := by simp [curlyFactorial]
  have h1 : ‖curlyFactorial r 1‖ = turaevViroZeta r := by
    simp [norm_curlyFactorial hr, balancedFactorial_one]
  simp only [sixJMagnitude, triangleMagnitude, Pi.zero_apply, racahSum, racahFaceSum, racahQuadSum]
  simp [Fin.prod_univ_three, h0, h1]
  field_simp
  rw [show √(turaevViroZeta r) ^ 4 = (√(turaevViroZeta r) ^ 2) ^ 2 by ring, Real.sq_sqrt hζ.le]

/-- The symbol of `(1, 1, 0, 1, 1, 0)` is `ζ² / |{2}|` in absolute value, that is `1 / |[2]|`. -/
theorem sixJMagnitude_one {r : ℕ} (hr : 3 ≤ r) :
    sixJMagnitude r ![1, 1, 0, 1, 1, 0] = ‖curlyFactorial r 2‖⁻¹ * turaevViroZeta r ^ 2 := by
  have hζ := turaevViroZeta_pos_of_three_le r hr
  have h0 : ‖curlyFactorial r 0‖ = 1 := by simp [curlyFactorial]
  have h1 : ‖curlyFactorial r 1‖ = turaevViroZeta r := by
    simp [norm_curlyFactorial hr, balancedFactorial_one]
  simp [sixJMagnitude, triangleMagnitude, racahSum, racahFaceSum, racahQuadSum,
    Fin.prod_univ_three, Fin.prod_univ_four, h0, h1]
  rcases (norm_nonneg (curlyFactorial r 2)).eq_or_lt with h | h
  · simp [← h]
  · field_simp
    rw [show √(‖curlyFactorial r 2‖) ^ 4 = (√(‖curlyFactorial r 2‖) ^ 2) ^ 2 by ring,
      show √(turaevViroZeta r) ^ 4 = (√(turaevViroZeta r) ^ 2) ^ 2 by ring,
      Real.sq_sqrt hζ.le, Real.sq_sqrt h.le]

theorem curlyFactorial_succ_eq (r n : ℕ) : curlyFactorial r (n + 1) =
    curlyFactorial r n * ((2 * sin (2 * π * (n + 1 : ℕ) / r) : ℝ) * Complex.I) := by
  rw [curlyFactorial, Finset.prod_Icc_succ_top (by omega), ← curlyFactorial]
  congr 1
  rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
  push_cast
  rw [Complex.two_sin]
  have e : (2 * π * ((n : ℂ) + 1) / r) * Complex.I =
      ((n : ℂ) + 1) * (2 * π * Complex.I / r) := by ring
  rw [neg_mul, e]
  linear_combination (Complex.exp (((n : ℂ) + 1) * (2 * π * Complex.I / r)) -
    Complex.exp (-(((n : ℂ) + 1) * (2 * π * Complex.I / r)))) * Complex.I_mul_I

/-- At level `7` the colours `2` give two terms, `z = 3, 4`, with opposite signs: the bracket is
`{5} - {1}`, whose absolute value is `|{2}| + |{1}|`. -/
theorem sixJMagnitude_two_terms :
    sixJMagnitude 7 ![2, 2, 2, 2, 2, 2] = turaevViroZeta 7 ^ 3 *
      (2 * sin (4 * π / 7) + 2 * sin (2 * π / 7)) / ‖curlyFactorial 7 4‖ := by
  have hζ := turaevViroZeta_pos_of_three_le 7 (by norm_num)
  have h0 : curlyFactorial 7 0 = 1 := by simp [curlyFactorial]
  have h1 : curlyFactorial 7 1 = (turaevViroZeta 7 : ℂ) * Complex.I := by
    simp [curlyFactorial_succ_eq, h0, turaevViroZeta]
  have hs : sin (10 * π / 7) = -sin (4 * π / 7) := by
    rw [show 10 * π / 7 = 2 * π - 4 * π / 7 by ring, sin_two_pi_sub]
  have h5 : curlyFactorial 7 5 =
      curlyFactorial 7 4 * ((-(2 * sin (4 * π / 7)) : ℝ) * Complex.I) := by
    rw [curlyFactorial_succ_eq, show 2 * π * ((4 + 1 : ℕ) : ℝ) / (7 : ℕ) = 10 * π / 7 by
      push_cast; ring, hs, mul_neg]
  have n1 : ‖curlyFactorial 7 1‖ = turaevViroZeta 7 := by
    simp [h1, abs_of_pos hζ]
  have hp : 0 ≤ 2 * sin (4 * π / 7) + 2 * sin (2 * π / 7) := by
    have := sin_nonneg_of_nonneg_of_le_pi (x := 4 * π / 7) (by positivity) (by linarith [pi_pos])
    have := sin_nonneg_of_nonneg_of_le_pi (x := 2 * π / 7) (by positivity) (by linarith [pi_pos])
    positivity
  have hS : ‖racahSum (curlyFactorial 7) 2 2 2 2 2 2‖ = ‖curlyFactorial 7 4‖ *
      (2 * sin (4 * π / 7) + 2 * sin (2 * π / 7)) / turaevViroZeta 7 ^ 4 := by
    have e : racahSum (curlyFactorial 7) 2 2 2 2 2 2 =
        -(curlyFactorial 7 4 * (((2 * sin (4 * π / 7) + 2 * sin (2 * π / 7) : ℝ) : ℂ) *
          Complex.I) / (curlyFactorial 7 1) ^ 4) := by
      have hI : curlyFactorial 7 1 ≠ 0 := norm_ne_zero_iff.1 (n1 ▸ hζ.ne')
      have hz : (2 * sin (2 * π / 7) : ℝ) = turaevViroZeta 7 := rfl
      rw [hz]
      simp [racahSum, racahFaceSum, racahQuadSum, Fin.prod_univ_three, Fin.prod_univ_four,
        Finset.sum_Icc_succ_top, h0, h5]
      field_simp
      rw [h1]
      ring
    rw [e, norm_neg, norm_div, norm_mul, norm_mul, Complex.norm_I, mul_one, norm_pow, n1,
      Complex.norm_real, Real.norm_of_nonneg hp]
  simp only [sixJMagnitude, triangleMagnitude, Matrix.cons_val]
  rw [hS]
  norm_num [n1]
  rcases (norm_nonneg (curlyFactorial 7 4)).eq_or_lt with h | h
  · simp [← h]
  · rw [← Real.sqrt_div' _ h.le, Real.mul_self_sqrt (by positivity), mul_assoc _ (√_) (√_),
      Real.mul_self_sqrt (by positivity)]
    field_simp

end QuantumGroup.SixJAsymptoticSanity

end

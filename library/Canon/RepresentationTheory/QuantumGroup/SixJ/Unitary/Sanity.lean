/-
Tests for the 6j-symbols in the unitary normalisation.
-/
import Canon.RepresentationTheory.QuantumGroup.SixJ.Unitary
import Canon.RepresentationTheory.QuantumGroup.SixJ.Asymptotic
import Canon.TuraevViro.HalfIntegerAdmissible
import Canon.Lemmas.FurtherTheory.RacahFunction
import Canon.Lemmas.QuantumGroup.SixJ.LeadingCoefficient
import Canon.Lemmas.QuantumGroup.SixJ.TriangleAtRoot
import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic

/-!
# Tests for the `6j`-symbols in the unitary normalisation

Values at small spins, the symmetry that exchanges the rows in two columns, the orthogonality
relation in the smallest case, and the comparison with `QuantumGroup.spinSixJSymbol` at
`q^{1/2} = 1` and at `q^{1/2} = e^{π i / r}`.
-/

noncomputable section

open Finset

namespace QuantumGroup.UnitarySixJSanity

/-- Six doubled spins as six spins. -/
def spins (a b c d e f : ℕ) : Fin 6 → ℚ :=
  ![(a : ℚ) / 2, (b : ℚ) / 2, (c : ℚ) / 2, (d : ℚ) / 2, (e : ℚ) / 2, (f : ℚ) / 2]

/-- A square root of a quotient of a real factorial, in doubled spins. -/
def triangleRoot (g : ℕ → ℝ) (a b c : ℕ) : ℝ :=
  √(g ((a + b - c) / 2) * g ((a + c - b) / 2) * g ((b + c - a) / 2) / g ((a + b + c) / 2 + 1))

/-- The integer part of half of a sum of three natural numbers. -/
theorem floor_sum_three (a b c : ℕ) :
    ⌊(a : ℚ) / 2 + (b : ℚ) / 2 + (c : ℚ) / 2⌋₊ = (a + b + c) / 2 := by
  rw [show (a : ℚ) / 2 + (b : ℚ) / 2 + (c : ℚ) / 2 = ((a + b + c : ℕ) : ℚ) / (2 : ℕ) by
    push_cast; ring, Nat.floor_div_eq_div]

/-- The integer part of half of a sum of four natural numbers. -/
theorem floor_sum_four (a b c d : ℕ) :
    ⌊(a : ℚ) / 2 + (b : ℚ) / 2 + (c : ℚ) / 2 + (d : ℚ) / 2⌋₊ = (a + b + c + d) / 2 := by
  rw [show (a : ℚ) / 2 + (b : ℚ) / 2 + (c : ℚ) / 2 + (d : ℚ) / 2 =
    ((a + b + c + d : ℕ) : ℚ) / (2 : ℕ) by push_cast; ring, Nat.floor_div_eq_div]

/-- Racah's formula in doubled spins. -/
theorem racahFormula_spins (g : ℕ → ℝ) (a b c d e f : ℕ) :
    racahFormula g (spins a b c d e f) =
      triangleRoot g a b c * triangleRoot g a e f * triangleRoot g d b f * triangleRoot g d e c *
        ∑ z ∈ Icc (max (max ((a + b + c) / 2) ((a + e + f) / 2))
            (max ((d + b + f) / 2) ((d + e + c) / 2)))
          (min ((a + b + d + e) / 2) (min ((a + c + d + f) / 2) ((b + c + e + f) / 2))),
          (-1) ^ z * g (z + 1) /
            (g (z - (a + b + c) / 2) * g (z - (a + e + f) / 2) * g (z - (d + b + f) / 2) *
              g (z - (d + e + c) / 2) * (g ((a + b + d + e) / 2 - z) *
                g ((a + c + d + f) / 2 - z) * g ((b + c + e + f) / 2 - z))) := by
  have h1 : ∀ x y w : ℕ, ⌊(x : ℚ) / 2 - (y : ℚ) / 2 + (w : ℚ) / 2⌋₊ = (x + w - y) / 2 := by
    intro x y w
    rw [← floor_half_add_sub]
    congr 1
    ring
  have h2 : ∀ x y w : ℕ, ⌊-((x : ℚ) / 2) + (y : ℚ) / 2 + (w : ℚ) / 2⌋₊ = (y + w - x) / 2 := by
    intro x y w
    rw [← floor_half_add_sub]
    congr 1
    ring
  simp [racahFormula, spins, triangleRoot, floor_half_add_sub, floor_sum_three, floor_sum_four,
    h1, h2, Fin.prod_univ_four, Fin.prod_univ_three]

/-- An admissible 6-tuple is a tuple of halved natural numbers. -/
theorem exists_spins {j : Fin 6 → ℚ} (hj : IsAdmissibleSpinTuple j) :
    ∃ a b c d e f : ℕ, j = spins a b c d e f := by
  obtain ⟨⟨⟨a, b, c, ha, hb, hc⟩, -⟩, ⟨⟨a', e, f, -, he, hf⟩, -⟩, ⟨⟨d, b', f', hd, -, -⟩, -⟩,
    -⟩ := hj
  refine ⟨a, b, c, d, e, f, funext fun i => ?_⟩
  fin_cases i <;> simp [spins] <;> linarith

/-! ### The classical symbol -/

/-- `{1/2 1/2 0; 1/2 1/2 0} = -1/2`. -/
theorem wignerSixJ_half_half_zero : wignerSixJ (spins 1 1 0 1 1 0) = -(1 / 2) := by
  rw [wignerSixJ, racahFormula_spins]
  norm_num [triangleRoot, Nat.factorial]
  ring_nf
  rw [show ((√2 : ℝ)⁻¹) ^ 4 = ((√2 ^ 2) ^ 2)⁻¹ by ring, Real.sq_sqrt (by norm_num)]
  norm_num

/-- `{1/2 1/2 1; 1/2 1/2 1} = 1/6`. -/
theorem wignerSixJ_half_half_one : wignerSixJ (spins 1 1 2 1 1 2) = 1 / 6 := by
  rw [wignerSixJ, racahFormula_spins]
  norm_num [triangleRoot, Nat.factorial]
  ring_nf
  rw [show ((√6 : ℝ)⁻¹) ^ 4 = ((√6 ^ 2) ^ 2)⁻¹ by ring, Real.sq_sqrt (by norm_num)]
  norm_num

/-- `{1 1 1; 1 1 1} = 1/6`: two terms of opposite sign. -/
theorem wignerSixJ_one : wignerSixJ (spins 2 2 2 2 2 2) = 1 / 6 := by
  rw [wignerSixJ, racahFormula_spins]
  norm_num [triangleRoot, Nat.factorial, sum_Icc_succ_top]
  ring_nf
  rw [show ((√24 : ℝ)⁻¹) ^ 4 = ((√24 ^ 2) ^ 2)⁻¹ by ring, Real.sq_sqrt (by norm_num)]
  norm_num

/-- `{1 1 2; 1 1 2} = 1/30`. -/
theorem wignerSixJ_one_one_two : wignerSixJ (spins 2 2 4 2 2 4) = 1 / 30 := by
  rw [wignerSixJ, racahFormula_spins]
  norm_num [triangleRoot, Nat.factorial]
  ring_nf
  rw [show ((√30 : ℝ)⁻¹) ^ 4 = ((√30 ^ 2) ^ 2)⁻¹ by ring, Real.sq_sqrt (by norm_num)]
  norm_num

/-- `{1 1/2 3/2; 1/2 1 0} = -1/√6`: a symbol whose six spins differ. -/
theorem wignerSixJ_distinct : wignerSixJ (spins 2 1 3 1 2 0) = -(√6)⁻¹ := by
  rw [wignerSixJ, racahFormula_spins]
  norm_num [triangleRoot, Nat.factorial]
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h6 : √6 = √2 * √3 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h12 : √12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  field_simp
  rw [h6, h12]
  ring

/-- The smallest orthogonality relation: `3 ({½ ½ 0; ½ ½ 1}² + 3 {½ ½ 1; ½ ½ 1}²) = 1`. -/
theorem wignerSixJ_orthogonality :
    3 * (wignerSixJ (spins 1 1 0 1 1 2) ^ 2 + 3 * wignerSixJ (spins 1 1 2 1 1 2) ^ 2) = 1 := by
  rw [wignerSixJ, wignerSixJ, racahFormula_spins, racahFormula_spins]
  norm_num [triangleRoot, Nat.factorial]
  ring_nf
  norm_num [show (√6 : ℝ) ^ 4 = (√6 ^ 2) ^ 2 by ring, show (√6 : ℝ) ^ 8 = (√6 ^ 2) ^ 4 by ring,
    show (√2 : ℝ) ^ 4 = (√2 ^ 2) ^ 2 by ring]

/-- Exchanging the rows in the first two columns fixes the symbol. -/
theorem wignerSixJ_exchange (a b c d e f : ℕ) :
    wignerSixJ (spins d e c a b f) = wignerSixJ (spins a b c d e f) := by
  rw [wignerSixJ, wignerSixJ, racahFormula_spins, racahFormula_spins]
  rw [show d + e + a + b = a + b + d + e by omega, show d + c + a + f = a + c + d + f by omega,
    show e + c + b + f = b + c + e + f by omega,
    show max (max ((d + e + c) / 2) ((d + b + f) / 2))
      (max ((a + e + f) / 2) ((a + b + c) / 2)) =
      max (max ((a + b + c) / 2) ((a + e + f) / 2))
        (max ((d + b + f) / 2) ((d + e + c) / 2)) by omega]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun z _ => ?_
    ring

/-! ### The quantum symbol -/

/-- `[0]! = 1`, `[1]! = 1` and `[2]! = [2] = 2 cos (π / r)` for `r ≥ 2`. -/
theorem sineFactorial_small {r : ℕ} (hr : 2 ≤ r) :
    sineFactorial r 0 = 1 ∧ sineFactorial r 1 = 1 ∧
      sineFactorial r 2 = 2 * Real.cos (Real.pi / r) := by
  have h := sin_pi_div_nat_pos (n := r) Nat.one_pos hr
  rw [Nat.cast_one, one_mul] at h
  refine ⟨by simp [sineFactorial], by simp [sineFactorial, h.ne'], ?_⟩
  simp only [sineFactorial, prod_range_succ, prod_range_zero]
  rw [show Real.pi * (((1 : ℕ) : ℝ) + 1) / r = 2 * (Real.pi / r) by push_cast; ring,
    Real.sin_two_mul]
  simp [h.ne']
  field_simp

/-- `{0 0 0; 0 0 0}_r = 1`. -/
theorem unitarySixJ_zero {r : ℕ} (hr : 2 ≤ r) : unitarySixJ r (spins 0 0 0 0 0 0) = 1 := by
  obtain ⟨h0, h1, -⟩ := sineFactorial_small hr
  rw [unitarySixJ, racahFormula_spins]
  simp [triangleRoot, h0, h1]

/-- `{1/2 1/2 0; 1/2 1/2 0}_r = -1/[2]`, at `r = 4` equal to `-1/√2`. -/
theorem unitarySixJ_half_half_zero : unitarySixJ 4 (spins 1 1 0 1 1 0) = -(√2)⁻¹ := by
  obtain ⟨h0, h1, h2⟩ := sineFactorial_small (r := 4) (by norm_num)
  rw [show Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 4 by norm_num, Real.cos_pi_div_four] at h2
  rw [unitarySixJ, racahFormula_spins]
  norm_num [triangleRoot, h0, h1, h2]
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  field_simp
  ring_nf
  rw [show √(√2) ^ 4 = (√(√2) ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg 2)]

/-- `{1/2 1/2 1; 1/2 1/2 1}_6 = 1/([2][3]) = 1/(2√3)`. -/
theorem unitarySixJ_half_half_one : unitarySixJ 6 (spins 1 1 2 1 1 2) = (2 * √3)⁻¹ := by
  obtain ⟨h0, h1, h2⟩ := sineFactorial_small (r := 6) (by norm_num)
  rw [show Real.pi / ((6 : ℕ) : ℝ) = Real.pi / 6 by norm_num, Real.cos_pi_div_six] at h2
  have h3 : sineFactorial 6 3 = 2 * √3 := by
    rw [sineFactorial, prod_range_succ, ← sineFactorial, h2]
    rw [show Real.pi * (((2 : ℕ) : ℝ) + 1) / ((6 : ℕ) : ℝ) = Real.pi / 2 by push_cast; ring,
      show Real.pi / ((6 : ℕ) : ℝ) = Real.pi / 6 by norm_num, Real.sin_pi_div_two,
      Real.sin_pi_div_six]
    ring
  rw [unitarySixJ, racahFormula_spins]
  norm_num [triangleRoot, h0, h1, h2, h3]
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  field_simp
  ring_nf
  rw [show √(√3) ^ 4 = (√(√3) ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg 3),
    show √2 ^ 4 = (√2 ^ 2) ^ 2 by ring, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  norm_num

/-- `{1/2 1/2 0; 1/2 1/2 0} = -1/2`, the spins written out. -/
theorem wignerSixJ_half_spins : wignerSixJ ![1 / 2, 1 / 2, 0, 1 / 2, 1 / 2, 0] = -(1 / 2) := by
  rw [← wignerSixJ_half_half_zero]
  congr 1
  funext i
  fin_cases i <;> simp [spins]

/-- `{1 1/2 3/2; 1/2 1 0} = -1/√6`, the spins written out. -/
theorem wignerSixJ_distinct_spins : wignerSixJ ![1, 1 / 2, 3 / 2, 1 / 2, 1, 0] = -(√6)⁻¹ := by
  rw [← wignerSixJ_distinct]
  congr 1
  funext i
  fin_cases i <;> simp [spins]

/-- `{1/2 1/2 0; 1/2 1/2 0}_4 = -1/√2`, the spins written out. -/
theorem unitarySixJ_half_spins :
    unitarySixJ 4 ![1 / 2, 1 / 2, 0, 1 / 2, 1 / 2, 0] = -(√2)⁻¹ := by
  rw [← unitarySixJ_half_half_zero]
  congr 1
  funext i
  fin_cases i <;> simp [spins]

/-- `{1 1/2 3/2; 1/2 1 0}_6 = -1/√([3] [2])`, the spins written out: it is not zero. -/
theorem unitarySixJ_distinct_ne_zero :
    unitarySixJ 6 ![1, 1 / 2, 3 / 2, 1 / 2, 1, 0] ≠ 0 := by
  have hpos : ∀ n ≤ 4, 0 < sineFactorial 6 n := fun n hn => by
    refine Finset.prod_pos fun m hm => div_pos ?_ ?_
    · have hm' : m + 1 ≤ 5 := by simp at hm; omega
      have := sin_pi_div_nat_pos (n := 6) (Nat.succ_pos m) (by omega)
      rwa [show Real.pi * ((m : ℝ) + 1) / ((6 : ℕ) : ℝ) =
        ((m.succ : ℕ) : ℝ) * (Real.pi / ((6 : ℕ) : ℝ)) by push_cast; ring]
    · simpa using sin_pi_div_nat_pos (n := 6) Nat.one_pos (by norm_num)
  have hsp : (![1, 1 / 2, 3 / 2, 1 / 2, 1, 0] : Fin 6 → ℚ) = spins 2 1 3 1 2 0 := by
    funext i
    fin_cases i <;> simp [spins]
  rw [hsp, unitarySixJ, racahFormula_spins]
  norm_num [triangleRoot]
  have h0 := hpos 0 (by norm_num); have h1 := hpos 1 (by norm_num)
  have h2 := hpos 2 (by norm_num); have h3 := hpos 3 (by norm_num); have h4 := hpos 4 (by norm_num)
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, h4.ne', ⟨⟨h0.ne', h1.ne'⟩, h2.ne'⟩, h0.ne'⟩ <;>
    exact (Real.sqrt_pos.2 (by positivity)).ne'

/-- `{1/2 1/2 0; 1/2 1/2 1} = 1/2`, the spins written out. -/
theorem wignerSixJ_mixed_spins : wignerSixJ ![1 / 2, 1 / 2, 0, 1 / 2, 1 / 2, 1] = 1 / 2 := by
  have hsp : (![1 / 2, 1 / 2, 0, 1 / 2, 1 / 2, 1] : Fin 6 → ℚ) = spins 1 1 0 1 1 2 := by
    funext i
    fin_cases i <;> simp [spins]
  rw [hsp, wignerSixJ, racahFormula_spins]
  norm_num [triangleRoot, Nat.factorial]
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h6 := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  field_simp
  nlinarith

/-- `{1/2 1/2 0; 1/2 1/2 1}_6 = 1/[2] = 1/√3`, the spins written out. -/
theorem unitarySixJ_mixed_spins :
    unitarySixJ 6 ![1 / 2, 1 / 2, 0, 1 / 2, 1 / 2, 1] = (√3)⁻¹ := by
  have hsp : (![1 / 2, 1 / 2, 0, 1 / 2, 1 / 2, 1] : Fin 6 → ℚ) = spins 1 1 0 1 1 2 := by
    funext i
    fin_cases i <;> simp [spins]
  obtain ⟨h0, h1, h2⟩ := sineFactorial_small (r := 6) (by norm_num)
  rw [show Real.pi / ((6 : ℕ) : ℝ) = Real.pi / 6 by norm_num, Real.cos_pi_div_six] at h2
  have h3 : sineFactorial 6 3 = 2 * √3 := by
    rw [sineFactorial, prod_range_succ, ← sineFactorial, h2]
    rw [show Real.pi * (((2 : ℕ) : ℝ) + 1) / ((6 : ℕ) : ℝ) = Real.pi / 2 by push_cast; ring,
      show Real.pi / ((6 : ℕ) : ℝ) = Real.pi / 6 by norm_num, Real.sin_pi_div_two,
      Real.sin_pi_div_six]
    ring
  rw [hsp, unitarySixJ, racahFormula_spins]
  norm_num [triangleRoot, h0, h1, h2, h3]
  have h4 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h7 := Real.sq_sqrt (Real.sqrt_nonneg (3 : ℝ))
  field_simp
  rw [show √√3 ^ 4 = (√√3 ^ 2) ^ 2 by ring, h7, h4, h5]
  norm_num

/-! ### Comparison with the complex normalisation -/

/-- Racah's formula in a real factorial is the spin symbol at a unit whose factorials it gives,
up to the power of `i`, as long as the radicands are not negative. -/
theorem spinSixJSymbol_eq (v : ℂˣ) (g : ℕ → ℝ) (hg : ∀ n, balancedFactorial v n = (g n : ℂ))
    (N : ℕ) (hnn : ∀ n ≤ N, 0 ≤ g n) (a b c d e f : ℕ)
    (hN : ∀ s ∈ [a + b + c, a + e + f, d + b + f, d + e + c], s / 2 + 1 ≤ N) :
    spinSixJSymbol v ((a : ℚ) / 2) ((b : ℚ) / 2) ((c : ℚ) / 2) ((d : ℚ) / 2) ((e : ℚ) / 2)
        ((f : ℚ) / 2) =
      Complex.I ^ (-((a + b + c + d + e + f : ℕ) : ℤ)) *
        (racahFormula g (spins a b c d e f) : ℂ) := by
  have htri : ∀ x y w : ℕ, (x + y + w) / 2 + 1 ≤ N →
      spinTriangleCoefficient v ((x : ℚ) / 2) ((y : ℚ) / 2) ((w : ℚ) / 2) =
        (triangleRoot g x y w : ℂ) := by
    intro x y w h
    rw [spinTriangleCoefficient, floor_half_add_sub, floor_half_add_sub, floor_half_add_sub,
      floor_sum_three, hg, hg, hg, hg, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_div, triangleRoot, Real.sqrt_eq_rpow, Complex.ofReal_cpow]
    · norm_num
    · refine div_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_ <;> exact hnn _ (by omega)
  have k1 := hN (a + b + c) (by simp)
  have k2 := hN (a + e + f) (by simp)
  have k3 := hN (d + b + f) (by simp)
  have k4 := hN (d + e + c) (by simp)
  have hfl : ∀ x : ℕ, ⌊(2 : ℚ) * ((x : ℚ) / 2)⌋₊ = x := fun x => by
    rw [show (2 : ℚ) * ((x : ℚ) / 2) = x by ring, Nat.floor_natCast]
  have hI : ⌊(2 : ℚ) * ((a : ℚ) / 2 + (b : ℚ) / 2 + (c : ℚ) / 2 + (d : ℚ) / 2 + (e : ℚ) / 2 +
      (f : ℚ) / 2)⌋ = ((a + b + c + d + e + f : ℕ) : ℤ) := by
    rw [show (2 : ℚ) * ((a : ℚ) / 2 + (b : ℚ) / 2 + (c : ℚ) / 2 + (d : ℚ) / 2 + (e : ℚ) / 2 +
      (f : ℚ) / 2) = ((a + b + c + d + e + f : ℕ) : ℚ) by push_cast; ring, Int.floor_natCast]
  rw [spinSixJSymbol, htri a b c k1, htri a e f k2, htri d b f k3, htri d e c k4,
    racahFormula_spins, hfl, hfl, hfl, hfl, hfl, hfl, hI]
  simp only [sixJSymbol, racahSum, racahFaceSum, racahQuadSum, Fin.prod_univ_four,
    Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hg]
  push_cast
  rw [show b + d + f = d + b + f by omega, show c + d + e = d + e + c by omega]
  ring

/-- At `q^{1/2} = 1` the spin symbol is the Wigner symbol times `i^{-2 ∑ j}`. -/
theorem spinSixJSymbol_one (a b c d e f : ℕ) :
    spinSixJSymbol 1 ((a : ℚ) / 2) ((b : ℚ) / 2) ((c : ℚ) / 2) ((d : ℚ) / 2) ((e : ℚ) / 2)
        ((f : ℚ) / 2) =
      Complex.I ^ (-((a + b + c + d + e + f : ℕ) : ℤ)) * (wignerSixJ (spins a b c d e f) : ℂ) :=
  spinSixJSymbol_eq 1 _
    (fun n => by rw [balancedFactorial_eq_qFactorial, qFactorial_one_unit]; push_cast; rfl)
    (a + b + c + d + e + f + 1) (fun n _ => Nat.cast_nonneg _) a b c d e f
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro s (rfl | rfl | rfl | rfl) <;> omega)

/-- The quantum factorial at `e^{π i / r}` is the factorial of the quotients of sines. -/
theorem balancedFactorial_halfRoot {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    balancedFactorial (Units.mk0 (halfRoot r) (halfRoot_ne_zero r)) n =
      (sineFactorial r n : ℂ) := by
  rw [sineFactorial, Complex.ofReal_prod, balancedFactorial]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := sub_inv_mul_balancedInt_eq_zpow_sub (Units.mk0 (halfRoot r) (halfRoot_ne_zero r))
    ((i : ℤ) + 1)
  have hq := quantumQuotient_halfRoot (n := r) (i + 1)
  rw [quantumQuotient] at hq
  rw [show Real.pi * ((i : ℝ) + 1) / r = ((i + 1 : ℕ) : ℝ) * (Real.pi / r) by push_cast; ring,
    ← hq, eq_div_iff (halfRoot_sub_inv_ne_zero hr), mul_comm]
  simp only [Units.val_mk0] at h
  rw [h, zpow_neg, show ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]

/-- The quantum factorial is not negative up to `r`. -/
theorem sineFactorial_nonneg {r n : ℕ} (hn : n ≤ r) : 0 ≤ sineFactorial r n := by
  refine Finset.prod_nonneg fun m hm => ?_
  have hm' : m + 1 ≤ r := by simp at hm; omega
  have h1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  refine div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)
    (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (div_le_self Real.pi_pos.le h1))
  rw [div_le_iff₀ (by linarith)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm') Real.pi_pos.le

/-- For an `r`-admissible 6-tuple the spin symbol at `q^{1/2} = e^{π i / r}` is the unitary symbol
times `i^{-2 ∑ j}`. -/
theorem spinSixJSymbol_halfRoot {r : ℕ} (hr : 3 ≤ r) (a b c d e f : ℕ)
    (h : TuraevViro.HalfInteger.IsAdmissibleSixTuple r ((a : ℚ) / 2) ((b : ℚ) / 2) ((c : ℚ) / 2)
      ((d : ℚ) / 2) ((e : ℚ) / 2) ((f : ℚ) / 2)) :
    spinSixJSymbol (Units.mk0 (halfRoot r) (halfRoot_ne_zero r)) ((a : ℚ) / 2) ((b : ℚ) / 2)
        ((c : ℚ) / 2) ((d : ℚ) / 2) ((e : ℚ) / 2) ((f : ℚ) / 2) =
      Complex.I ^ (-((a + b + c + d + e + f : ℕ) : ℤ)) *
        (unitarySixJ r (spins a b c d e f) : ℂ) := by
  refine spinSixJSymbol_eq _ _ (balancedFactorial_halfRoot (by omega)) r
    (fun n hn => sineFactorial_nonneg hn) a b c d e f ?_
  obtain ⟨h1, h2, h3, h4⟩ := h
  have key : ∀ x y w : ℕ, (x : ℚ) / 2 + (y : ℚ) / 2 + (w : ℚ) / 2 ≤ (r : ℚ) - 2 →
      (x + y + w) / 2 + 1 ≤ r := by
    intro x y w hxyw
    have : ((x + y + w : ℕ) : ℚ) + 4 ≤ ((2 * r : ℕ) : ℚ) := by push_cast; linarith
    have : x + y + w + 4 ≤ 2 * r := by exact_mod_cast this
    omega
  have e2 := key b d f h2.2.2.2
  have e4 := key c d e h4.2.2.2
  have e1 := key a b c h1.2.2.2
  have e3 := key a e f h3.2.2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro s (rfl | rfl | rfl | rfl) <;> omega

/-- The symbol of Costantino at `q^{1/2} = e^{π i / r}` is the unitary one times `i^{-2 ∑ j}`. -/
theorem racahFunction_halfRoot {r : ℕ} (hr : 3 ≤ r) (a b c d e f : ℕ)
    (h : TuraevViro.HalfInteger.IsAdmissibleSixTuple r ((a : ℚ) / 2) ((b : ℚ) / 2) ((c : ℚ) / 2)
      ((d : ℚ) / 2) ((e : ℚ) / 2) ((f : ℚ) / 2))
    (h' : IsAdmissibleSpinTuple (spins a b c d e f)) :
    racahFunction (spins a b c d e f) (halfRoot r) =
      Complex.I ^ (-((a + b + c + d + e + f : ℕ) : ℤ)) *
        (unitarySixJ r (spins a b c d e f) : ℂ) := by
  rw [FurtherTheory.racahFunction_eq_spinSixJSymbol h' (halfRoot_ne_zero r)]
  exact spinSixJSymbol_halfRoot hr a b c d e f h

/-- The symbols of an admissible 6-tuple are covered by the comparison. -/
theorem spinSixJSymbol_one_of_admissible {j : Fin 6 → ℚ} (hj : IsAdmissibleSpinTuple j) :
    ‖spinSixJSymbol 1 (j 0) (j 1) (j 2) (j 3) (j 4) (j 5)‖ = |wignerSixJ j| := by
  obtain ⟨a, b, c, d, e, f, rfl⟩ := exists_spins hj
  simp only [spins, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [spinSixJSymbol_one, norm_mul, norm_zpow, Complex.norm_I, one_zpow, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  rfl

/-- A 6-tuple that is not admissible: `1, 1, 3` breaks a triangle inequality. -/
theorem not_isAdmissibleSpinTuple : ¬ IsAdmissibleSpinTuple (spins 2 2 6 2 2 2) := by
  rintro ⟨⟨-, h, -⟩, -⟩
  simp [spins] at h
  norm_num at h

end QuantumGroup.UnitarySixJSanity

end

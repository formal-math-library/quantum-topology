/-
Tests for Lisca's family of fractions.
-/
import Canon.Published3.Lisca.LinearLattice.Sanity
import Canon.Published3.Lisca.RibbonFamily
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.GCD

/-!
# Tests for Lisca's family of fractions

The numerators of the family are squares, so `5 / 2` does not belong to it.  The members with the
numerators `9`, `16`, `36` and `100` are listed.
-/

namespace Published3

namespace Lisca

namespace RibbonFamilySanity

/-- Property. The members `p / q` of the family are in lowest terms with `p > q > 0`, and `p` is a
square. -/
theorem ribbonFamily_isSquare {p q : ℤ} (h : RibbonFamily p q) :
    0 < q ∧ q < p ∧ IsCoprime p q ∧ IsSquare p := by
  induction h with
  | initial h =>
    obtain ⟨h1, h2, h3, m, -, -, rfl, -⟩ := h
    exact ⟨h1, h2, h3, m, sq m⟩
  | complement _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨by omega, by omega, ?_, h4⟩
    have := h3.neg_right.add_mul_left_right 1
    rwa [mul_one, neg_add_eq_sub] at this
  | @inverse q q' _ h0 h1 h2 ih =>
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 h2
    exact ⟨h0, h1, ⟨k, q, by linarith⟩, ih.2.2.2⟩

/-- Non-example. The fraction `5 / 2` of the figure eight knot does not belong to the family. -/
theorem not_ribbonFamily_five_two : ¬ RibbonFamily 5 2 := by
  intro h
  obtain ⟨x, hx⟩ := (ribbonFamily_isSquare h).2.2.2
  have h1 : x < 3 := by nlinarith
  have h2 : -3 < x := by nlinarith
  interval_cases x <;> omega

/-- Value. The members of the family with the numerator `9`; an even `d` would add `8 = 2 (3 + 1)`.
-/
theorem ribbonFamily_nine (q : ℤ) : RibbonFamily 9 q ↔ q = 2 ∨ q = 4 ∨ q = 5 ∨ q = 7 := by
  constructor
  · intro h
    induction h with
    | initial h =>
      obtain ⟨h1, h2, -, m, ε, hm, h3, hε, h⟩ := h
      obtain rfl : m = 3 := by nlinarith
      rcases h with ⟨k, hk, hkm, -, rfl⟩ | ⟨d, hd, hdvd, rfl⟩ | ⟨d, hd, hodd, hdvd, rfl⟩
      · interval_cases k <;> omega
      · rcases hε with rfl | rfl <;>
        · have := Int.le_of_dvd (by norm_num) hdvd
          interval_cases d <;> omega
      · obtain ⟨e, rfl⟩ := hodd
        rcases hε with rfl | rfl <;>
        · have := Int.le_of_dvd (by norm_num) hdvd
          omega
    | complement _ ih => omega
    | inverse _ h0 h1 h2 ih =>
      rw [Int.ModEq] at h2
      rcases ih with rfl | rfl | rfl | rfl <;> omega
  · have hi : ∀ k ε : ℤ, 0 < k → k < 3 → Int.gcd 3 k = 1 → Int.gcd 9 (3 * k + ε) = 1 →
        (ε = 1 ∨ ε = -1) → RibbonFamily 9 (3 * k + ε) := fun k ε h0 h1 h2 h3 h4 =>
      .initial ⟨by omega, by omega, Int.isCoprime_iff_gcd_eq_one.2 h3, 3, ε, by norm_num,
        by norm_num, h4, Or.inl ⟨k, h0, h1, Or.inl (Int.isCoprime_iff_gcd_eq_one.2 h2), rfl⟩⟩
    rintro (rfl | rfl | rfl | rfl)
    · exact hi 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl)
    · exact hi 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
    · exact hi 2 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl)
    · exact hi 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)

/-- Value. The members of the family with the numerator `16`. -/
theorem ribbonFamily_sixteen (q : ℤ) :
    RibbonFamily 16 q ↔ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 9 ∨ q = 11 ∨ q = 13 := by
  constructor
  · intro h
    induction h with
    | initial h =>
      obtain ⟨h1, h2, -, m, ε, hm, h3, hε, h⟩ := h
      obtain rfl : m = 4 := by nlinarith
      rcases h with ⟨k, hk, hkm, -, rfl⟩ | ⟨d, hd, hdvd, rfl⟩ | ⟨d, hd, -, hdvd, rfl⟩
      · interval_cases k <;> omega
      all_goals
        rcases hε with rfl | rfl <;>
        · have := Int.le_of_dvd (by norm_num) hdvd
          interval_cases d <;> omega
    | complement _ ih => omega
    | inverse _ h0 h1 h2 ih =>
      rw [Int.ModEq] at h2
      rcases ih with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hi : ∀ k ε : ℤ, 0 < k → k < 4 → Int.gcd 4 k = 1 → Int.gcd 16 (4 * k + ε) = 1 →
        (ε = 1 ∨ ε = -1) → RibbonFamily 16 (4 * k + ε) := fun k ε h0 h1 h2 h3 h4 =>
      .initial ⟨by omega, by omega, Int.isCoprime_iff_gcd_eq_one.2 h3, 4, ε, by norm_num,
        by norm_num, h4, Or.inl ⟨k, h0, h1, Or.inl (Int.isCoprime_iff_gcd_eq_one.2 h2), rfl⟩⟩
    have h9 : RibbonFamily 16 9 := .initial ⟨by norm_num, by norm_num,
      Int.isCoprime_iff_gcd_eq_one.2 (by norm_num), 4, -1, by norm_num, by norm_num, Or.inr rfl,
        Or.inr (Or.inl ⟨3, by norm_num, by norm_num, by norm_num⟩)⟩
    rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact hi 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl)
    · exact hi 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
    · exact h9.complement
    · exact h9
    · exact hi 3 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl)
    · exact hi 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)

/-- Value. The members of the family with the numerator `36`.  The denominators `11`, `13`, `23` and
`25` come from the third type, `25 = 5 (6 - 1)`. -/
theorem ribbonFamily_thirty_six (q : ℤ) : RibbonFamily 36 q ↔
    q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 23 ∨ q = 25 ∨ q = 29 ∨ q = 31 := by
  constructor
  · intro h
    induction h with
    | initial h =>
      obtain ⟨h1, h2, -, m, ε, hm, h3, hε, h⟩ := h
      obtain rfl : m = 6 := by nlinarith
      rcases h with ⟨k, hk, hkm, hc, rfl⟩ | ⟨d, hd, hdvd, rfl⟩ | ⟨d, hd, -, hdvd, rfl⟩
      · rw [Int.isCoprime_iff_gcd_eq_one] at hc
        interval_cases k <;> first | omega | norm_num at hc
      all_goals
        rcases hε with rfl | rfl <;>
        · have := Int.le_of_dvd (by norm_num) hdvd
          interval_cases d <;> omega
    | complement _ ih => omega
    | inverse _ h0 h1 h2 ih =>
      rw [Int.ModEq] at h2
      rcases ih with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hi : ∀ k ε : ℤ, 0 < k → k < 6 → Int.gcd 6 k = 1 → Int.gcd 36 (6 * k + ε) = 1 →
        (ε = 1 ∨ ε = -1) → RibbonFamily 36 (6 * k + ε) := fun k ε h0 h1 h2 h3 h4 =>
      .initial ⟨by omega, by omega, Int.isCoprime_iff_gcd_eq_one.2 h3, 6, ε, by norm_num,
        by norm_num, h4, Or.inl ⟨k, h0, h1, Or.inl (Int.isCoprime_iff_gcd_eq_one.2 h2), rfl⟩⟩
    have h25 : RibbonFamily 36 25 := .initial ⟨by norm_num, by norm_num,
      Int.isCoprime_iff_gcd_eq_one.2 (by norm_num), 6, -1, by norm_num, by norm_num, Or.inr rfl,
        Or.inr (Or.inr ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩)⟩
    have h13 : RibbonFamily 36 13 := h25.inverse (by norm_num) (by norm_num) (by decide)
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact hi 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl)
    · exact hi 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
    · exact h25.complement
    · exact h13
    · exact h13.complement
    · exact h25
    · exact hi 5 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl)
    · exact hi 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)

/-- The denominators of the members of the family with the numerator `100`. -/
def hundred : Finset ℤ :=
  {9, 11, 19, 21, 27, 29, 31, 37, 39, 41, 59, 61, 63, 69, 71, 73, 79, 81, 89, 91}

/-- Value. The members of the family with the numerator `100`.  The denominators `39 = 10 * 4 - 1`,
`41 = 10 * 4 + 1`, `59 = 10 * 6 - 1` and `61 = 10 * 6 + 1` come from numbers `k` that have the
greatest common divisor `2` with `10`. -/
theorem ribbonFamily_hundred (q : ℤ) : RibbonFamily 100 q ↔ q ∈ hundred := by
  constructor
  · intro h
    induction h with
    | initial h =>
      obtain ⟨h1, h2, -, m, ε, hm, h3, hε, h⟩ := h
      obtain rfl : m = 10 := by nlinarith
      rcases h with ⟨k, hk, hkm, hc, rfl⟩ | ⟨d, hd, hdvd, rfl⟩ | ⟨d, hd, -, hdvd, rfl⟩
      · rw [Int.isCoprime_iff_gcd_eq_one] at hc
        rcases hε with rfl | rfl <;> interval_cases k <;> first | decide | norm_num at hc
      all_goals
        rcases hε with rfl | rfl <;>
        · have := Int.le_of_dvd (by norm_num) hdvd
          interval_cases d <;> first | omega | decide
    | @complement q _ ih =>
      have h3 : ∀ q ∈ hundred, 100 - q ∈ hundred := by decide
      exact h3 q ih
    | @inverse q q' _ h0 h1 h2 ih =>
      have h3 : ∀ q ∈ hundred, ∀ q' ∈ Finset.Ioo (0 : ℤ) 100, q * q' % 100 = 1 → q' ∈ hundred := by
        decide +kernel
      exact h3 q ih q' (Finset.mem_Ioo.2 ⟨h0, h1⟩) h2
  · intro hq
    have h27 : RibbonFamily 100 27 := .initial ⟨by norm_num, by norm_num,
      Int.isCoprime_iff_gcd_eq_one.2 (by norm_num), 10, -1, by norm_num, by norm_num, Or.inr rfl,
        Or.inr (Or.inl ⟨3, by norm_num, by norm_num, by norm_num⟩)⟩
    have h63 : RibbonFamily 100 63 := h27.inverse (by norm_num) (by norm_num) (by decide)
    have h1 : ∀ q ∈ hundred, q = 27 ∨ q = 100 - 27 ∨ q = 63 ∨ q = 100 - 63 ∨
        0 < (q + 1) / 10 ∧ (q + 1) / 10 < 10 ∧
          (Int.gcd 10 ((q + 1) / 10) = 1 ∨ Int.gcd 10 ((q + 1) / 10) = 2) ∧
          Int.gcd 100 q = 1 ∧ (q - 10 * ((q + 1) / 10) = 1 ∨ q - 10 * ((q + 1) / 10) = -1) := by
      decide +kernel
    obtain rfl | rfl | rfl | rfl | ⟨h2, h3, h4, h5, h6⟩ := h1 q hq
    · exact h27
    · exact h27.complement
    · exact h63
    · exact h63.complement
    · exact .initial ⟨by omega, by omega, Int.isCoprime_iff_gcd_eq_one.2 h5, 10, _, by norm_num,
        by norm_num, h6, Or.inl ⟨(q + 1) / 10, h2, h3,
          h4.imp_left Int.isCoprime_iff_gcd_eq_one.2, by ring⟩⟩

/-- A linear lattice embeds in the standard lattice if its generators go to vectors with the same
inner products. -/
theorem embedsInStandard_of_mul_transpose {n m : ℕ} {a : Fin n → ℤ} (ha : ∀ i, 2 ≤ a i)
    {V : Matrix (Fin n) (Fin m) ℤ} (hV : V * V.transpose = linearLattice a) :
    EmbedsInStandard (linearLattice a) m := by
  have h (x y : Fin n → ℤ) :
      Matrix.vecMul x V ⬝ᵥ Matrix.vecMul y V = x ⬝ᵥ (linearLattice a).mulVec y := by
    rw [← hV, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
  refine ⟨V.vecMulLinear.toAddMonoidHom, (injective_iff_map_eq_zero _).2 fun x hx => ?_, h⟩
  by_contra h0
  have h1 := LinearLatticeSanity.linearLattice_pos ha h0
  have h2 : Matrix.vecMul x V = 0 := hx
  rw [← h, h2, zero_dotProduct] at h1
  exact lt_irrefl _ h1

/-- The lens space `L(100, 39)` meets the condition of the source for bounding a rational ball: the
linear lattices of `100 / 39` and of `100 / 61` embed in the standard lattices of the same rank.  So
`100 / 39` must be in the family. -/
theorem embedsInStandard_hundred :
    (negContFrac [3, 3, 2, 2, 4, 2] = 100 / 39 ∧
      EmbedsInStandard (linearLattice ![3, 3, 2, 2, 4, 2]) 6) ∧
    negContFrac [2, 3, 5, 2, 3] = 100 / 61 ∧
      EmbedsInStandard (linearLattice ![2, 3, 5, 2, 3]) 5 := by
  refine ⟨⟨?_, embedsInStandard_of_mul_transpose (V := !![1, 1, 1, 0, 0, 0; -1, 0, 0, 1, 1, 0;
    0, 0, 0, -1, 0, 1; 0, 0, 0, 1, -1, 0; -1, 0, 1, -1, 0, -1; 0, 1, -1, 0, 0, 0]) (by decide) ?_⟩,
    ?_, embedsInStandard_of_mul_transpose (V := !![1, 1, 0, 0, 0; -1, 0, 1, 1, 0; 0, 0, -1, 0, 2;
    0, 0, 1, -1, 0; 1, -1, 0, 1, 0]) (by decide) ?_⟩
  · norm_num [negContFrac, Plumbing.chainFraction, Plumbing.chainPair]
  · ext i j
    rw [LinearLatticeSanity.linearLattice_apply]
    revert i j
    decide
  · norm_num [negContFrac, Plumbing.chainFraction, Plumbing.chainPair]
  · ext i j
    rw [LinearLatticeSanity.linearLattice_apply]
    revert i j
    decide

end RibbonFamilySanity

end Lisca

end Published3

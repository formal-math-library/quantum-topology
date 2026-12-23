/-
Tests for the signature defects of a lens space.
-/
import Canon.Lemmas.Links3.NumberTheory.CotangentSums
import Canon.Published3.Manifold3.LensSpaceDefect
import Canon.Published3.NumberTheory.DedekindRademacherSum

/-!
# Tests for `Published3.lensSpaceDefect`

* The defects are rational: they are differences of Dedekind–Rademacher sums.
* The defects of `L(p, 1)` agree with their definition by a branched cover, the cover of the disc
  bundle of Euler number `-p` over the sphere by the one of Euler number `-1`.
* The sum over all characters, the total Casson–Gordon invariant, is `4 p s(q, p)`.
* For the double branched covers `L(9, 2)` and `L(25, 2)` of the twist knots `K_2` and `K_6` the
  defect at the characters of order `3` and `5` is `1` and `3`.
-/

namespace Published3

namespace LensSpaceDefectSanity

open Finset

/-- **The defects are differences of Dedekind–Rademacher sums.** -/
theorem lensSpaceDefect_eq {p : ℕ} {q : ℤ} (hp : 0 < p) (hq : IsCoprime q (p : ℤ)) (k : ℤ) :
    lensSpaceDefect p q k =
      ((4 * (dedekindSum q p - dedekindRademacherSum q p ((k : ℚ) / p) 0) : ℚ) : ℝ) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have h1 : dedekindRademacherSum q p ((k : ℚ) / p) 0 = ∑ s ∈ range p,
      Int.sawtooth ((s : ℚ) / p) * Int.sawtooth (((q * s + k : ℤ) : ℚ) / p) := by
    refine sum_congr rfl fun s _ => ?_
    rw [add_zero, mul_comm, sawtooth, sawtooth, ← mul_div_assoc, ← add_div]
    push_cast
    rfl
  rw [lensSpaceDefect, sum_cot_mul_cot_mul_sin_sq hp hq k, h1, Rat.cast_mul, ← mul_assoc]
  congr 1
  field_simp
  norm_num

/-- **The lens spaces `L(p, 1)`**: the disc bundle of Euler number `-1` over the sphere is a
`p`-fold cyclic cover of the one of Euler number `-p`, branched along the zero section; it has the
signature `-1` at the trivial character and `0` at the others, so that the defect is
`-1 + 2 p k (p - k) / p²`. -/
theorem lensSpaceDefect_one {p k : ℕ} (hk : 0 < k) (hkp : k < p) :
    lensSpaceDefect p 1 k = -1 + 2 * p * (k * (p - k)) / p ^ 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + k := ⟨p - k, by omega⟩
  have hn : 0 < n := by omega
  set P : ℚ := ((n + k : ℕ) : ℚ) with hP
  have hP0 : P ≠ 0 := by positivity
  have hPk : P = n + k := by push_cast [hP]; ring
  have e1 (m : ℕ) : ∑ s ∈ range m, (s : ℚ) = m * (m - 1) / 2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  have e2 (m : ℕ) : ∑ s ∈ range m, (s : ℚ) ^ 2 = m * (m - 1) * (2 * m - 1) / 6 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  have e3 (m : ℕ) (a b c d : ℚ) (hm : 0 < m) :
      ∑ s ∈ range m, (a * s ^ 2 + b * s + c + if s = 0 then d else 0) =
        a * (m * (m - 1) * (2 * m - 1) / 6) + b * (m * (m - 1) / 2) + m * c + d := by
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, e1, e2, sum_const,
      card_range, nsmul_eq_mul, sum_ite_eq' (range m) 0, if_pos (mem_range.2 hm)]
  have h0 (r : ℕ) (h : r < n + k) :
      Int.sawtooth (r / P) = r / P - 1 / 2 + if r = 0 then 1 / 2 else 0 :=
    Checks.DedekindSymbol.sawtooth_natCast_div h
  have hA : dedekindSum 1 (n + k) = ∑ s ∈ range (n + k),
      (1 / P ^ 2 * s ^ 2 + -1 / P * s + 1 / 4 + if s = 0 then -1 / 4 else 0) := by
    rw [dedekindSum_eq_sum_range_residues]
    refine sum_congr rfl fun s hs => ?_
    rw [one_mul, Int.cast_natCast, h0 s (mem_range.1 hs)]
    split_ifs with h
    · subst h
      norm_num
    · field_simp
      ring
  have hB : dedekindRademacherSum 1 (n + k) (k / P) 0 = ∑ s ∈ range n,
      (1 / P ^ 2 * s ^ 2 + (k / P ^ 2 - 1 / P) * s + (1 / 4 - k / (2 * P)) +
        if s = 0 then (k / P - 1 / 2) / 2 else 0) + ∑ s ∈ range k,
      (1 / P ^ 2 * s ^ 2 + (n / P ^ 2 - 1 / P) * s + (1 / 4 - n / (2 * P)) +
        if s = 0 then (n / P - 1 / 2) / 2 else 0) := by
    rw [dedekindRademacherSum, sum_range_add]
    congr 1 <;> refine sum_congr rfl fun s hs => ?_ <;> have hs' := mem_range.1 hs
    · have h1 : (1 : ℤ) * ((s + 0) / P) + k / P = ((s + k : ℕ) : ℚ) / P := by
        push_cast
        ring
      rw [h1, add_zero, sawtooth, sawtooth, h0 s (by omega), h0 (s + k) (by omega),
        if_neg (show s + k ≠ 0 by omega)]
      split_ifs with h
      · subst h
        push_cast
        field_simp
        ring
      · push_cast
        field_simp
        ring
    · have h1 : (1 : ℤ) * ((((n + s : ℕ) : ℚ) + 0) / P) + k / P = s / P + 1 := by
        field_simp
        push_cast [hPk]
        ring
      have h2 (x : ℚ) : Int.sawtooth (x + 1) = Int.sawtooth x := by simp [Int.sawtooth]
      rw [h1, add_zero, sawtooth, sawtooth, h2, h0 s (by omega), h0 (n + s) (by omega),
        if_neg (show n + s ≠ 0 by omega)]
      split_ifs with h
      · subst h
        push_cast
        field_simp
        ring
      · push_cast
        field_simp
        ring
  rw [lensSpaceDefect_eq (by omega) isCoprime_one_left]
  have key : 4 * (dedekindSum 1 (n + k) - dedekindRademacherSum 1 (n + k) (k / P) 0) =
      -1 + 2 * P * (k * (P - k)) / P ^ 2 := by
    rw [hA, hB, e3 _ _ _ _ _ (by omega), e3 _ _ _ _ _ hn, e3 _ _ _ _ _ hk, ← hP]
    field_simp
    rw [hPk]
    ring
  rw [Int.cast_natCast, ← hP, key]
  push_cast [hP]
  rfl

/-- **The total invariant**: the defects of `L(p, q)` at all characters have the sum `4 p s(q, p)`.
-/
theorem sum_lensSpaceDefect {p : ℕ} {q : ℤ} (hp : 0 < p) (hq : IsCoprime q (p : ℤ)) :
    ∑ k ∈ range p, lensSpaceDefect p q k = 4 * p * (dedekindSum q p : ℝ) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hsin : ∀ l ∈ Ico 1 p, ∑ k ∈ range p, Real.sin (l * k * Real.pi / p) ^ 2 = p / 2 := by
    intro l hl
    obtain ⟨hl1, hlp⟩ := mem_Ico.1 hl
    have hζ := Complex.isPrimitiveRoot_exp p hp.ne'
    have h1 : Complex.exp (2 * Real.pi * Complex.I / p) ^ l ≠ 1 := fun h =>
      hlp.not_ge (Nat.le_of_dvd hl1 (hζ.dvd_of_pow_eq_one l h))
    have h2 : ∑ k ∈ range p, (Complex.exp (2 * Real.pi * Complex.I / p) ^ l) ^ k = 0 := by
      rw [geom_sum_eq h1, ← pow_mul, mul_comm l p, pow_mul, hζ.pow_eq_one, one_pow, sub_self, zero_div]
    have h3 (k : ℕ) : ((Complex.exp (2 * Real.pi * Complex.I / p) ^ l) ^ k).re =
        Real.cos (2 * (l * k * Real.pi / p)) := by
      have h : ((l * k : ℕ) : ℂ) * (2 * Real.pi * Complex.I / p) =
          ((2 * (l * k * Real.pi / p) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [← pow_mul, ← Complex.exp_nat_mul, h, Complex.exp_ofReal_mul_I_re]
    have h4 := congrArg Complex.re h2
    rw [Complex.re_sum] at h4
    simp only [h3, Complex.zero_re] at h4
    simp only [Real.sin_sq_eq_half_sub, sum_sub_distrib, ← sum_div, h4, sum_const, card_range,
      nsmul_eq_mul]
    ring
  have hd := Checks.DedekindSymbol.dedekindSum_eq_sum_cot hp hq
  rw [one_div_mul_eq_div, eq_div_iff (mul_ne_zero four_ne_zero hp0)] at hd
  simp only [lensSpaceDefect, ← mul_sum, Int.cast_natCast]
  rw [sum_comm, mul_comm (4 * (p : ℝ)), hd, mul_sum]
  refine sum_congr rfl fun l hl => ?_
  rw [← mul_sum, hsin l hl]
  field_simp

/-- **The application to twist knots**: the knot `K_2`, which is slice, and the knot `K_6`, which is
not, have the double branched covers `L(9, 2)` and `L(25, 2)`, up to orientation.  At a character of
order `3` or `5`, which vanishes on the subgroup of that order, the defects are `1` and `3`. -/
theorem lensSpaceDefect_twistKnots : lensSpaceDefect 9 2 3 = 1 ∧ lensSpaceDefect 25 2 5 = 3 := by
  constructor
  · rw [lensSpaceDefect_eq (by norm_num) (Int.isCoprime_iff_gcd_eq_one.2 rfl)]
    norm_num [dedekindSum, dedekindRademacherSum, sawtooth, Int.sawtooth, sum_Ico_eq_sum_range,
      sum_range_succ]
  · rw [lensSpaceDefect_eq (by norm_num) (Int.isCoprime_iff_gcd_eq_one.2 rfl)]
    norm_num [dedekindSum, dedekindRademacherSum, sawtooth, Int.sawtooth, sum_Ico_eq_sum_range,
      sum_range_succ]

/-- The numbering of the characters: the first one sends the generator of the rotations of `L(7, 2)`
to `exp (2πi/7)`, and the defect distinguishes it from its square. -/
theorem lensSpaceDefect_seven_two :
    lensSpaceDefect 7 2 1 = -1 / 7 ∧ lensSpaceDefect 7 2 2 = 3 / 7 := by
  constructor <;> rw [lensSpaceDefect_eq (by norm_num) (Int.isCoprime_iff_gcd_eq_one.2 rfl)] <;>
    norm_num [dedekindSum, dedekindRademacherSum, sawtooth, Int.sawtooth, sum_Ico_eq_sum_range,
      sum_range_succ]

end LensSpaceDefectSanity

end Published3

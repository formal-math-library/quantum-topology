import Canon.VolumeConjecture.Modularity.Proofs.Effective.GridCover

/-!
# The majorant of the potential on a plane

The majorant replaces the height
of a symbol where it is concave by its value on the real line, so it is convex along rays and
dominates the potential.  A predicate bounds the constants of a sum and a plane, so that their
packed compilation does not overflow.

## Main definitions

* `VolumeConjecture.ModularityAux.majorHeight`, `majorRate`: the majorant.
* `PlaneProgram.fits`: the data compile without overflow.

## Main results

* `VolumeConjecture.ModularityAux.re_potential_smul_sub_le_max`: on a segment from the real line
  the potential, less a linear function, is at most the greater of the majorant's values at the
  ends.
-/

open Finset VolumeConjecture.Expansion
open Complex (add_re add_im ofReal_re ofReal_im mul_re mul_im)

namespace VolumeConjecture.ModularityAux

/-- The height where it is convex, its value on the real line beyond. -/
noncomputable def majorHeight (a b : ℝ) : ℝ :=
  if a ≤ 1 / 2 then termHeight a b else termHeight a 0

/-- The majorant of the real part of the potential at `x + i y`. -/
noncomputable def majorRate {n : ℕ} (D : DilogData n) (x y : Fin n → ℝ) : ℝ :=
  ∑ j, |((D.term j).sign : ℝ)| * majorHeight
    (if (D.term j).sign ≤ 0 then (D.term j).realArg x else 1 - (D.term j).realArg x)
    ((D.term j).dir y) + D.slope x y

section Majorant

variable {n : ℕ} {D : DilogData n} {x y : Fin n → ℝ} {a s : ℝ}

/-- The height is at most the majorant. -/
theorem termHeight_le_majorHeight (ha : a ∈ Set.Icc (0 : ℝ) 1) (b : ℝ) :
    termHeight a b ≤ majorHeight a b := by
  rw [majorHeight]
  split_ifs with h
  · rfl
  have ha' : 1 - a ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [ha.2], by linarith⟩
  have ha'' : 1 - a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha'.1, by linarith [ha.1]⟩
  have hc := (convexOn_termHeight ha').2 (Set.mem_univ b) (Set.mem_univ (-b))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, termHeight_neg ha'', mul_neg, add_neg_cancel] at hc
  have h1 := termHeight_one_sub ha b
  have h2 := termHeight_one_sub ha 0
  linarith

/-- The majorant is convex along the ray through `b`. -/
theorem majorHeight_mul_le (ha : 0 ≤ a) (b : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    majorHeight a (s * b) ≤ (1 - s) * majorHeight a 0 + s * majorHeight a b := by
  rw [majorHeight, majorHeight, majorHeight]
  split_ifs with h
  · have := (convexOn_termHeight ⟨ha, h⟩).2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ b)
      (sub_nonneg.2 hs.2) hs.1 (by ring)
    simpa using this
  · linarith

/-- A symbol adds at most the majorant to the rate. -/
theorem neg_sign_mul_termHeight_le (σ : ℤ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (b : ℝ) :
    -((σ : ℝ) * termHeight a b) ≤
      |(σ : ℝ)| * majorHeight (if σ ≤ 0 then a else 1 - a) b := by
  split_ifs with h
  · rw [abs_of_nonpos (Int.cast_nonpos.2 h), neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonpos_left (termHeight_le_majorHeight ha b) (Int.cast_nonpos.2 h)
  · have hσ : (0 : ℝ) < σ := Int.cast_pos.2 (not_le.1 h)
    rw [abs_of_pos hσ, ← mul_neg, ← termHeight_one_sub ha b]
    exact mul_le_mul_of_nonneg_left
      (termHeight_le_majorHeight ⟨by linarith [ha.2], by linarith [ha.1]⟩ b) hσ.le

/-- On the real line the majorant is the real value. -/
theorem majorRate_zero (hx : ∀ j, (D.term j).realArg x ∈ Set.Icc (0 : ℝ) 1) :
    majorRate D x 0 = D.realValue x := by
  have h0 : D.slope x 0 = 0 := by simp [DilogData.slope, DilogTerm.dir]
  rw [majorRate, h0, add_zero, DilogData.realValue, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [show (D.term j).dir 0 = 0 by simp [DilogTerm.dir]]
  have hm : ∀ b : ℝ, majorHeight b 0 = termHeight b 0 := fun b => by
    rw [majorHeight]; split_ifs <;> rfl
  rw [hm]
  split_ifs with h
  · rw [abs_of_nonpos (Int.cast_nonpos.2 h), termHeight_zero_right, neg_mul]
  · rw [abs_of_pos (Int.cast_pos.2 (not_le.1 h)), termHeight_one_sub (hx j), mul_neg,
      termHeight_zero_right]

/-- On a segment from the real line the potential, less a linear function, is at most the greater
of the values of the majorant at the ends. -/
theorem re_potential_smul_sub_le_max (hx : ∀ j, (D.term j).realArg x ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (c : ℝ) :
    (D.potential (complexPoint x (s • y))).re - s * c ≤
      max (D.realValue x) (majorRate D x y - c) := by
  have hx' := fun j => Set.Ioo_subset_Icc_self (hx j)
  have hz : complexPoint x (s • y) ∈ D.domain := D.complexPoint_mem_domain hx _
  have hle : D.upperRate (complexPoint x (s • y)) ≤
      (1 - s) * majorRate D x 0 + s * majorRate D x y := by
    have hslope : D.slope x (s • y) = s * D.slope x y := by
      simp only [DilogData.slope, DilogTerm.dir_smul, Pi.smul_apply, smul_eq_mul]
      simp only [mul_sum, mul_sub, mul_add, mul_neg]
      congr 1
      · exact congrArg Neg.neg (sum_congr rfl fun j _ => by ring)
      · congr 1
        · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
        · exact sum_congr rfl fun i _ => by ring
    rw [DilogData.upperRate, ← sum_neg_distrib]
    simp only [DilogTerm.arg_complexPoint, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero, sub_zero,
      complexPoint_apply, DilogTerm.dir_smul, hslope]
    have hterm := fun j => (neg_sign_mul_termHeight_le (D.term j).sign (hx' j)
      (s * (D.term j).dir y)).trans (mul_le_mul_of_nonneg_left (majorHeight_mul_le
        (show (0 : ℝ) ≤ (if (D.term j).sign ≤ 0 then (D.term j).realArg x
            else 1 - (D.term j).realArg x) by
          split_ifs <;> linarith [(hx' j).1, (hx' j).2])
        ((D.term j).dir y) hs) (abs_nonneg _))
    refine (add_le_add (sum_le_sum fun j _ => hterm j) le_rfl).trans (le_of_eq ?_)
    have h0 : D.slope x 0 = 0 := by simp [DilogData.slope, DilogTerm.dir]
    have hd : ∀ j, (D.term j).dir 0 = 0 := fun j => by simp [DilogTerm.dir]
    simp only [majorRate, h0, hd, add_zero, mul_add, mul_sum, sum_add_distrib]
    rw [← add_assoc]
    congr 2 <;> exact sum_congr rfl fun j _ => by ring
  rw [D.upperRate_eq_re_potential hz, majorRate_zero hx'] at hle
  have h1 := mul_le_mul_of_nonneg_left (le_max_left (D.realValue x) (majorRate D x y - c))
    (sub_nonneg.2 hs.2)
  have h2 := mul_le_mul_of_nonneg_left (le_max_right (D.realValue x) (majorRate D x y - c)) hs.1
  linarith

/-- On a segment from the real line the potential is at most the greater of the values of the
majorant at the ends. -/
theorem re_potential_smul_le_max (hx : ∀ j, (D.term j).realArg x ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (D.potential (complexPoint x (s • y))).re ≤ max (D.realValue x) (majorRate D x y) := by
  simpa using re_potential_smul_sub_le_max (y := y) hx hs 0

end Majorant

namespace PlaneProgram

/-- The constants of a sum and a plane are small enough that no packed digit overflows. -/
def fits {n : ℕ} (D : DilogData n) (P : PlaneData n) : Bool :=
  D.phaseIntegral && decide (n ≤ 8) && decide (D.numTerms ≤ 16) &&
  ((List.finRange D.numTerms).all fun j => decide ((D.term j).atN.natAbs ≤ 16) &&
    (List.finRange n).all fun i => decide (((D.term j).coeff i).natAbs ≤ 8)) &&
  (List.finRange n).all fun l =>
    decide ((D.slopeRow l).natAbs ≤ 2 ^ 12) && decide ((P.offset l).1.natAbs ≤ 2 ^ 32) &&
      decide ((P.offset l).2.natAbs ≤ 2 ^ 32) &&
      (List.finRange n).all fun k => decide ((P.slant l k).natAbs ≤ 2 ^ 14) &&
        decide ((D.slopeMatrix l k).natAbs ≤ 2 ^ 12)

end PlaneProgram

end VolumeConjecture.ModularityAux

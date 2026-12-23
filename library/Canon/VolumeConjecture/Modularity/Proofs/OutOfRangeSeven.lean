/-
The real potentials of the sums of four knots with seven crossings away from the range.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFive.Data
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSeven.Data
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSix.Data
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenThree.Data
import Canon.VolumeConjecture.Modularity.Proofs.OutOfRange

/-!
# The terms out of range for `7₃`, `7₅`, `7₆` and `7₇`

As for the smaller sums, at a point of the unit cube where some symbol is not strictly in range
the real potential is a small multiple of `Λ (π/6) / π`.  Where two arguments add up to more than
one their sum is replaced by its fractional part, which has the opposite effect on the sign.

## Main results

* `VolumeConjecture.ModularityAux.sevenThree_outOfRange_le`, `sevenFive_outOfRange_le`,
  `sevenSix_outOfRange_le`, `sevenSeven_outOfRange_le`: the bounds.
-/

noncomputable section

open Canon Set
open scoped Real
open Canon.FiveTwo (lobachevsky_le_pi_div_six)
open VolumeConjecture.Expansion

namespace VolumeConjecture.ModularityAux

/-- The bound of a single value, without a sign. -/
theorem lobachevsky_pi_mul_bounds {a : ℝ} (h : 0 ≤ a) (h' : a ≤ 1) :
    -lobachevsky (π / 6) ≤ lobachevsky (π * a) ∧ lobachevsky (π * a) ≤ lobachevsky (π / 6) :=
  abs_le.1 (abs_lobachevsky_pi_mul_le (by linarith) h')

/-- `Λ (π a) ≥ 0` for `1 ≤ a ≤ 3/2`. -/
theorem lobachevsky_pi_mul_nonneg_of_one_le {a : ℝ} (h : 1 ≤ a) (h' : a ≤ 3 / 2) :
    0 ≤ lobachevsky (π * a) := by
  rw [show π * a = π * (a - 1) + π by ring, lobachevsky_add_pi]
  exact Hyperbolic.lobachevsky_nonneg (mul_nonneg Real.pi_pos.le (by linarith))
    (by nlinarith [Real.pi_pos])

/-- The value at a sum of two arguments in `[0, 1]` is bounded too. -/
theorem neg_lobachevsky_pi_mul_add_le {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b)
    (hb' : b ≤ 1) : -lobachevsky (π * (a + b)) ≤ lobachevsky (π / 6) := by
  rcases le_total (a + b) 1 with h | h
  · linarith [(lobachevsky_pi_mul_bounds (add_nonneg ha hb) h).1]
  · rw [show π * (a + b) = π * (a + b - 1) + π by ring, lobachevsky_add_pi]
    linarith [(lobachevsky_pi_mul_bounds (a := a + b - 1) (by linarith) (by linarith)).1]

/-- Two arguments adding up to at least one: `2 (Λ + Λ) - Λ (sum) ≤ 2 Λ (π/6)`. -/
theorem lobachevsky_pi_mul_pair_sub_le_of_one_le {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (h : 1 ≤ a + b) :
    2 * (lobachevsky (π * a) + lobachevsky (π * b)) - lobachevsky (π * (a + b)) ≤
      2 * lobachevsky (π / 6) := by
  have hA := lobachevsky_pi_mul_bounds ha ha'
  have hB := lobachevsky_pi_mul_bounds hb hb'
  have hAB := neg_lobachevsky_pi_mul_add_le ha ha' hb hb'
  rcases le_total a (1 / 2) with h1 | h1
  · linarith [lobachevsky_pi_mul_nonpos (a := b) (by linarith) hb',
      lobachevsky_pi_mul_nonneg_of_one_le h (by linarith)]
  rcases le_total b (1 / 2) with h2 | h2
  · linarith [lobachevsky_pi_mul_nonpos h1 ha',
      lobachevsky_pi_mul_nonneg_of_one_le h (by linarith)]
  · linarith [lobachevsky_pi_mul_nonpos h1 ha', lobachevsky_pi_mul_nonpos h2 hb']

/-- `2 (Λ + Λ) - Λ (sum) ≤ 4 Λ (π/6)` for all arguments in `[0, 1]`. -/
theorem lobachevsky_pi_mul_pair_sub_le' {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) :
    2 * (lobachevsky (π * a) + lobachevsky (π * b)) - lobachevsky (π * (a + b)) ≤
      4 * lobachevsky (π / 6) := by
  rcases le_total (a + b) 1 with h | h
  · exact lobachevsky_pi_mul_pair_sub_le ha hb h
  · linarith [lobachevsky_pi_mul_pair_sub_le_of_one_le ha ha' hb hb' h,
      lobachevsky_le_pi_div_six ha ha', (lobachevsky_pi_mul_bounds ha ha').1]

/-- `2 Λ (π s/2) + 2 Λ (π (1 - b)) ≤ 3 Λ (π/6)` for `1/2 ≤ b ≤ s ≤ 1`. -/
theorem two_mul_lobachevsky_half_sub_le {s b : ℝ} (hb : 1 / 2 ≤ b) (hbs : b ≤ s) (hs : s ≤ 1) :
    2 * lobachevsky (π * (s / 2)) - 2 * lobachevsky (π * b) ≤ 3 * lobachevsky (π / 6) := by
  have hπ := Real.pi_pos
  have hdup : ∀ x : ℝ, 2 * lobachevsky (π * x) - lobachevsky (π * (2 * x)) =
      2 * lobachevsky (π * (1 / 2 - x)) := fun x => by
    have h : 2 * lobachevsky (π * x) - lobachevsky (2 * (π * x)) =
        2 * lobachevsky (π / 2 - π * x) := Hyperbolic.two_mul_lobachevsky_sub_two_mul _
    rwa [show 2 * (π * x) = π * (2 * x) by ring,
      show π / 2 - π * x = π * (1 / 2 - x) by ring] at h
  have e : -lobachevsky (π * b) = lobachevsky (π * (1 - b)) := by
    rw [SixOne.lobachevsky_pi_mul_one_sub b, neg_neg]
  rcases le_total s (5 / 6) with h | h
  · have hb1 : lobachevsky (π * (1 - b)) ≤ lobachevsky (π * (1 - s)) :=
      Hyperbolic.antitoneOn_lobachevsky ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
        (by nlinarith)
    have h1 := hdup (s / 2)
    rw [show (2 : ℝ) * (s / 2) = s by ring, SixOne.lobachevsky_pi_mul_one_sub s] at h1
    linarith [lobachevsky_le_pi_div_six (x := 1 - s) (by linarith) (by linarith),
      lobachevsky_le_pi_div_six (x := 1 / 2 - s / 2) (by linarith) (by linarith)]
  · have h5 : lobachevsky (π * (5 / 6)) = -lobachevsky (π / 6) := by
      rw [SixOne.lobachevsky_pi_mul_one_sub]
      norm_num [mul_one_div]
    have h1 := hdup (5 / 12)
    rw [show (2 : ℝ) * (5 / 12) = 5 / 6 by norm_num, h5] at h1
    have h2 : lobachevsky (π * (s / 2)) ≤ lobachevsky (π * (5 / 12)) :=
      Hyperbolic.antitoneOn_lobachevsky ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
        (by nlinarith)
    linarith [lobachevsky_le_pi_div_six (x := 1 / 2 - 5 / 12) (by norm_num) (by norm_num),
      lobachevsky_le_pi_div_six (x := 1 - b) (by linarith) (by linarith)]

/-- The sum of `7₃`: where a symbol is not strictly in range the real potential is at most
`4 Λ (π/6) / π`. -/
theorem sevenThree_outOfRange_le {z : Fin 4 → ℝ} (hz : ∀ i, z i ∈ Icc (0 : ℝ) 1)
    (h : ∃ j, (SevenThree.sumData.term j).realArg z ∉ Ioo (0 : ℝ) 1) :
    SevenThree.sumData.realValue z ≤ 4 * lobachevsky (π / 6) / π := by
  obtain ⟨a0, a1⟩ := hz 0
  obtain ⟨b0, b1⟩ := hz 1
  obtain ⟨c0, c1⟩ := hz 2
  obtain ⟨d0, d1⟩ := hz 3
  have hv : SevenThree.sumData.realValue z = (-2 * lobachevsky (π * z 1) +
      lobachevsky (π * z 0) + lobachevsky (π * z 2) + lobachevsky (π * z 3)) / π := by
    rw [DilogData.realValue]
    change -∑ j : Fin 6, _ = _
    simp [SevenThree.sumData, Fin.sum_univ_six, DilogTerm.realArg, Fin.sum_univ_four]
    ring
  rw [hv]
  refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
  have hA := lobachevsky_pi_mul_bounds a0 a1
  have hB := lobachevsky_pi_mul_bounds b0 b1
  have hC := lobachevsky_pi_mul_bounds c0 c1
  have hD := lobachevsky_pi_mul_bounds d0 d1
  rcases le_total (z 1) (1 / 2) with hb | hb
  · have : 0 ≤ lobachevsky (π * z 1) := Hyperbolic.lobachevsky_nonneg
      (mul_nonneg Real.pi_pos.le b0) (by nlinarith [Real.pi_pos])
    linarith
  by_cases hne : lobachevsky (π * z 0) ≤ 0 ∨ lobachevsky (π * z 2) ≤ 0 ∨
      lobachevsky (π * z 3) ≤ 0 ∨ lobachevsky (π * z 1) = 0
  · rcases hne with h' | h' | h' | h' <;> linarith
  simp only [not_or, not_le] at hne
  obtain ⟨ha, hc, hd, hb0⟩ := hne
  have h0 : ∀ v : ℝ, v = 0 → lobachevsky (π * v) = 0 := fun v hv => by simp [hv, lobachevsky]
  have h1 : z 1 < 1 := b1.lt_of_ne fun e => hb0 (by
    rw [e, SixOne.lobachevsky_pi_mul_one_sub]; simp [lobachevsky])
  have ha' : z 0 < 1 / 2 := lt_of_not_ge fun h' => ha.not_ge (lobachevsky_pi_mul_nonpos h' a1)
  have hc' : z 2 < 1 / 2 := lt_of_not_ge fun h' => hc.not_ge (lobachevsky_pi_mul_nonpos h' c1)
  have hd' : z 3 < 1 / 2 := lt_of_not_ge fun h' => hd.not_ge (lobachevsky_pi_mul_nonpos h' d1)
  have a0' : 0 < z 0 := a0.lt_of_ne fun e => ha.ne' (h0 _ e.symm)
  have c0' : 0 < z 2 := c0.lt_of_ne fun e => hc.ne' (h0 _ e.symm)
  have d0' : 0 < z 3 := d0.lt_of_ne fun e => hd.ne' (h0 _ e.symm)
  have hcd : z 1 ≤ z 2 + z 3 := by
    obtain ⟨j, hj⟩ := h
    fin_cases j <;>
      simp [SevenThree.sumData, DilogTerm.realArg, Fin.sum_univ_four] at hj <;>
      by_contra hlt <;>
      linarith [hj (by linarith)]
  have h2 : lobachevsky (π * z 2) + lobachevsky (π * z 3) ≤
      2 * lobachevsky ((π * z 2 + π * z 3) / 2) :=
    Hyperbolic.lobachevsky_add_le_two_mul_midpoint (mul_nonneg Real.pi_pos.le c0)
      (mul_nonneg Real.pi_pos.le d0) (by nlinarith [Real.pi_pos])
  rw [show (π * z 2 + π * z 3) / 2 = π * ((z 2 + z 3) / 2) by ring] at h2
  linarith [two_mul_lobachevsky_half_sub_le hb hcd (by linarith)]

/-- The sum of `7₅`: where a symbol is not strictly in range the real potential is at most
`6 Λ (π/6) / π`. -/
theorem sevenFive_outOfRange_le {z : Fin 3 → ℝ} (hz : ∀ i, z i ∈ Icc (0 : ℝ) 1)
    (h : ∃ j, (SevenFive.sumData.term j).realArg z ∉ Ioo (0 : ℝ) 1) :
    SevenFive.sumData.realValue z ≤ 6 * lobachevsky (π / 6) / π := by
  obtain ⟨a0, a1⟩ := hz 0
  obtain ⟨b0, b1⟩ := hz 1
  obtain ⟨d0, d1⟩ := hz 2
  have hv : SevenFive.sumData.realValue z = (3 * (lobachevsky (π * z 0) +
      lobachevsky (π * (1 - z 1))) + lobachevsky (π * (z 1 - z 0)) +
      lobachevsky (π * z 2)) / π := by
    rw [DilogData.realValue]
    change -∑ j : Fin 5, _ = _
    simp [SevenFive.sumData, Fin.sum_univ_five, DilogTerm.realArg, Fin.sum_univ_three,
      mul_add, mul_sub, neg_add_eq_sub, lobachevsky_pi_sub]
    ring
  rw [hv]
  refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
  have hA := lobachevsky_pi_mul_bounds a0 a1
  have hB := lobachevsky_pi_mul_bounds (sub_nonneg.2 b1) (by linarith : 1 - z 1 ≤ 1)
  have hD := lobachevsky_pi_mul_bounds d0 d1
  have hBA := abs_le.1 (abs_lobachevsky_pi_mul_le (a := z 1 - z 0) (by linarith) (by linarith))
  by_cases hne : lobachevsky (π * z 0) ≤ 0 ∨ lobachevsky (π * (1 - z 1)) ≤ 0
  · rcases hne with h' | h' <;> linarith
  simp only [not_or, not_le] at hne
  obtain ⟨ha, hb⟩ := hne
  have ha' : z 0 < 1 / 2 := lt_of_not_ge fun h' => ha.not_ge (lobachevsky_pi_mul_nonpos h' a1)
  have hb' : 1 / 2 < z 1 := lt_of_not_ge fun h' =>
    hb.not_ge (lobachevsky_pi_mul_nonpos (by linarith) (by linarith))
  have h0 : ∀ v : ℝ, v = 0 → lobachevsky (π * v) = 0 := fun v hv => by simp [hv, lobachevsky]
  have a0' : 0 < z 0 := a0.lt_of_ne fun e => ha.ne' (h0 _ e.symm)
  have b1' : z 1 < 1 := b1.lt_of_ne fun e => hb.ne' (h0 _ (by linarith))
  have hd : lobachevsky (π * z 2) ≤ 0 := by
    by_contra hd
    have hd' : z 2 < 1 / 2 := lt_of_not_ge fun h' => hd (lobachevsky_pi_mul_nonpos h' d1)
    have d0' : 0 < z 2 := d0.lt_of_ne fun e => hd (h0 _ e.symm).le
    obtain ⟨j, hj⟩ := h
    fin_cases j <;>
      simp [SevenFive.sumData, DilogTerm.realArg, Fin.sum_univ_three] at hj <;>
      linarith [hj (by linarith)]
  have e : lobachevsky (π * (z 1 - z 0)) = -lobachevsky (π * (z 0 + (1 - z 1))) := by
    rw [SixOne.lobachevsky_pi_mul_one_sub]
    ring_nf
  linarith [lobachevsky_pi_mul_pair_sub_le a0 (sub_nonneg.2 b1) (by linarith)]

/-- The sum of `7₆`: where a symbol is not strictly in range the real potential is at most
`6 Λ (π/6) / π`. -/
theorem sevenSix_outOfRange_le {z : Fin 3 → ℝ} (hz : ∀ i, z i ∈ Icc (0 : ℝ) 1)
    (h : ∃ j, (SevenSix.sumData.term j).realArg z ∉ Ioo (0 : ℝ) 1) :
    SevenSix.sumData.realValue z ≤ 6 * lobachevsky (π / 6) / π := by
  obtain ⟨a0, a1⟩ := hz 0
  obtain ⟨b0, b1⟩ := hz 1
  obtain ⟨d0, d1⟩ := hz 2
  have hv : SevenSix.sumData.realValue z = (3 * (lobachevsky (π * z 0) +
      lobachevsky (π * z 1)) + 2 * lobachevsky (π * z 2) - lobachevsky (π * (z 0 + z 1)) -
      lobachevsky (π * (z 1 + z 2))) / π := by
    rw [DilogData.realValue]
    change -∑ j : Fin 6, _ = _
    simp [SevenSix.sumData, Fin.sum_univ_six, DilogTerm.realArg, Fin.sum_univ_three,
      mul_add, neg_add_eq_sub, lobachevsky_pi_sub]
    ring
  rw [hv]
  refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
  have hA := lobachevsky_pi_mul_bounds a0 a1
  have hB := lobachevsky_pi_mul_bounds b0 b1
  have hD := lobachevsky_pi_mul_bounds d0 d1
  have hBD := neg_lobachevsky_pi_mul_add_le b0 b1 d0 d1
  have hAB := neg_lobachevsky_pi_mul_add_le a0 a1 b0 b1
  have hp := lobachevsky_pi_mul_pair_sub_le' a0 a1 b0 b1
  have hq := lobachevsky_pi_mul_pair_sub_le' b0 b1 d0 d1
  have hout : z 0 = 0 ∨ z 1 = 0 ∨ z 2 = 0 ∨ 1 ≤ z 0 + z 1 ∨ 1 ≤ z 1 + z 2 := by
    by_contra hc
    simp only [not_or, not_le] at hc
    obtain ⟨ha, hb, hd, hab, hbd⟩ := hc
    have := a0.lt_of_ne (Ne.symm ha)
    have := b0.lt_of_ne (Ne.symm hb)
    have := d0.lt_of_ne (Ne.symm hd)
    obtain ⟨j, hj⟩ := h
    fin_cases j <;>
      simp [SevenSix.sumData, DilogTerm.realArg, Fin.sum_univ_three] at hj <;>
      linarith [hj (by linarith)]
  rcases hout with h' | h' | h' | h' | h'
  · simp only [h', mul_zero, zero_add, show lobachevsky 0 = 0 by simp [lobachevsky]] at *
    linarith
  · simp only [h', mul_zero, zero_add, add_zero, show lobachevsky 0 = 0 by simp [lobachevsky]] at *
    linarith
  · simp only [h', mul_zero, add_zero, show lobachevsky 0 = 0 by simp [lobachevsky]] at *
    linarith
  · rcases le_total (1 / 2) (z 0) with ha | ha <;> rcases le_total (1 / 2) (z 1) with hb | hb
    · linarith [lobachevsky_pi_mul_nonpos ha a1, lobachevsky_pi_mul_nonpos hb b1]
    · linarith [lobachevsky_pi_mul_nonpos ha a1,
        lobachevsky_pi_mul_nonneg_of_one_le h' (by linarith)]
    · linarith [lobachevsky_pi_mul_nonpos hb b1,
        lobachevsky_pi_mul_nonneg_of_one_le h' (by linarith)]
    · linarith [lobachevsky_pi_mul_nonneg_of_one_le h' (by linarith),
        lobachevsky_pi_mul_nonpos (a := z 1) (by linarith) b1]
  · rcases le_total (1 / 2) (z 1) with hb | hb <;> rcases le_total (1 / 2) (z 2) with hd | hd
    · linarith [lobachevsky_pi_mul_nonpos hb b1, lobachevsky_pi_mul_nonpos hd d1]
    · linarith [lobachevsky_pi_mul_nonpos hb b1,
        lobachevsky_pi_mul_nonneg_of_one_le h' (by linarith)]
    · linarith [lobachevsky_pi_mul_nonpos hd d1,
        lobachevsky_pi_mul_nonneg_of_one_le h' (by linarith)]
    · linarith [lobachevsky_pi_mul_nonneg_of_one_le h' (by linarith),
        lobachevsky_pi_mul_nonpos (a := z 1) (by linarith) b1]

/-- The sum of `7₇`: where a symbol is not strictly in range the real potential is at most
`7 Λ (π/6) / π`. -/
theorem sevenSeven_outOfRange_le {z : Fin 4 → ℝ} (hz : ∀ i, z i ∈ Icc (0 : ℝ) 1)
    (h : ∃ j, (SevenSeven.sumData.term j).realArg z ∉ Ioo (0 : ℝ) 1) :
    SevenSeven.sumData.realValue z ≤ 7 * lobachevsky (π / 6) / π := by
  obtain ⟨a0, a1⟩ := hz 0
  obtain ⟨b0, b1⟩ := hz 1
  obtain ⟨d0, d1⟩ := hz 2
  obtain ⟨e0, e1⟩ := hz 3
  have hv : SevenSeven.sumData.realValue z =
      ((2 * (lobachevsky (π * z 0) + lobachevsky (π * z 1)) - lobachevsky (π * (z 0 + z 1))) +
      (2 * (lobachevsky (π * z 2) + lobachevsky (π * z 3)) - lobachevsky (π * (z 2 + z 3))) -
      lobachevsky (π * (z 1 + z 2))) / π := by
    rw [DilogData.realValue]
    change -∑ j : Fin 7, _ = _
    simp [SevenSeven.sumData, Fin.sum_univ_seven, DilogTerm.realArg, Fin.sum_univ_four,
      mul_add, neg_add_eq_sub, lobachevsky_pi_sub]
    ring
  rw [hv]
  refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
  have hA := lobachevsky_pi_mul_bounds a0 a1
  have hB := lobachevsky_pi_mul_bounds b0 b1
  have hD := lobachevsky_pi_mul_bounds d0 d1
  have hE := lobachevsky_pi_mul_bounds e0 e1
  have hBD := neg_lobachevsky_pi_mul_add_le b0 b1 d0 d1
  have hAB := neg_lobachevsky_pi_mul_add_le a0 a1 b0 b1
  have hDE := neg_lobachevsky_pi_mul_add_le d0 d1 e0 e1
  have hp := lobachevsky_pi_mul_pair_sub_le' a0 a1 b0 b1
  have hq := lobachevsky_pi_mul_pair_sub_le' d0 d1 e0 e1
  have hout : z 0 = 0 ∨ z 1 = 0 ∨ z 2 = 0 ∨ z 3 = 0 ∨ 1 ≤ z 0 + z 1 ∨ 1 ≤ z 2 + z 3 ∨
      1 ≤ z 1 + z 2 := by
    by_contra hc
    simp only [not_or, not_le] at hc
    obtain ⟨ha, hb, hd, he, hab, hde, hbd⟩ := hc
    have := a0.lt_of_ne (Ne.symm ha)
    have := b0.lt_of_ne (Ne.symm hb)
    have := d0.lt_of_ne (Ne.symm hd)
    have := e0.lt_of_ne (Ne.symm he)
    obtain ⟨j, hj⟩ := h
    fin_cases j <;>
      simp [SevenSeven.sumData, DilogTerm.realArg, Fin.sum_univ_four] at hj <;>
      linarith [hj (by linarith)]
  rcases hout with h' | h' | h' | h' | h' | h' | h'
  · simp only [h', mul_zero, zero_add, show lobachevsky 0 = 0 by simp [lobachevsky]] at *
    linarith
  · simp only [h', mul_zero, zero_add, add_zero, show lobachevsky 0 = 0 by simp [lobachevsky]] at *
    linarith
  · simp only [h', mul_zero, zero_add, add_zero, show lobachevsky 0 = 0 by simp [lobachevsky]] at *
    linarith
  · simp only [h', mul_zero, add_zero, show lobachevsky 0 = 0 by simp [lobachevsky]] at *
    linarith
  · linarith [lobachevsky_pi_mul_pair_sub_le_of_one_le a0 a1 b0 b1 h']
  · linarith [lobachevsky_pi_mul_pair_sub_le_of_one_le d0 d1 e0 e1 h']
  · rcases le_total (1 / 2) (z 1) with hb | hb
    · rcases le_total (1 / 2) (z 2) with hd | hd
      · linarith [lobachevsky_pi_mul_nonpos hb b1, lobachevsky_pi_mul_nonpos hd d1]
      · linarith [lobachevsky_pi_mul_nonpos hb b1,
          lobachevsky_pi_mul_nonneg_of_one_le h' (by linarith)]
    · linarith [lobachevsky_pi_mul_nonpos (a := z 2) (by linarith) d1,
        lobachevsky_pi_mul_nonneg_of_one_le h' (by linarith)]

end VolumeConjecture.ModularityAux

end

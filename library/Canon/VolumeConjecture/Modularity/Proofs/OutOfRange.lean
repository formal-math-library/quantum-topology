/-
The real potentials of the small-knot sums away from the range of their symbols.
-/
import Canon.Lemmas.Hyperbolic.Lobachevsky.Concavity
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.RealBounds
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.RealBound
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFour.Data
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixThree.Data
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixTwo.Data

/-!
# The terms out of range

When a sum of a small knot is split at a root of unity of bounded index into boxes, a box also
holds points at which the fractional parts of the indices put some symbol out of range.  There the
exponential rate of a term is the real potential, continued with period one.  Crude properties of
Lobachevsky's function bound it by a multiple of `Λ (π/6) / π` that is below the volume over
`2π`; the bounds include the walls of the range.

## Main results

* `VolumeConjecture.ModularityAux.fiveTwo_outOfRange_le`: for the double sum of `5₂` at `u ≤ t`.
* `VolumeConjecture.ModularityAux.sixTwo_outOfRange_le`, `sixThree_outOfRange_le`,
  `sevenFour_outOfRange_le`: for the triple sums of `6₂`, `6₃` and `7₄`.
-/

noncomputable section

open Canon Set
open scoped Real
open Canon.FiveTwo (lobachevsky_le_pi_div_six lobachevsky_nonpos)
open VolumeConjecture.Expansion

namespace VolumeConjecture.ModularityAux

/-- On `[-1, 1]` the function `a ↦ Λ (π a)` is bounded by `Λ (π/6)`. -/
theorem abs_lobachevsky_pi_mul_le {a : ℝ} (h : -1 ≤ a) (h' : a ≤ 1) :
    |lobachevsky (π * a)| ≤ lobachevsky (π / 6) := by
  have key : ∀ b : ℝ, 0 ≤ b → b ≤ 1 → |lobachevsky (π * b)| ≤ lobachevsky (π / 6) :=
    fun b hb hb' => by
      refine abs_le.2 ⟨?_, lobachevsky_le_pi_div_six hb hb'⟩
      rw [SixOne.lobachevsky_pi_mul_one_sub b, neg_le_neg_iff]
      exact lobachevsky_le_pi_div_six (by linarith) (by linarith)
  rcases le_total 0 a with ha | ha
  · exact key a ha h'
  · rw [← abs_neg, ← lobachevsky_neg, ← mul_neg]
    exact key (-a) (by linarith) (by linarith)

/-- `Λ (π a) ≤ 0` for `1/2 ≤ a ≤ 1`. -/
theorem lobachevsky_pi_mul_nonpos {a : ℝ} (h : 1 / 2 ≤ a) (h' : a ≤ 1) :
    lobachevsky (π * a) ≤ 0 :=
  lobachevsky_nonpos (by nlinarith [Real.pi_pos]) (mul_le_of_le_one_right Real.pi_pos.le h')

/-- `Λ (π (a - b)) ≤ 0` for `a ≤ b ≤ a + 1/2`. -/
theorem lobachevsky_pi_mul_sub_nonpos {a b : ℝ} (h : a ≤ b) (h' : b ≤ a + 1 / 2) :
    lobachevsky (π * (a - b)) ≤ 0 := by
  rw [← neg_sub b a, mul_neg, lobachevsky_neg, neg_nonpos]
  exact Hyperbolic.lobachevsky_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 h))
    (by nlinarith [Real.pi_pos])

/-- `Λ (π k) + Λ (π (n - k)) ≤ Λ (π n)` for `k = 0` and for `0 ≤ n ≤ k ≤ 1`. -/
theorem lobachevsky_pi_mul_add_sub_le {n k : ℝ} (hn : 0 ≤ n) (hk : k ≤ 1)
    (h : k = 0 ∨ n ≤ k) :
    lobachevsky (π * k) + lobachevsky (π * (n - k)) ≤ lobachevsky (π * n) := by
  rcases h with rfl | h
  · simp [show lobachevsky 0 = 0 by simp [lobachevsky]]
  · have hπ := Real.pi_pos
    have h1 : lobachevsky (π * (k - n) + π * n) ≤
        lobachevsky (π * (k - n)) + lobachevsky (π * n) :=
      Hyperbolic.lobachevsky_add_le (mul_nonneg hπ.le (sub_nonneg.2 h)) (mul_nonneg hπ.le hn)
        (by nlinarith)
    rw [← mul_add, sub_add_cancel] at h1
    rw [← neg_sub k n, mul_neg, lobachevsky_neg]
    linarith

/-- `2 (Λ (π a) + Λ (π b)) - Λ (π (a + b)) ≤ 4 Λ (π/6)` for `0 ≤ a, b` and `a + b ≤ 1`. -/
theorem lobachevsky_pi_mul_pair_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b ≤ 1) :
    2 * (lobachevsky (π * a) + lobachevsky (π * b)) - lobachevsky (π * (a + b)) ≤
      4 * lobachevsky (π / 6) := by
  have hπ := Real.pi_pos
  have hsum : π * a + π * b ≤ π := by nlinarith
  have h1 : lobachevsky (π * a) + lobachevsky (π * b) ≤
      2 * lobachevsky ((π * a + π * b) / 2) :=
    Hyperbolic.lobachevsky_add_le_two_mul_midpoint (mul_nonneg hπ.le ha) (mul_nonneg hπ.le hb) hsum
  have h2 : lobachevsky ((π * a + π * b) / 2) + lobachevsky (π / 2 - (π * a + π * b) / 2) ≤
      2 * lobachevsky (((π * a + π * b) / 2 + (π / 2 - (π * a + π * b) / 2)) / 2) :=
    Hyperbolic.lobachevsky_add_le_two_mul_midpoint (by positivity) (by linarith) (by linarith)
  have h3 : 2 * lobachevsky ((π * a + π * b) / 2) - lobachevsky (2 * ((π * a + π * b) / 2)) =
      2 * lobachevsky (π / 2 - (π * a + π * b) / 2) :=
    Hyperbolic.two_mul_lobachevsky_sub_two_mul _
  rw [show 2 * ((π * a + π * b) / 2) = π * (a + b) by ring] at h3
  rw [add_sub_cancel, show π / 2 / 2 = π * (1 / 4) by ring] at h2
  linarith [lobachevsky_le_pi_div_six (x := 1 / 4) (by norm_num) (by norm_num)]

variable {x y t u : ℝ}

/-- The double sum of `5₂` at `u ≤ t`: the real potential is at most `2 Λ (π/6) / π`. -/
theorem fiveTwo_outOfRange_le (ht : t ≤ 1) (hu : 0 ≤ u) (hut : u ≤ t) :
    (lobachevsky (π * t) + 2 * lobachevsky (π * (1 - u))) / π ≤
      2 * lobachevsky (π / 6) / π := by
  refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
  rcases le_total (1 / 2) u with h | h
  · linarith [lobachevsky_pi_mul_nonpos (h.trans hut) ht,
      lobachevsky_le_pi_div_six (x := 1 - u) (by linarith) (by linarith)]
  · have hM := (abs_nonneg _).trans
      (abs_lobachevsky_pi_mul_le (a := u) (by linarith) (by linarith))
    linarith [lobachevsky_pi_mul_nonpos (a := 1 - u) (by linarith) (by linarith),
      lobachevsky_le_pi_div_six (hu.trans hut) ht]

/-- The sum of `6₂`: where a symbol is not strictly in range the real potential is at most
`4 Λ (π/6) / π`. -/
theorem sixTwo_outOfRange_le {z : Fin 3 → ℝ} (hz : ∀ i, z i ∈ Icc (0 : ℝ) 1)
    (h : ∃ j, (SixTwo.sumData.term j).realArg z ∉ Ioo (0 : ℝ) 1) :
    SixTwo.sumData.realValue z ≤ 4 * lobachevsky (π / 6) / π := by
  obtain ⟨a0, a1⟩ := hz 0
  obtain ⟨b0, b1⟩ := hz 1
  obtain ⟨c0, c1⟩ := hz 2
  have hπ := Real.pi_pos
  have hA := abs_le.1 (abs_lobachevsky_pi_mul_le (a := z 0) (by linarith) a1)
  have hC := abs_le.1 (abs_lobachevsky_pi_mul_le (a := z 2) (by linarith) c1)
  have hB := abs_le.1 (abs_lobachevsky_pi_mul_le (a := z 1 - z 2) (by linarith) (by linarith))
  have hD := abs_le.1 (abs_lobachevsky_pi_mul_le (a := 1 - z 0 - z 2) (by linarith) (by linarith))
  have hv : SixTwo.sumData.realValue z = (2 * lobachevsky (π * z 0) + 2 * lobachevsky (π * z 2) +
      lobachevsky (π * (z 1 - z 2)) + lobachevsky (π * (1 - z 0 - z 2))) / π := by
    rw [DilogData.realValue]
    change -∑ j : Fin 5, _ = _
    simp [SixTwo.sumData, Fin.sum_univ_five, DilogTerm.realArg, Fin.sum_univ_three,
      mul_add, mul_sub, neg_add_eq_sub, lobachevsky_pi_sub]
    ring_nf
  rw [hv]
  refine div_le_div_of_nonneg_right ?_ hπ.le
  by_cases hne : lobachevsky (π * z 0) ≤ 0 ∨ lobachevsky (π * z 2) ≤ 0
  · rcases hne with h' | h' <;> linarith
  simp only [not_or, not_le] at hne
  obtain ⟨ha, hc⟩ := hne
  have ha' : z 0 < 1 / 2 := lt_of_not_ge fun h' => ha.not_ge (lobachevsky_pi_mul_nonpos h' a1)
  have hc' : z 2 < 1 / 2 := lt_of_not_ge fun h' => hc.not_ge (lobachevsky_pi_mul_nonpos h' c1)
  have h0 : ∀ v : ℝ, v = 0 → lobachevsky (π * v) = 0 := fun v hv => by simp [hv, lobachevsky]
  have a0' : 0 < z 0 := a0.lt_of_ne fun e => ha.ne' (h0 _ e.symm)
  have c0' : 0 < z 2 := c0.lt_of_ne fun e => hc.ne' (h0 _ e.symm)
  have hy : z 1 ≤ z 2 := by
    obtain ⟨j, hj⟩ := h
    fin_cases j <;>
      simp [SixTwo.sumData, DilogTerm.realArg, Fin.sum_univ_three] at hj <;>
      by_contra hlt <;>
      linarith [hj (by linarith)]
  have e : lobachevsky (π * (1 - z 0 - z 2)) = -lobachevsky (π * (z 0 + z 2)) := by
    rw [SixOne.lobachevsky_pi_mul_one_sub, sub_sub, sub_sub_cancel]
  linarith [lobachevsky_pi_mul_pair_sub_le a0 c0 (by linarith),
    lobachevsky_pi_mul_sub_nonpos hy (by linarith)]

/-- The sum of `6₃`: where a symbol is not strictly in range the real potential is at most
`5 Λ (π/6) / π`. -/
theorem sixThree_outOfRange_le {z : Fin 3 → ℝ} (hz : ∀ i, z i ∈ Icc (0 : ℝ) 1)
    (h : ∃ j, (SixThree.sumData.term j).realArg z ∉ Ioo (0 : ℝ) 1) :
    SixThree.sumData.realValue z ≤ 5 * lobachevsky (π / 6) / π := by
  obtain ⟨a0, a1⟩ := hz 0
  obtain ⟨b0, b1⟩ := hz 1
  obtain ⟨c0, c1⟩ := hz 2
  have hπ := Real.pi_pos
  have hA := abs_le.1 (abs_lobachevsky_pi_mul_le (a := z 0) (by linarith) a1)
  have hB := abs_le.1 (abs_lobachevsky_pi_mul_le (a := z 1) (by linarith) b1)
  have hC := abs_le.1 (abs_lobachevsky_pi_mul_le (a := z 2) (by linarith) c1)
  have hD := abs_le.1 (abs_lobachevsky_pi_mul_le (a := z 2 - z 1) (by linarith) (by linarith))
  have hv : SixThree.sumData.realValue z = (2 * lobachevsky (π * z 0) +
      2 * lobachevsky (π * z 1) + lobachevsky (π * z 2) +
      lobachevsky (π * (z 2 - z 1))) / π := by
    rw [DilogData.realValue]
    change -∑ j : Fin 6, _ = _
    simp [SixThree.sumData, Fin.sum_univ_six, DilogTerm.realArg, Fin.sum_univ_three,
      mul_add, mul_sub, neg_add_eq_sub, lobachevsky_pi_sub]
    ring
  rw [hv]
  refine div_le_div_of_nonneg_right ?_ hπ.le
  by_cases hne : lobachevsky (π * z 0) ≤ 0 ∨ lobachevsky (π * z 1) ≤ 0 ∨
      lobachevsky (π * z 2) ≤ 0 ∨ lobachevsky (π * (z 2 - z 1)) ≤ 0
  · rcases hne with h' | h' | h' | h' <;> linarith
  exfalso
  simp only [not_or, not_le] at hne
  obtain ⟨ha, hb, hc, hd⟩ := hne
  have ha' : z 0 < 1 / 2 := lt_of_not_ge fun h' => ha.not_ge (lobachevsky_pi_mul_nonpos h' a1)
  have hb' : z 1 < 1 / 2 := lt_of_not_ge fun h' => hb.not_ge (lobachevsky_pi_mul_nonpos h' b1)
  have hc' : z 2 < 1 / 2 := lt_of_not_ge fun h' => hc.not_ge (lobachevsky_pi_mul_nonpos h' c1)
  have hd' : z 1 < z 2 := lt_of_not_ge fun h' =>
    hd.not_ge (lobachevsky_pi_mul_sub_nonpos h' (by linarith))
  have h0 : ∀ v : ℝ, v = 0 → lobachevsky (π * v) = 0 := fun v hv => by simp [hv, lobachevsky]
  have a0' : 0 < z 0 := a0.lt_of_ne fun e => ha.ne' (h0 _ e.symm)
  have b0' : 0 < z 1 := b0.lt_of_ne fun e => hb.ne' (h0 _ e.symm)
  have c0' : 0 < z 2 := c0.lt_of_ne fun e => hc.ne' (h0 _ e.symm)
  obtain ⟨j, hj⟩ := h
  fin_cases j <;>
    simp [SixThree.sumData, DilogTerm.realArg, Fin.sum_univ_three] at hj <;>
    linarith [hj (by linarith)]

/-- The double twist sum of `7₄`: where a symbol is not strictly in range the real potential is at
most `5 Λ (π/6) / π`. -/
theorem sevenFour_outOfRange_le {z : Fin 3 → ℝ} (hz : ∀ i, z i ∈ Icc (0 : ℝ) 1)
    (h : ∃ j, (SevenFour.sumData.term j).realArg z ∉ Ioo (0 : ℝ) 1) :
    SevenFour.sumData.realValue z ≤ 5 * lobachevsky (π / 6) / π := by
  obtain ⟨n0, n1⟩ := hz 0
  obtain ⟨k0, k1⟩ := hz 1
  obtain ⟨j0, j1⟩ := hz 2
  have hπ := Real.pi_pos
  have hv : SevenFour.sumData.realValue z = (-4 * lobachevsky (π * z 0) +
      (lobachevsky (π * z 1) + lobachevsky (π * (z 0 - z 1))) +
      (lobachevsky (π * z 2) + lobachevsky (π * (z 0 - z 2)))) / π := by
    rw [DilogData.realValue]
    change -∑ j : Fin 5, _ = _
    simp [SevenFour.sumData, Fin.sum_univ_five, DilogTerm.realArg, Fin.sum_univ_three,
      mul_sub, ← sub_eq_add_neg]
    ring
  rw [hv]
  refine div_le_div_of_nonneg_right ?_ hπ.le
  have hN := abs_le.1 (abs_lobachevsky_pi_mul_le (a := z 0) (by linarith) n1)
  have hK := abs_le.1 (abs_lobachevsky_pi_mul_le (a := z 1) (by linarith) k1)
  have hJ := abs_le.1 (abs_lobachevsky_pi_mul_le (a := z 2) (by linarith) j1)
  have hK' := abs_le.1 (abs_lobachevsky_pi_mul_le (a := z 0 - z 1) (by linarith) (by linarith))
  have hJ' := abs_le.1 (abs_lobachevsky_pi_mul_le (a := z 0 - z 2) (by linarith) (by linarith))
  have hpair : ∀ k : ℝ, k ≤ 1 → (k = 0 ∨ z 0 ≤ k) →
      lobachevsky (π * k) + lobachevsky (π * (z 0 - k)) ≤ lobachevsky (π * z 0) :=
    fun k hk hk' => lobachevsky_pi_mul_add_sub_le n0 hk hk'
  by_cases hk : z 1 = 0 ∨ z 0 ≤ z 1
  · linarith [hpair _ k1 hk]
  by_cases hj : z 2 = 0 ∨ z 0 ≤ z 2
  · linarith [hpair _ j1 hj]
  simp only [not_or, not_le] at hk hj
  have k0' := k0.lt_of_ne (Ne.symm hk.1)
  have j0' := j0.lt_of_ne (Ne.symm hj.1)
  have hn : z 0 = 1 := by
    obtain ⟨i, hi⟩ := h
    fin_cases i <;>
      simp [SevenFour.sumData, DilogTerm.realArg, Fin.sum_univ_three] at hi <;>
      linarith [hi (by linarith)]
  have : lobachevsky (π * z 0) = 0 := by
    rw [hn, SixOne.lobachevsky_pi_mul_one_sub]
    simp [lobachevsky]
  linarith

end VolumeConjecture.ModularityAux

end

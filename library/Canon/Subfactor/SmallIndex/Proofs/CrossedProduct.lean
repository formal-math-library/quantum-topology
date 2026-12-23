import Canon.Lemmas.Subfactor.Normalizer.OnSpace
import Canon.Subfactor.Index.Proofs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# An invertible bimodule in an irreducible subfactor of index five

In an irreducible inclusion `N ⊆ M` of index `5` a projection of trace `1 / 5` of `N' ∩ M₁` other
than the Jones projection makes `M` the crossed product of `N` by a group of order `5`: a unitary
`m` of `M` normalises `N`, `m ^ 5 ∈ N`, the five projections `m ^ i e₁ m ^ (-i)` are orthogonal
with sum `1`, and `M = N + m N + ⋯ + m ^ 4 N`. The orders `2`, `3`, `4` would give an intermediate
factor of index `5 / 2`, `5 / 3` or `5 / 4` in `M`, which Jones' theorem forbids.

## Main results

* `Subfactor.Normalizer.five_div_ne_four_mul_cos_sq`
* `Subfactor.Normalizer.exists_crossedProduct_of_index_five`
-/

open scoped ENNReal

namespace Subfactor.Normalizer

open Tower VonNeumannAlgebra

/-- None of `5 / 2`, `5 / 3`, `5 / 4` is a value `4 cos² (π / n)`. -/
theorem five_div_ne_four_mul_cos_sq {k n : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 4) (hn : 3 ≤ n) :
    (5 : ℝ) / k ≠ 4 * Real.cos (Real.pi / n) ^ 2 := by
  have hmono : ∀ a : ℕ, 3 ≤ a → a ≤ n →
      4 * Real.cos (Real.pi / a) ^ 2 ≤ 4 * Real.cos (Real.pi / n) ^ 2 := by
    intro a ha han
    have ha' : (3 : ℝ) ≤ a := by exact_mod_cast ha
    have han' : (a : ℝ) ≤ n := by exact_mod_cast han
    have hpi := Real.pi_pos
    have hb : Real.pi / a ≤ Real.pi / 3 := by gcongr
    have hc : Real.pi / n ≤ Real.pi / a := by gcongr
    have h0 : 0 < Real.pi / n := by positivity
    have h1 : 0 ≤ Real.cos (Real.pi / a) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have h2 : Real.cos (Real.pi / a) ≤ Real.cos (Real.pi / n) :=
      Real.cos_le_cos_of_nonneg_of_le_pi h0.le (by linarith) hc
    gcongr
  intro heq
  obtain rfl | rfl | h5 : n = 3 ∨ n = 4 ∨ 5 ≤ n := by omega
  · have h := Real.cos_pi_div_three
    push_cast at heq
    rw [h] at heq
    interval_cases k <;> norm_num at heq
  · have h := Real.cos_pi_div_four
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    push_cast at heq
    rw [h, div_pow, h2] at heq
    interval_cases k <;> norm_num at heq
  · have h := hmono 5 (by norm_num) h5
    have h5' : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h50 : (0 : ℝ) ≤ √5 := Real.sqrt_nonneg 5
    have hc5 : (5 : ℝ) / 2 < 4 * Real.cos (Real.pi / 5) ^ 2 := by
      rw [Real.cos_pi_div_five]
      nlinarith
    push_cast at h
    have hk2 : (5 : ℝ) / k ≤ 5 / 2 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      gcongr
    linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {L : ℕ → VonNeumannAlgebra H} {e : ℕ → H →L[ℂ] H} {tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ}

/-- **The crossed product case in index five.** -/
theorem exists_crossedProduct_of_index_five
    (h : IsAlgebraicJonesTower (fun k => (L k).toStarSubalgebra) e tr)
    (hfac : ∀ k, (L k).IsIIOneFactor) (htr : ∀ k, (L k).IsTrace fun x => tr x)
    (hirr : IsIrreducible (L 0) (L 1)) (hidx : jonesIndex (L 0) (L 1) = 5)
    (hτ : tr (e 1) = ((1 / 5 : ℝ) : ℂ)) {p : H →L[ℂ] H}
    (hp : p ∈ relativeCommutant (L 0).toStarSubalgebra (L 2).toStarSubalgebra)
    (hpp : IsStarProjection p) (htp : tr p = tr (e 1)) (hne : p ≠ e 1) :
    ∃ m, IsNormalizing (fun k => (L k).toStarSubalgebra) m ∧ proj e m = p ∧ m ^ 5 ∈ L 0 ∧
      (∀ i, 1 ≤ i → i < 5 → m ^ i ∉ L 0) ∧
      (∀ i < 5, ∀ j < 5, i ≠ j → proj e (m ^ i) * proj e (m ^ j) = 0) ∧
      orbitSum e m 5 = 1 ∧
      ∀ x ∈ L 1, x = ∑ i ∈ Finset.range 5,
        m ^ i * cexp (fun k => (L k).toStarSubalgebra) tr 0 (star (m ^ i) * x) := by
  obtain ⟨m, hm, hmp⟩ := exists_isNormalizing_of_tr_eq h (hfac 2).1 (htr 2) hirr hp hpp htp
  have hex := hm.exists_pow_mem h (exists_eq_smul_one_of_commute hirr)
  classical
  obtain ⟨k, hk1, hmk, hmin⟩ : ∃ k, 1 ≤ k ∧ m ^ k ∈ L 0 ∧ ∀ i, 1 ≤ i → i < k → m ^ i ∉ L 0 :=
    ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
      fun i hi hik hmem => Nat.find_min hex hik ⟨hi, hmem⟩⟩
  obtain ⟨horth, Q, hQ, hQ0, hQM, hQmem, hQexp, hQidx⟩ :=
    exists_intermediate h (hfac 0) (hfac 1) (htr 1) hirr hm hk1 hmk hmin
  -- the order is at least two
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk' : k = 1 := by omega
    rw [hk', pow_one] at hmk
    refine hne ?_
    rw [← hmp, proj, ← h.e_commute 0 hmk, mul_assoc, hm.coisometry, mul_one]
  -- the sum of the projections is a projection
  have hfp : IsStarProjection (orbitSum e m k) := by
    refine ⟨?_, ?_⟩
    · show orbitSum e m k * orbitSum e m k = orbitSum e m k
      rw [orbitSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i
        (fun j hj hji => horth i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) hji.symm)
        (fun h1 => absurd hi h1)]
      exact ((hm.pow i).isStarProjection_proj h).isIdempotentElem.eq
    · show star (orbitSum e m k) = orbitSum e m k
      rw [orbitSum, star_sum]
      exact Finset.sum_congr rfl fun i _ =>
        ((hm.pow i).isStarProjection_proj h).isSelfAdjoint.star_eq
  have hfmem : orbitSum e m k ∈ L 2 := sum_mem fun i _ => (hm.pow i).proj_mem h
  have hftr : tr (orbitSum e m k) = ((k / 5 : ℝ) : ℂ) := by
    rw [orbitSum, map_sum, Finset.sum_congr rfl fun i _ => (hm.pow i).tr_proj h, hτ,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  have hcomp : (1 - orbitSum e m k : H →L[ℂ] H) ∈ L 2 := sub_mem (one_mem _) hfmem
  have hk5 : k ≤ 5 := by
    by_contra hgt
    have h6 : (6 : ℝ) ≤ k := by exact_mod_cast (by omega : 6 ≤ k)
    have h1 : tr (1 - orbitSum e m k) = ((1 - k / 5 : ℝ) : ℂ) := by
      rw [map_sub, h.tr_one, hftr]
      push_cast
      rfl
    have hne0 : 1 - orbitSum e m k ≠ 0 := fun h0 => by
      rw [h0, map_zero] at h1
      have : (1 : ℝ) - k / 5 = 0 := by exact_mod_cast h1.symm
      linarith
    have hpos := (htr 2).re_pos_of_isStarProjection hcomp hfp.one_sub hne0
    rw [h1, Complex.ofReal_re] at hpos
    linarith
  have hk : k = 5 := by
    by_contra hk'
    have hfin : jonesIndex Q (L 1) ≠ ⊤ := fun htop => by
      rw [htop, hidx, ENNReal.top_mul (by exact_mod_cast (show k ≠ 0 by omega))] at hQidx
      exact ENNReal.ofNat_ne_top hQidx
    have hval : jonesIndex Q (L 1) = ENNReal.ofReal (5 / k) := by
      rw [← ENNReal.ofReal_toReal hfin]
      congr 1
      have h1 := congrArg ENNReal.toReal hQidx
      rw [hidx, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast] at h1
      rw [h1]
      have : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      field_simp
    have hk0 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hlt : jonesIndex Q (L 1) < 4 := by
      rw [hval, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
      refine (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 ?_
      rw [div_lt_iff₀ (by linarith)]
      linarith
    obtain ⟨n, hn, hcos⟩ :=
      jonesIndex_eq_four_mul_cos_sq_of_lt_four_proved Q (L 1) hQ (hfac 1) hQM hlt
    rw [hval, ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at hcos
    exact five_div_ne_four_mul_cos_sq hk2 (by omega) hn hcos
  rw [hk] at hmk hmin horth hQmem hQexp hftr hcomp hfp
  have hsum1 : orbitSum e m 5 = 1 := by
    by_contra hne1
    have hpos := (htr 2).re_pos_of_isStarProjection hcomp hfp.one_sub
      (fun h0 => hne1 (sub_eq_zero.1 h0).symm)
    rw [map_sub, h.tr_one, hftr] at hpos
    norm_num at hpos
  refine ⟨m, hm, hmp, hmk, hmin, horth, hsum1, fun x hx => ?_⟩
  exact hQexp x (hQmem x hx (by rw [hsum1, one_mul, mul_one]))

end Subfactor.Normalizer

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.StratumTransfer
import Canon.Lemmas.SkeinStructure.PlaneCurve.NestedPairs
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Germ.GeneratorChi

/-!
# The weighted series and the nested series of a germ

When the Euler characteristic of each piece of ideals with a given number of generators is its
compactly supported one, the series of the integrals of `(1 - a²) ^ m` over the punctual Hilbert
schemes is the series of the nested schemes, by the binomial theorem.

## Main results

* `PlaneCurve.hilbertSeries_eq_nestedHilbertSeries_of_piece`
-/

open AlgebraicTopology Module SkeinStructure.Constructible
open LaurentPolynomial (T)

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

noncomputable section

namespace PlaneCurve

/-- **The two series agree** when the pieces of the ideals of each colength by numbers of
generators have equal Euler characteristics with and without compact supports. -/
theorem hilbertSeries_eq_nestedHilbertSeries_of_piece (f : convergentSeries)
    (hpiece : ∀ (l N D : ℕ) (B : Basis (Fin D) ℂ (Truncation f N)) (r : ℕ), l < N →
      eulerCharacteristic ↥(generatorPiece B l r) = chi (generatorPiece B l r)) :
    hilbertSeries f = nestedHilbertSeries f := by
  unfold hilbertSeries nestedHilbertSeries
  congr 1
  ext n : 1
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  split_ifs
  swap
  · rfl
  set l := n / 2
  set K := finrank ℂ (Truncation f (l + 1)) with hK
  set χ : ℕ → ℤ := fun r => eulerCharacteristic (generatorStratum f l r) with hχ
  have hzero : ∀ r, K < r → χ r = 0 := fun r hr => by
    have : IsEmpty (generatorStratum f l r) := ⟨fun W => by
      obtain ⟨p, hp, -, hpr⟩ := W.2
      have := SkeinStructure.PlaneCurve.generatorCount_le_finrank (N := l + 1) (Nat.lt_succ_self l)
        (SkeinStructure.PlaneCurve.fst_mem_nestedPairs hp)
      omega⟩
    exact eulerCharacteristic_of_isEmpty
  have hsum : ∀ m, eulerCharacteristic (nestedHilbertSpace f l m) =
      ∑ k ∈ Finset.range (K + 1), χ k * (k.choose m : ℤ) := fun m => by
    have := finite_truncation f (l + 1 + m)
    obtain ⟨D, ⟨B⟩⟩ : ∃ D, Nonempty (Basis (Fin D) ℂ (Truncation f (l + 1 + m))) :=
      ⟨_, ⟨Module.finBasis ℂ (Truncation f (l + 1 + m))⟩⟩
    rw [← eulerCharacteristic_nestedHilbertSpaceAt (N := l + 1 + m) (by omega),
      eulerCharacteristic_nestedHilbertSpaceAt_eq_sum (by omega) (by omega) B]
    have hDeq : finrank ℂ (Truncation f (l + 1 + m)) = D := by
      rw [Module.finrank_eq_card_basis B, Fintype.card_fin]
    have hc : ∀ k, chi (generatorPiece B l k) = χ k := fun k => by
      rw [hχ, ← hpiece l (l + 1 + m) D B k (by omega)]
      exact (eulerCharacteristic_generatorStratum (by omega) B k).symm
    have hD : ∀ k, D < k → χ k = 0 := fun k hk => by
      have : IsEmpty (generatorStratum f l k) := ⟨fun W => by
        obtain ⟨p, hp, -, hpk⟩ := W.2
        have := SkeinStructure.PlaneCurve.generatorCount_le_finrank (N := l + 1 + m)
          (by omega : l < l + 1 + m) (SkeinStructure.PlaneCurve.fst_mem_nestedPairs hp)
        omega⟩
      exact eulerCharacteristic_of_isEmpty
    simp only [hc]
    rw [Finset.sum_subset (s₂ := Finset.range (max D K + 1))
        (Finset.range_mono (by omega)) fun k _ hk => by
          rw [hD k (by simpa using hk), zero_mul],
      Finset.sum_subset (s₁ := Finset.range (K + 1)) (s₂ := Finset.range (max D K + 1))
        (Finset.range_mono (by omega)) fun k _ hk => by
          rw [hzero k (by simpa using hk), zero_mul]]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (K + 1)) fun r hr => ?_,
    finsum_eq_sum_of_support_subset _ (s := Finset.range (K + 1)) fun m hm => ?_]
  · simp only [hsum, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [sub_eq_add_neg, add_comm (1 : LaurentPolynomial ℤ), add_pow, Finset.mul_sum,
      Finset.sum_subset (Finset.range_mono (Finset.mem_range.1 hk)) fun m _ hm => ?_]
    · exact Finset.sum_congr rfl fun m _ => by simp only [one_pow, mul_one]; ring
    · rw [Nat.choose_eq_zero_of_lt (by simpa using hm)]
      simp
  · simp only [Function.mem_support] at hm
    by_contra h
    refine hm ?_
    rw [hsum, Finset.sum_eq_zero fun k hk => ?_]
    · simp
    · rw [Nat.choose_eq_zero_of_lt (by simp at h hk; omega)]
      simp
  · simp only [Function.mem_support] at hr
    by_contra h
    refine hr ?_
    rw [show eulerCharacteristic (generatorStratum f l r) = χ r from rfl,
      hzero r (by simpa using h)]
    simp

end PlaneCurve

end

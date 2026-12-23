import Canon.Topology.Knot.ColoredJones.SlTwoRMatrix.BraidGroupRep.YBReduction

noncomputable section

namespace SlTwoYangBaxter

open QuantumSlTwo

def ybT (M N D E i K : ℤ) : RatFunc ℚ :=
  (-1) ^ K * RatFunc.X ^ (K * K - (2 * (N - M) + 2 * D + 2 * E - 1) * K +
      2 * (-(K * (M - E - i) - M * i))) *
    (qFact M * qFact (M - E) / (qFact i * qFact (K - i) * qFact (M - E - i) * qFact (E + i) *
      qFact (D - K) * qFact (N - K)))

theorem ybT_eq_zero {M N D E i K : ℤ}
    (h : i < 0 ∨ K - i < 0 ∨ M - E - i < 0 ∨ E + i < 0 ∨ D - K < 0 ∨ N - K < 0) :
    ybT M N D E i K = 0 := by
  unfold ybT
  rcases h with h | h | h | h | h | h <;> simp [qFact_of_neg h]

theorem ybGL_term_eq {M N : ℕ} {D E : ℤ} (hE : E ≤ M) (K j : ℕ) (hj : j ≤ K)
    (hD : 0 ≤ D - K) (hN : 0 ≤ (N : ℤ) - K) :
    (-1) ^ (K : ℤ) * RatFunc.X ^ ((K : ℤ) * K - (2 * ((N : ℤ) - M) + 2 * D + 2 * E - 1) * K) *
        (QBinomial.vv ^ (-((K : ℤ) * ((M : ℤ) - E - j) - M * j)) * qBinom K j *
          qBinom M ((M : ℤ) - E - j)) *
        (qFact ((M : ℤ) - E) / (qFact K * qFact (D - K) * qFact ((N : ℤ) - K))) =
      ybT M N D E j K := by
  by_cases hg : 0 ≤ (M : ℤ) - E - j ∧ 0 ≤ E + j
  · obtain ⟨h1, h2⟩ := hg
    rw [qBinom_eq_fact_div (Nat.cast_nonneg K), qBinom_eq_fact_div (Nat.cast_nonneg M),
      show (M : ℤ) - ((M : ℤ) - E - j) = E + j by ring, ← QBinomial.X_zpow_two_mul]
    unfold ybT
    rw [zpow_add₀ RatFunc.X_ne_zero]
    have f1 := qFact_ne_zero (Nat.cast_nonneg (α := ℤ) K)
    have f2 := qFact_ne_zero (Nat.cast_nonneg (α := ℤ) j)
    have f3 := qFact_ne_zero (show (0 : ℤ) ≤ K - j by omega)
    have f4 := qFact_ne_zero h1
    have f5 := qFact_ne_zero h2
    have f6 := qFact_ne_zero hD
    have f7 := qFact_ne_zero hN
    have f8 := qFact_ne_zero (Nat.cast_nonneg (α := ℤ) M)
    have f9 := qFact_ne_zero (show (0 : ℤ) ≤ M - E by omega)
    field_simp
  · have h : (M : ℤ) - E - j < 0 ∨ E + j < 0 := by omega
    rw [ybT_eq_zero (by omega), qBinom_eq_fact_div (Nat.cast_nonneg M)]
    rcases h with h | h
    · simp [qFact_of_neg h]
    · rw [show (M : ℤ) - ((M : ℤ) - E - j) = E + j by ring]
      simp [qFact_of_neg h]

theorem ybGL_eq_sum {M N : ℕ} {D E : ℤ} (hE : E ≤ M) (K : ℕ) :
    ybGL M N D E K = ∑ i ∈ Finset.range (K + 1), ybT M N D E i K := by
  by_cases hg : 0 ≤ (K : ℤ) + E ∧ 0 ≤ D - K ∧ 0 ≤ (N : ℤ) - K
  · obtain ⟨hKE, hD, hN⟩ := hg
    have hb := qBinom_eq_fact_div (show (0 : ℤ) ≤ (K : ℤ) + M by omega) ((M : ℤ) - E)
    rw [show (K : ℤ) + M - (M - E) = K + E by ring] at hb
    have f1 := qFact_ne_zero (Nat.cast_nonneg (α := ℤ) K)
    have f4 := qFact_ne_zero hKE
    have f6 := qFact_ne_zero hD
    have f7 := qFact_ne_zero hN
    have f9 := qFact_ne_zero (show (0 : ℤ) ≤ M - E by omega)
    have hL : ybGL M N D E K = (-1) ^ (K : ℤ) *
        RatFunc.X ^ ((K : ℤ) * K - (2 * ((N : ℤ) - M) + 2 * D + 2 * E - 1) * K) *
        qBinom ((K : ℤ) + M) ((M : ℤ) - E) *
        (qFact ((M : ℤ) - E) / (qFact K * qFact (D - K) * qFact ((N : ℤ) - K))) := by
      rw [hb, ybGL, add_comm (M : ℤ) (K : ℤ)]
      field_simp
    rw [hL, QBinomial.qBinom_vandermonde' K M ((M : ℤ) - E), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [← ybGL_term_eq hE K j (by omega) hD hN]
  · have h : (K : ℤ) + E < 0 ∨ D - K < 0 ∨ (N : ℤ) - K < 0 := by omega
    have h0 : ybGL M N D E K = 0 := by
      unfold ybGL
      rcases h with h | h | h <;> simp [qFact_of_neg h]
    rw [h0]
    refine (Finset.sum_eq_zero fun i hi => ybT_eq_zero ?_).symm
    rw [Finset.mem_range] at hi
    omega

end SlTwoYangBaxter


noncomputable section

namespace SlTwoYangBaxter

open QuantumSlTwo

def ybA (M N D E i : ℤ) : RatFunc ℚ :=
  (-1) ^ i * RatFunc.X ^ (3 * i * i - (2 * N + 2 * D - 1) * i + 2 * M * i) *
    (qFact M * qFact (M - E) /
      (qFact i * qFact (M - E - i) * qFact (E + i) * qFact (N - i) * qFact (D - i)))

theorem ybS_eq_ybA (M N D E i : ℤ) :
    ybS M N D E i = ybA M N D E i * RatFunc.X ^ (-(4 * (D - i) * (N - i))) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have e : (RatFunc.X : RatFunc ℚ) ^ (-(i * i) + (2 * M + 2 * N + 2 * D + 1) * i - 4 * D * N) =
      RatFunc.X ^ (3 * i * i - (2 * N + 2 * D - 1) * i + 2 * M * i) *
        RatFunc.X ^ (-(4 * (D - i) * (N - i))) := by
    rw [← zpow_add₀ hX]
    congr 1
    ring
  unfold ybS ybA
  rw [e]
  ring

theorem ybT_shift_eq {M N : ℕ} {D E : ℤ} (i t n : ℕ) (hn : (n : ℤ) = N - i) (hm : 0 ≤ D - i)
    (h1 : 0 ≤ (M : ℤ) - E - i) (h2 : 0 ≤ E + i) :
    ybT M N D E i ((i : ℤ) + t) = ybA M N D E i *
      ((-1) ^ t * RatFunc.X ^ ((t : ℤ) * (t + 1) - 2 * ((n : ℤ) + (D - i)) * t) *
        qBinom n t * qFalling (D - i) t) := by
  by_cases hg : t ≤ n ∧ (t : ℤ) ≤ D - i
  · obtain ⟨ht1, ht2⟩ := hg
    have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
    have e : (RatFunc.X : RatFunc ℚ) ^ (((i : ℤ) + t) * ((i : ℤ) + t) -
        (2 * ((N : ℤ) - M) + 2 * D + 2 * E - 1) * ((i : ℤ) + t) +
        2 * (-(((i : ℤ) + t) * ((M : ℤ) - E - i) - M * i))) =
        RatFunc.X ^ (3 * (i : ℤ) * i - (2 * (N : ℤ) + 2 * D - 1) * i + 2 * (M : ℤ) * i) *
          RatFunc.X ^ ((t : ℤ) * (t + 1) - 2 * ((n : ℤ) + (D - i)) * t) := by
      rw [← zpow_add₀ hX, hn]
      congr 1
      ring
    have es : ((-1 : RatFunc ℚ)) ^ ((i : ℤ) + t) = (-1) ^ (i : ℤ) * (-1) ^ t := by
      rw [zpow_add₀ (by norm_num), zpow_natCast, zpow_natCast]
    rw [qBinom_eq_fact_div (Nat.cast_nonneg n), qFalling_eq_fact_div hm (Nat.cast_nonneg t)]
    unfold ybT ybA
    rw [e, es, show (i : ℤ) + t - i = t by ring, show D - ((i : ℤ) + t) = D - i - t by ring,
      show (N : ℤ) - ((i : ℤ) + t) = n - t by rw [hn]; ring, ← hn]
    have f1 := qFact_ne_zero (Nat.cast_nonneg (α := ℤ) M)
    have f2 := qFact_ne_zero (show (0 : ℤ) ≤ M - E by omega)
    have f3 := qFact_ne_zero (Nat.cast_nonneg (α := ℤ) i)
    have f4 := qFact_ne_zero (Nat.cast_nonneg (α := ℤ) t)
    have f5 := qFact_ne_zero h1
    have f6 := qFact_ne_zero h2
    have f7 := qFact_ne_zero hm
    have f8 := qFact_ne_zero (show (0 : ℤ) ≤ D - i - t by omega)
    have f9 := qFact_ne_zero (Nat.cast_nonneg (α := ℤ) n)
    have f10 := qFact_ne_zero (show (0 : ℤ) ≤ n - t by omega)
    field_simp
  · rw [ybT_eq_zero (by omega)]
    rcases (show n < t ∨ D - i < t by omega) with h | h
    · rw [QBinomial.qBinom_eq_zero_of_lt (Nat.cast_nonneg n) (by exact_mod_cast h)]
      simp
    · rw [QBinomial.qFalling_eq_zero_of_lt hm h]
      simp

theorem sum_ybT_shift {M N P : ℕ} {D E : ℤ} (hD : D ≤ P) (i : ℕ) (hi : i < P + 1) :
    ∑ t ∈ Finset.range (P + 1 - i), ybT M N D E i ((i + t : ℕ) : ℤ) = ybS M N D E i := by
  by_cases hg : i ≤ N ∧ (i : ℤ) ≤ D ∧ 0 ≤ (M : ℤ) - E - i ∧ 0 ≤ E + i
  · obtain ⟨hiN, hiD, h1, h2⟩ := hg
    have hn : ((N - i : ℕ) : ℤ) = N - i := by omega
    have key : ∀ t : ℕ, (N - i < t ∨ D - i < t) → ybT M N D E i ((i + t : ℕ) : ℤ) = 0 :=
      fun t ht => ybT_eq_zero (by push_cast; omega)
    have hsum : ∑ t ∈ Finset.range (P + 1 - i), ybT M N D E i ((i + t : ℕ) : ℤ) =
        ∑ t ∈ Finset.range (N - i + 1), ybT M N D E i ((i + t : ℕ) : ℤ) := by
      calc _ = ∑ t ∈ Finset.range (min (P + 1 - i) (N - i + 1)),
              ybT M N D E i ((i + t : ℕ) : ℤ) :=
            (Finset.sum_subset (Finset.range_subset_range.mpr (min_le_left _ _))
              fun t ht htn => key t (by simp at ht htn; omega)).symm
        _ = _ :=
            Finset.sum_subset (Finset.range_subset_range.mpr (min_le_right _ _))
              fun t ht htn => key t (by simp at ht htn; omega)
    rw [hsum, ybS_eq_ybA, ← hn, ← innerSumEval (N - i) (D - i), innerSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Nat.cast_add, ybT_shift_eq i t (N - i) hn (by omega) h1 h2]
  · rw [ybS_eq_zero (by omega)]
    exact Finset.sum_eq_zero fun t _ => ybT_eq_zero (by push_cast; omega)

end SlTwoYangBaxter


namespace SlTwoYangBaxter

theorem yBLeftReduction_holds : YBLeftReduction := by
  intro M N P D E hD hE _
  rw [Finset.sum_congr rfl fun K _ => ybGL_eq_sum (N := N) (D := D) hE K]
  simp_rw [← Nat.Ico_zero_eq_range]
  rw [← Finset.sum_Ico_Ico_comm 0 (P + 1) fun i K : ℕ => ybT M N D E i K]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_Ico_eq_sum_range]
  exact sum_ybT_shift hD i (by simp at hi; omega)

theorem yBRightReduction_holds : YBRightReduction := rightReduction_of_left yBLeftReduction_holds

theorem yBTransformIdentity_holds : YBTransformIdentity :=
  transform_of_reductions yBLeftReduction_holds yBRightReduction_holds

theorem yBSumIdentity_holds : YBSumIdentity :=
  ybSumIdentity_of_transform yBTransformIdentity_holds

theorem yangBaxter : SlTwoBraidRep.YangBaxterStatement :=
  yangBaxter_of_leftReduction yBLeftReduction_holds

theorem yangBaxter_unfold (c : Fin 3 → ℕ) :
    QuantumSlTwo.matrixCoord (RatFunc ℚ)
        (QuantumSlTwo.braidWordRep c [((0 : Fin (3 - 1)), true), (1, true), (0, true)]) =
      QuantumSlTwo.matrixCoord (RatFunc ℚ)
        (QuantumSlTwo.braidWordRep c [((1 : Fin (3 - 1)), true), (0, true), (1, true)]) :=
  yangBaxter c

end SlTwoYangBaxter

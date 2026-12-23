import Canon.Topology.Knot.ColoredJones.SlTwoRMatrix.BraidGroupRep.YBTransform

namespace SlTwoYangBaxter

theorem yangBaxter_of_transform (H : YBTransformIdentity) : SlTwoBraidRep.YangBaxterStatement :=
  yangBaxter_of_identity (ybSumIdentity_of_transform H)

end SlTwoYangBaxter


noncomputable section

namespace SlTwoYangBaxter

open QuantumSlTwo

def innerSum (n : ℕ) (m : ℤ) : RatFunc ℚ :=
  ∑ t ∈ Finset.range (n + 1), (-1) ^ t *
    RatFunc.X ^ ((t : ℤ) * (t + 1) - 2 * (n + m) * t) * qBinom n t * qFalling m t

def InnerSumEval : Prop := ∀ (n : ℕ) (m : ℤ), innerSum n m = RatFunc.X ^ (-(4 * m * n))

theorem innerSum_zero (m : ℤ) : innerSum 0 m = RatFunc.X ^ (-(4 * m * (0 : ℕ))) := by
  simp [innerSum, qFalling]

end SlTwoYangBaxter


noncomputable section

namespace SlTwoYangBaxter

open QuantumSlTwo

theorem innerSum_step_term (n s : ℕ) (m : ℤ) :
    (-1) ^ s * RatFunc.X ^ ((s : ℤ) * (s + 1) - 2 * ((n : ℤ) + 1 + m) * s) *
        (QBinomial.vv ^ (-(s : ℤ)) * qBinom n s) * qFalling m s +
      (-1) ^ (s + 1) * RatFunc.X ^ (((s : ℤ) + 1) * ((s : ℤ) + 1 + 1) -
        2 * ((n : ℤ) + 1 + m) * ((s : ℤ) + 1)) *
        (QBinomial.vv ^ ((n : ℤ) + 1 - ((s : ℤ) + 1)) * qBinom n s) * qFalling m ((s : ℤ) + 1) =
      RatFunc.X ^ (-(4 * m * 1)) * ((-1) ^ s *
        RatFunc.X ^ ((s : ℤ) * (s + 1) - 2 * ((n : ℤ) + m) * s) * qBinom n s * qFalling m s) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have f1 : RatFunc.X ^ ((s : ℤ) * (s + 1) - 2 * ((n : ℤ) + 1 + m) * s) *
      QBinomial.vv ^ (-(s : ℤ)) =
      RatFunc.X ^ ((s : ℤ) * (s + 1) - 2 * ((n : ℤ) + m) * s) * RatFunc.X ^ (-(4 * (s : ℤ))) := by
    rw [QBinomial.vv, ← zpow_mul, ← zpow_add₀ hX, ← zpow_add₀ hX]
    congr 1
    ring
  have f2 : RatFunc.X ^ (((s : ℤ) + 1) * ((s : ℤ) + 1 + 1) -
      2 * ((n : ℤ) + 1 + m) * ((s : ℤ) + 1)) * QBinomial.vv ^ ((n : ℤ) + 1 - ((s : ℤ) + 1)) =
      RatFunc.X ^ ((s : ℤ) * (s + 1) - 2 * ((n : ℤ) + m) * s) *
        RatFunc.X ^ (-(2 * (s : ℤ)) - 2 * m) := by
    rw [QBinomial.vv, ← zpow_mul, ← zpow_add₀ hX, ← zpow_add₀ hX]
    congr 1
    ring
  have f3 : RatFunc.X ^ (-(2 * (s : ℤ)) - 2 * m) * qBracket (m - s) =
      RatFunc.X ^ (-(4 * (s : ℤ))) - RatFunc.X ^ (-(4 * m * 1)) := by
    rw [qBracket, mul_sub, ← zpow_add₀ hX, ← zpow_add₀ hX]
    congr 1 <;> congr 1 <;> ring
  have fs : qFalling m ((s : ℤ) + 1) = qFalling m s * qBracket (m - s) :=
    QBinomial.qFalling_succ m s
  rw [fs, pow_succ]
  linear_combination ((-1) ^ s * qBinom n s * qFalling m s) * f1 -
    ((-1) ^ s * qBinom n s * qFalling m s * qBracket (m - s)) * f2 +
    (-1) * ((-1) ^ s * qBinom n s * qFalling m s *
      RatFunc.X ^ ((s : ℤ) * (s + 1) - 2 * ((n : ℤ) + m) * s)) * f3

theorem innerSum_succ (n : ℕ) (m : ℤ) :
    innerSum (n + 1) m = RatFunc.X ^ (-(4 * m * 1)) * innerSum n m := by
  set g : ℕ → RatFunc ℚ := fun t => (-1) ^ t *
    RatFunc.X ^ ((t : ℤ) * (t + 1) - 2 * ((n : ℤ) + 1 + m) * t) *
      (QBinomial.vv ^ (-(t : ℤ)) * qBinom n t) * qFalling m t with hg
  set h : ℕ → RatFunc ℚ := fun t => (-1) ^ t *
    RatFunc.X ^ ((t : ℤ) * (t + 1) - 2 * ((n : ℤ) + 1 + m) * t) *
      (QBinomial.vv ^ ((n : ℤ) + 1 - t) * qBinom n ((t : ℤ) - 1)) * qFalling m t with hh
  have hs : innerSum (n + 1) m = ∑ t ∈ Finset.range (n + 1 + 1), (g t + h t) := by
    unfold innerSum
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hg, hh, show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring,
      QBinomial.qBinom_add_one_v']
    ring
  rw [hs, Finset.sum_add_distrib, Finset.sum_range_succ g, Finset.sum_range_succ' h]
  have g0 : g (n + 1) = 0 := by
    rw [hg]
    simp only
    rw [QBinomial.qBinom_eq_zero_of_lt (by positivity) (by push_cast; omega)]
    simp
  have h0 : h 0 = 0 := by
    rw [hh]
    simp [QBinomial.qBinom_of_neg (show (-1 : ℤ) < 0 by norm_num)]
  rw [g0, h0, add_zero, add_zero, ← Finset.sum_add_distrib, innerSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hg, hh]
  simp only
  push_cast
  rw [show (s : ℤ) + 1 - 1 = s by ring]
  exact innerSum_step_term n s m

theorem innerSumEval : InnerSumEval := by
  intro n m
  induction n with
  | zero => exact innerSum_zero m
  | succ n ih =>
    rw [innerSum_succ, ih, ← zpow_add₀ RatFunc.X_ne_zero]
    congr 1
    push_cast
    ring

end SlTwoYangBaxter


noncomputable section

namespace SlTwoYangBaxter

open QuantumSlTwo

def ybS (M N D E i : ℤ) : RatFunc ℚ :=
  (-1) ^ i * RatFunc.X ^ (-(i * i) + (2 * M + 2 * N + 2 * D + 1) * i - 4 * D * N) *
    (qFact M * qFact (M - E) /
      (qFact i * qFact (N - i) * qFact (D - i) * qFact (M - E - i) * qFact (E + i)))

def YBLeftReduction : Prop :=
  ∀ (M N P : ℕ) (D E : ℤ), D ≤ P → E ≤ M → 0 ≤ (N : ℤ) + E →
    ∑ K ∈ Finset.range (P + 1), ybGL M N D E K = ∑ i ∈ Finset.range (P + 1), ybS M N D E i

def YBRightReduction : Prop :=
  ∀ (M N : ℕ) (D E : ℤ), E ≤ M → 0 ≤ (N : ℤ) + E →
    ∑ L ∈ Finset.range (M + 1), ybGR M N D E L =
      ∑ i ∈ Finset.range (M + 1), ybS N M (D + E) (-E) i

end SlTwoYangBaxter


noncomputable section

namespace SlTwoYangBaxter

open QuantumSlTwo

theorem ybRatio_mul_ybS {M N D E : ℤ} (hM : 0 ≤ M) (hME : E ≤ M) (i : ℤ) :
    ybRatio M N D E * ybS M N D E i = ybS N M (D + E) (-E) (i + E) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hm : (-1 : RatFunc ℚ) ≠ 0 := by norm_num
  unfold ybRatio ybS
  refine (regroup2 _ _ _ _ _ _).trans ?_
  have e1 : N - (i + E) + E = N - i := by ring
  have e2 : M - (i + E) = M - E - i := by ring
  have e3 : D + E - (i + E) = D - i := by ring
  have e4 : N - -E - (i + E) = N - i := by ring
  have e5 : -E + (i + E) = i := by ring
  have e6 : N - -E = N + E := by ring
  rw [e2, e3, e4, e5, e6]
  congr 1
  congr 1
  · rw [← zpow_add₀ hm, add_comm]
  · rw [← zpow_add₀ hX]
    congr 1
    ring
  · have n1 := qFact_ne_zero hM
    have n2 := qFact_ne_zero (show 0 ≤ M - E by omega)
    rw [div_mul_div_comm, show qFact (N + E) * qFact N * (qFact M * qFact (M - E)) =
      (qFact M * qFact (M - E)) * (qFact (N + E) * qFact N) by ring,
      mul_div_mul_left _ _ (mul_ne_zero n1 n2), add_comm E i]
    ring

theorem ybS_eq_zero {M N D E i : ℤ}
    (h : i < 0 ∨ N - i < 0 ∨ D - i < 0 ∨ M - E - i < 0 ∨ E + i < 0) : ybS M N D E i = 0 := by
  unfold ybS
  rcases h with h | h | h | h | h <;> simp [qFact_of_neg h]

theorem ratio_mul_sum_ybS {M N P : ℕ} {D E : ℤ} (hD : D ≤ P) (hE : E ≤ M) :
    ybRatio M N D E * ∑ i ∈ Finset.range (P + 1), ybS M N D E i =
      ∑ j ∈ Finset.range (M + 1), ybS N M (D + E) (-E) j := by
  rw [Finset.mul_sum]
  simp_rw [ybRatio_mul_ybS (Nat.cast_nonneg M) hE]
  have nz : ∀ j : ℤ, ybS N M (D + E) (-E) j ≠ 0 →
      0 ≤ j ∧ 0 ≤ (M : ℤ) - j ∧ 0 ≤ D + E - j ∧ 0 ≤ -E + j := by
    intro j hj
    by_contra hn
    exact hj (ybS_eq_zero (by omega))
  refine Finset.sum_bij_ne_zero (fun i _ _ => ((i : ℤ) + E).toNat) ?_ ?_ ?_ ?_
  · intro i _ hi
    have := nz _ hi
    rw [Finset.mem_range]
    omega
  · intro i₁ _ h₁ i₂ _ h₂ h
    have := nz _ h₁
    have := nz _ h₂
    omega
  · intro j hj hg
    have := nz _ hg
    rw [Finset.mem_range] at hj
    refine ⟨(j - E).toNat, Finset.mem_range.2 (by omega), ?_, by omega⟩
    rw [show (((j : ℤ) - E).toNat : ℤ) + E = j by omega]
    exact hg
  · intro i _ hi
    have := nz _ hi
    rw [show ((((i : ℤ) + E).toNat : ℕ) : ℤ) = (i : ℤ) + E by omega]

theorem ybGR_eq (M N D E L : ℤ) : ybGR M N D E L = ybGL N M (D + E) (-E) L := by
  unfold ybGR ybGL
  ring_nf

theorem rightReduction_of_left (HL : YBLeftReduction) : YBRightReduction := by
  intro M N D E hE hNE
  have hsub : Finset.range (M + 1) ⊆ Finset.range (max M (D + E).toNat + 1) :=
    fun x hx => by
      rw [Finset.mem_range] at hx ⊢
      exact lt_of_lt_of_le hx (Nat.add_le_add_right (le_max_left _ _) 1)
  have h1 : ∑ L ∈ Finset.range (M + 1), ybGR M N D E L =
      ∑ L ∈ Finset.range (max M (D + E).toNat + 1), ybGR M N D E L := by
    refine Finset.sum_subset hsub fun L hL hn => ?_
    rw [Finset.mem_range] at hL hn
    rw [ybGR_eq]
    unfold ybGL
    rw [qFact_of_neg (show (M : ℤ) - L < 0 by omega)]
    simp
  have h2 : ∑ i ∈ Finset.range (M + 1), ybS N M (D + E) (-E) i =
      ∑ i ∈ Finset.range (max M (D + E).toNat + 1), ybS N M (D + E) (-E) i := by
    refine Finset.sum_subset hsub fun i hi hn => ?_
    rw [Finset.mem_range] at hi hn
    exact ybS_eq_zero (Or.inr (Or.inl (by omega)))
  have hP : D + E ≤ ((max M (D + E).toNat : ℕ) : ℤ) :=
    le_trans (Int.self_le_toNat _) (by exact_mod_cast le_max_right _ _)
  rw [h1, h2]
  simp_rw [ybGR_eq]
  exact HL N M _ (D + E) (-E) hP (by omega) (by omega)

theorem transform_of_reductions (HL : YBLeftReduction) (HR : YBRightReduction) :
    YBTransformIdentity := by
  intro M N P D E hD hE hNE
  rw [HL M N P D E hD hE hNE, HR M N D E hE hNE]
  exact ratio_mul_sum_ybS hD hE

end SlTwoYangBaxter


namespace SlTwoYangBaxter

theorem yangBaxter_of_reductions (HL : YBLeftReduction) (HR : YBRightReduction) :
    SlTwoBraidRep.YangBaxterStatement :=
  yangBaxter_of_transform (transform_of_reductions HL HR)

theorem yangBaxter_of_leftReduction (HL : YBLeftReduction) : SlTwoBraidRep.YangBaxterStatement :=
  yangBaxter_of_reductions HL (rightReduction_of_left HL)

end SlTwoYangBaxter

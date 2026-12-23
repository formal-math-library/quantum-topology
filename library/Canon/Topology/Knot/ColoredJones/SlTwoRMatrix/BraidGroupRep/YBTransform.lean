import Canon.Topology.Knot.ColoredJones.SlTwoRMatrix.BraidGroupRep.YBLink
import Canon.Topology.Knot.ColoredJones.SlTwoRMatrix.BraidGroupRep.QVandermonde

noncomputable section

namespace SlTwoYangBaxter

open QuantumSlTwo

/-- For `n ≥ 0` and every `k`: `[n choose k] = {n}! / ({k}! {n - k}!)`. -/
theorem qBinom_eq_fact_div {n : ℤ} (hn : 0 ≤ n) (k : ℤ) :
    qBinom n k = qFact n / (qFact k * qFact (n - k)) := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [QBinomial.qBinom_of_neg hk, qFact_of_neg hk]
    simp
  rcases lt_or_ge n k with hkn | hkn
  · rw [QBinomial.qBinom_eq_zero_of_lt hn hkn, qFact_of_neg (show n - k < 0 by omega)]
    simp
  · rw [QBinomial.qBinom_eq_div hk hkn]
    rfl

/-- For `m, t ≥ 0`: `{m}_t = {m}! / {m - t}!`. -/
theorem qFalling_eq_fact_div {m t : ℤ} (hm : 0 ≤ m) (ht : 0 ≤ t) :
    qFalling m t = qFact m / qFact (m - t) := by
  rcases lt_or_ge m t with hmt | hmt
  · rw [QBinomial.qFalling_eq_zero_of_lt hm hmt, qFact_of_neg (show m - t < 0 by omega)]
    simp
  · have hs := QBinomial.qFalling_self_split ht hmt
    have h0 := qFact_ne_zero (show 0 ≤ m - t by omega)
    rw [qFact, qFact, hs]
    unfold qFact at h0
    field_simp

end SlTwoYangBaxter

noncomputable section

namespace SlTwoYangBaxter

open QuantumSlTwo

/-- The part of a left term that depends on the shift `K`. -/
def ybPartL (n₂ a₁ a₂ z₂ z₃ K : ℤ) : RatFunc ℚ :=
  (-1) ^ K * RatFunc.X ^ (K * K - (2 * (n₂ - 1 - 2 * a₂) + 2 * (a₁ - z₃) + 2 * (a₂ - z₂) - 1) * K) *
    (qFact (a₂ + K) / (qFact K * qFact (a₁ - z₃ - K) * qFact (K + (a₂ - z₂)) *
      qFact (n₂ - 1 - a₂ - K)))

/-- The prefactor of a left term, free of the shift. -/
def ybPreL (n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ : ℤ) : RatFunc ℚ :=
  (-1) ^ ((a₁ - z₃) + (a₂ - z₂)) * RatFunc.X ^ (-((n₁ - 1 - 2 * a₁) * (n₂ - 1 - 2 * a₂) +
    (n₁ - 1 - 2 * a₁) * (n₃ - 1 - 2 * a₃) + (n₂ - 1 - 2 * a₂) * (n₃ - 1 - 2 * a₃) -
    2 * (n₂ - 1 - 2 * a₂) * (a₁ - z₃) + (a₁ - z₃) * (a₁ - z₃ - 1) + (a₂ - z₂) * (a₂ - z₂ - 1))) *
    (qFact (n₁ - 1 - z₃) * qFact z₁ * qFact (n₂ - 1 - z₂) /
      (qFact a₂ * qFact (n₁ - 1 - a₁) * qFact a₃))

/-- Regrouping a product of three products of three factors. -/
theorem regroup3 (s₁ x₁ q₁ s₂ x₂ q₂ s₃ x₃ q₃ : RatFunc ℚ) :
    s₁ * x₁ * q₁ * (s₂ * x₂ * q₂) * (s₃ * x₃ * q₃) =
      s₁ * s₂ * s₃ * (x₁ * x₂ * x₃) * (q₁ * q₂ * q₃) := by ring

/-- Regrouping a product of two products of three factors. -/
theorem regroup2 (s₁ x₁ q₁ s₂ x₂ q₂ : RatFunc ℚ) :
    s₁ * x₁ * q₁ * (s₂ * x₂ * q₂) = s₁ * s₂ * (x₁ * x₂) * (q₁ * q₂) := by ring

/-- The left term at the shift `K` is the prefactor times the part in `K`. -/
theorem termL_eq_fact {n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ K : ℕ} (ha₁ : a₁ < n₁)
    (h : a₁ + a₂ + a₃ = z₁ + z₂ + z₃) (hK : z₃ + K ≤ a₁) (hn₂ : a₂ + K < n₂) :
    termL n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₃ (a₂ + K) =
      ybPreL n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ * ybPartL n₂ a₁ a₂ z₂ z₃ K := by
  have e1 : bp n₁ n₂ a₁ a₂ (a₂ + K) = fPlus n₁ n₂ a₁ a₂ K := by
    unfold bp; congr 1; push_cast; ring
  have e2 : bp n₁ n₃ (a₁ + a₂ - (a₂ + K)) a₃ (a₁ + a₂ - (a₂ + K) + a₃ - z₃) =
      fPlus n₁ n₃ ((a₁ : ℤ) - K) a₃ ((a₁ : ℤ) - K - z₃) := by
    unfold bp; congr 1 <;> omega
  have e3 : bp n₂ n₃ (a₂ + K) (a₁ + a₂ - (a₂ + K) + a₃ - z₃) z₁ =
      fPlus n₂ n₃ ((a₂ : ℤ) + K) ((a₁ : ℤ) - K + a₃ - z₃) (K + ((a₂ : ℤ) - z₂)) := by
    unfold bp; congr 1 <;> omega
  unfold termL
  rw [e1, e2, e3, fPlus_eq_fact _ (by omega) (by omega), fPlus_eq_fact _ (by omega) (by omega),
    fPlus_eq_fact _ (by omega) (by omega)]
  rcases lt_or_ge ((K : ℤ) + ((a₂ : ℤ) - z₂)) 0 with hE | hE
  · simp [ybPartL, qFact_of_neg hE]
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hm : (-1 : RatFunc ℚ) ≠ 0 := by norm_num
  unfold ybPreL ybPartL
  refine (regroup3 _ _ _ _ _ _ _ _ _).trans (Eq.trans ?_ (regroup2 _ _ _ _ _ _).symm)
  congr 1
  congr 1
  · rw [← zpow_add₀ hm, ← zpow_add₀ hm, ← zpow_add₀ hm]
    congr 1
    ring
  · rw [← zpow_add₀ hX, ← zpow_add₀ hX, ← zpow_add₀ hX]
    congr 1
    ring
  · have r1 : (n₁ : ℤ) - 1 + ((a₁ : ℤ) - K - z₃) - ((a₁ : ℤ) - K) = n₁ - 1 - z₃ := by ring
    have r2 : (n₁ : ℤ) - 1 - ((a₁ : ℤ) - K) = n₁ - 1 + K - a₁ := by ring
    have r3 : (a₃ : ℤ) + ((a₁ : ℤ) - K - z₃) = (a₁ : ℤ) - K + a₃ - z₃ := by ring
    have r4 : (a₁ : ℤ) - K + a₃ - z₃ + (K + ((a₂ : ℤ) - z₂)) = z₁ := by omega
    have r5 : (n₂ : ℤ) - 1 + (K + ((a₂ : ℤ) - z₂)) - (a₂ + K) = n₂ - 1 - z₂ := by ring
    have r6 : (n₂ : ℤ) - 1 - (a₂ + K) = n₂ - 1 - a₂ - K := by ring
    have r7 : (a₁ : ℤ) - K - z₃ = a₁ - z₃ - K := by ring
    rw [r1, r2, r3, r4, r5, r6, r7]
    have n1 := qFact_ne_zero (show (0 : ℤ) ≤ n₁ - 1 + K - a₁ by omega)
    have n2 := qFact_ne_zero (show (0 : ℤ) ≤ a₁ - K + a₃ - z₃ by omega)
    have n3 := qFact_ne_zero (show (0 : ℤ) ≤ a₂ by omega)
    have n4 := qFact_ne_zero (show (0 : ℤ) ≤ K by omega)
    have n5 := qFact_ne_zero (show (0 : ℤ) ≤ n₁ - 1 - a₁ by omega)
    have n6 := qFact_ne_zero (show (0 : ℤ) ≤ a₃ by omega)
    have n7 := qFact_ne_zero (show (0 : ℤ) ≤ a₁ - z₃ - K by omega)
    have n8 := qFact_ne_zero hE
    have n9 := qFact_ne_zero (show (0 : ℤ) ≤ n₂ - 1 - a₂ - K by omega)
    field_simp

end SlTwoYangBaxter

noncomputable section

namespace SlTwoYangBaxter

open QuantumSlTwo

/-- The part of a right term that depends on the shift `L`. -/
def ybPartR (n₂ a₂ a₃ z₁ z₂ L : ℤ) : RatFunc ℚ :=
  (-1) ^ L * RatFunc.X ^ (L * L - (2 * (z₁ - a₃) - 2 * (n₂ - 1 - 2 * a₂) - 2 * (a₂ - z₂) - 1) * L) *
    (qFact (n₂ - 1 - a₂ + L) / (qFact L * qFact (z₁ - a₃ - L) * qFact (L + (z₂ - a₂)) *
      qFact (a₂ - L)))

/-- The prefactor of a right term, free of the shift. -/
def ybPreR (n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ : ℤ) : RatFunc ℚ :=
  (-1) ^ ((z₁ - a₃) - (a₂ - z₂)) * RatFunc.X ^ (-((n₁ - 1 - 2 * a₁) * (n₂ - 1 - 2 * a₂) +
    (n₁ - 1 - 2 * a₁) * (n₃ - 1 - 2 * a₃) + (n₂ - 1 - 2 * a₂) * (n₃ - 1 - 2 * a₃) +
    2 * (n₂ - 1 - 2 * a₂) * (z₁ - a₃) + (z₁ - a₃) * (z₁ - a₃ - 1) + (a₂ - z₂) * (a₂ - z₂ + 1))) *
    (qFact z₁ * qFact z₂ * qFact (n₁ - 1 - z₃) /
      (qFact a₃ * qFact (n₂ - 1 - a₂) * qFact (n₁ - 1 - a₁)))

/-- The right term at the shift `L` is the prefactor times the part in `L`. -/
theorem termR_eq_fact {n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ L : ℕ} (ha₁ : a₁ < n₁) (ha₂ : a₂ < n₂)
    (h : a₁ + a₂ + a₃ = z₁ + z₂ + z₃) (hL : L ≤ a₂) (hz : a₃ + L ≤ z₁)
    (hz' : z₁ ≤ a₁ + (a₃ + L)) :
    termR n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ (a₃ + L) =
      ybPreR n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ * ybPartR n₂ a₂ a₃ z₁ z₂ L := by
  have e1 : bp n₂ n₃ a₂ a₃ (a₃ + L) = fPlus n₂ n₃ a₂ a₃ L := by
    unfold bp; congr 1; push_cast; ring
  have e2 : bp n₁ n₃ a₁ (a₃ + L) z₁ =
      fPlus n₁ n₃ a₁ ((a₃ : ℤ) + L) ((z₁ : ℤ) - a₃ - L) := by
    unfold bp; congr 1; omega
  have e3 : bp n₁ n₂ (a₁ + (a₃ + L) - z₁) (a₂ + a₃ - (a₃ + L)) z₂ =
      fPlus n₁ n₂ ((a₁ : ℤ) + a₃ + L - z₁) ((a₂ : ℤ) - L) (L + ((z₂ : ℤ) - a₂)) := by
    unfold bp; congr 1 <;> omega
  unfold termR
  rw [e1, e2, e3, fPlus_eq_fact _ (by omega) (by omega), fPlus_eq_fact _ (by omega) (by omega),
    fPlus_eq_fact _ (by omega) (by omega)]
  rcases lt_or_ge ((L : ℤ) + ((z₂ : ℤ) - a₂)) 0 with hE | hE
  · simp [ybPartR, qFact_of_neg hE]
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hm : (-1 : RatFunc ℚ) ≠ 0 := by norm_num
  unfold ybPreR ybPartR
  refine (regroup3 _ _ _ _ _ _ _ _ _).trans (Eq.trans ?_ (regroup2 _ _ _ _ _ _).symm)
  congr 1
  congr 1
  · rw [← zpow_add₀ hm, ← zpow_add₀ hm, ← zpow_add₀ hm]
    congr 1
    ring
  · rw [← zpow_add₀ hX, ← zpow_add₀ hX, ← zpow_add₀ hX]
    congr 1
    ring
  · have r1 : (a₃ : ℤ) + L + ((z₁ : ℤ) - a₃ - L) = z₁ := by ring
    have r2 : (n₁ : ℤ) - 1 + ((z₁ : ℤ) - a₃ - L) - a₁ = n₁ - 1 - a₁ - a₃ - L + z₁ := by ring
    have r3 : (n₁ : ℤ) - 1 - ((a₁ : ℤ) + a₃ + L - z₁) = n₁ - 1 - a₁ - a₃ - L + z₁ := by ring
    have r4 : (a₂ : ℤ) - L + (L + ((z₂ : ℤ) - a₂)) = z₂ := by ring
    have r5 : (n₁ : ℤ) - 1 + (L + ((z₂ : ℤ) - a₂)) - ((a₁ : ℤ) + a₃ + L - z₁) = n₁ - 1 - z₃ := by
      omega
    have r6 : (n₂ : ℤ) - 1 + L - a₂ = n₂ - 1 - a₂ + L := by ring
    rw [r1, r2, r3, r4, r5, r6]
    have n1 := qFact_ne_zero (show (0 : ℤ) ≤ a₃ + L by omega)
    have n2 := qFact_ne_zero (show (0 : ℤ) ≤ n₁ - 1 - a₁ - a₃ - L + z₁ by omega)
    have n3 := qFact_ne_zero (show (0 : ℤ) ≤ a₃ by omega)
    have n4 := qFact_ne_zero (show (0 : ℤ) ≤ L by omega)
    have n5 := qFact_ne_zero (show (0 : ℤ) ≤ n₂ - 1 - a₂ by omega)
    have n6 := qFact_ne_zero (show (0 : ℤ) ≤ z₁ - a₃ - L by omega)
    have n7 := qFact_ne_zero (show (0 : ℤ) ≤ n₁ - 1 - a₁ by omega)
    have n8 := qFact_ne_zero hE
    have n9 := qFact_ne_zero (show (0 : ℤ) ≤ a₂ - L by omega)
    field_simp

end SlTwoYangBaxter

noncomputable section

namespace SlTwoYangBaxter

open QuantumSlTwo

/-- The left summand in the four parameters:
`(-1)^K X^{K² - (2(N - M) + 2D + 2E - 1)K} {M + K}! / ({K}! {D - K}! {K + E}! {N - K}!)`. -/
def ybGL (M N D E K : ℤ) : RatFunc ℚ :=
  (-1) ^ K * RatFunc.X ^ (K * K - (2 * (N - M) + 2 * D + 2 * E - 1) * K) *
    (qFact (M + K) / (qFact K * qFact (D - K) * qFact (K + E) * qFact (N - K)))

/-- The right summand in the four parameters: `(-1)^L X^{L² - (2(D + E) - 2(N - M) - 2E - 1)L}`
times `{N + L}! / ({L}! {D + E - L}! {L - E}! {M - L}!)`. -/
def ybGR (M N D E L : ℤ) : RatFunc ℚ :=
  (-1) ^ L * RatFunc.X ^ (L * L - (2 * (D + E) - 2 * (N - M) - 2 * E - 1) * L) *
    (qFact (N + L) / (qFact L * qFact (D + E - L) * qFact (L - E) * qFact (M - L)))

/-- The ratio of the two prefactors:
`(-1)^E X^{2DE + E² + E + 4(N - M)D + 2(N - M)E} {N + E}! {N}! / ({M}! {M - E}!)`. -/
def ybRatio (M N D E : ℤ) : RatFunc ℚ :=
  (-1) ^ E * RatFunc.X ^ (2 * D * E + E * E + E + 4 * (N - M) * D + 2 * (N - M) * E) *
    (qFact (N + E) * qFact N / (qFact M * qFact (M - E)))

/-- The transformation between the two terminating sums that remains of a Yang–Baxter entry:
for `M, N ≥ 0`, `E ≤ M`, `N + E ≥ 0` and any bound `P ≥ D`,
`ratio · ∑_{K ≤ P} gL(K) = ∑_{L ≤ M} gR(L)`. -/
def YBTransformIdentity : Prop :=
  ∀ (M N P : ℕ) (D E : ℤ), D ≤ P → E ≤ M → 0 ≤ (N : ℤ) + E →
    ybRatio M N D E * ∑ K ∈ Finset.range (P + 1), ybGL M N D E K =
      ∑ L ∈ Finset.range (M + 1), ybGR M N D E L

/-- The left one-sum side is its prefactor times the sum of the parts in the shift. -/
theorem sumL_eq_pre_mul {n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ : ℕ} (ha₁ : a₁ < n₁) (hz₁ : z₁ < n₃)
    (h : a₁ + a₂ + a₃ = z₁ + z₂ + z₃) :
    sumL n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₃ = ybPreL n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ *
      ∑ K ∈ Finset.range (a₁ + 1), ybPartL n₂ a₁ a₂ z₂ z₃ K := by
  rw [sumL_eq_sum_K ha₁, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  split_ifs with hc
  · exact termL_eq_fact ha₁ h hc.1 hc.2.1
  · have hz : ybPartL n₂ a₁ a₂ z₂ z₃ K = 0 := by
      unfold ybPartL
      rcases (show (a₁ : ℤ) - z₃ - K < 0 ∨ (n₂ : ℤ) - 1 - a₂ - K < 0 ∨
          (K : ℤ) + ((a₂ : ℤ) - z₂) < 0 by omega) with h' | h' | h' <;>
        simp [qFact_of_neg h']
    rw [hz, mul_zero]

/-- The right one-sum side is its prefactor times the sum of the parts in the shift. -/
theorem sumR_eq_pre_mul {n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ : ℕ} (ha₁ : a₁ < n₁) (ha₂ : a₂ < n₂)
    (hz₁ : z₁ < n₃) (h : a₁ + a₂ + a₃ = z₁ + z₂ + z₃) :
    sumR n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ = ybPreR n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ *
      ∑ L ∈ Finset.range (a₂ + 1), ybPartR n₂ a₂ a₃ z₁ z₂ L := by
  rw [sumR_eq_sum_L ha₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun L hL => ?_
  rw [Finset.mem_range] at hL
  split_ifs with hc
  · exact termR_eq_fact ha₁ ha₂ h (by omega) hc.1 hc.2.1
  · have hz : ybPartR n₂ a₂ a₃ z₁ z₂ L = 0 := by
      unfold ybPartR
      rcases (show (z₁ : ℤ) - a₃ - L < 0 ∨ (L : ℤ) + ((z₂ : ℤ) - a₂) < 0 by omega)
        with h' | h' <;> simp [qFact_of_neg h']
    rw [hz, mul_zero]

end SlTwoYangBaxter

noncomputable section

namespace SlTwoYangBaxter

open QuantumSlTwo

/-- The left part in the shift is the left summand in the four parameters. -/
theorem ybPartL_eq (n₂ a₁ a₂ z₂ z₃ K : ℤ) :
    ybPartL n₂ a₁ a₂ z₂ z₃ K = ybGL a₂ (n₂ - 1 - a₂) (a₁ - z₃) (a₂ - z₂) K := by
  unfold ybPartL ybGL
  ring_nf

/-- The right part in the shift is the right summand in the four parameters, when
`z₁ - a₃ = D + (a₂ - z₂)`. -/
theorem ybPartR_eq {n₂ a₂ a₃ z₁ z₂ D : ℤ} (hD : z₁ - a₃ = D + (a₂ - z₂)) (L : ℤ) :
    ybPartR n₂ a₂ a₃ z₁ z₂ L = ybGR a₂ (n₂ - 1 - a₂) D (a₂ - z₂) L := by
  unfold ybPartR ybGR
  rw [hD]
  ring_nf

/-- Under weight conservation the left prefactor is the right prefactor times the ratio. -/
theorem ybPreL_eq {n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ : ℕ} (ha₁ : a₁ < n₁) (ha₂ : a₂ < n₂)
    (h : a₁ + a₂ + a₃ = z₁ + z₂ + z₃) :
    ybPreL n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ = ybPreR n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ *
      ybRatio a₂ ((n₂ : ℤ) - 1 - a₂) ((a₁ : ℤ) - z₃) ((a₂ : ℤ) - z₂) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hm : (-1 : RatFunc ℚ) ≠ 0 := by norm_num
  have hz : (z₁ : ℤ) = a₁ + a₂ + a₃ - z₂ - z₃ := by omega
  unfold ybPreL ybPreR ybRatio
  refine Eq.trans ?_ (regroup2 _ _ _ _ _ _).symm
  congr 1
  congr 1
  · rw [← zpow_add₀ hm, hz]
    congr 1
    ring
  · rw [← zpow_add₀ hX, hz]
    congr 1
    ring
  · have r1 : (n₂ : ℤ) - 1 - a₂ + (a₂ - z₂) = n₂ - 1 - z₂ := by ring
    have r2 : (a₂ : ℤ) - (a₂ - z₂) = z₂ := by ring
    rw [r1, r2]
    have n1 := qFact_ne_zero (show (0 : ℤ) ≤ a₂ by omega)
    have n2 := qFact_ne_zero (show (0 : ℤ) ≤ n₁ - 1 - a₁ by omega)
    have n3 := qFact_ne_zero (show (0 : ℤ) ≤ a₃ by omega)
    have n4 := qFact_ne_zero (show (0 : ℤ) ≤ z₂ by omega)
    have n5 := qFact_ne_zero (show (0 : ℤ) ≤ n₂ - 1 - a₂ by omega)
    field_simp

/-- The transformation between the two terminating sums gives the Yang–Baxter sum identity. -/
theorem ybSumIdentity_of_transform (H : YBTransformIdentity) : YBSumIdentity := by
  intro n₁ n₂ n₃ a₁ a₂ a₃ z₁ z₂ z₃ ha₁ ha₂ _ hz₁ hz₂ _ h
  rw [sumL_eq_pre_mul ha₁ hz₁ h, sumR_eq_pre_mul ha₁ ha₂ hz₁ h, ybPreL_eq ha₁ ha₂ h, mul_assoc]
  congr 1
  have HH := H a₂ (n₂ - 1 - a₂) a₁ ((a₁ : ℤ) - z₃) ((a₂ : ℤ) - z₂) (by omega) (by omega)
    (by omega)
  have hN : ((n₂ - 1 - a₂ : ℕ) : ℤ) = (n₂ : ℤ) - 1 - a₂ := by omega
  rw [hN] at HH
  have hD : (z₁ : ℤ) - a₃ = ((a₁ : ℤ) - z₃) + ((a₂ : ℤ) - z₂) := by omega
  simp only [ybPartL_eq, ybPartR_eq hD]
  exact HH

end SlTwoYangBaxter

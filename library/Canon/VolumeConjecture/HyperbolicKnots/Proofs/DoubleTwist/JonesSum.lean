/-
Kashaev's invariants of a double twist knot as a sum over two bands.
-/
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.Gauge
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.RootSum
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.OpenSum

/-!
# Kashaev's invariants of double twist knots

The open vertex sum of a diagram with two bands is the Laurent polynomial `twoBandSum`.  So
Kashaev's invariant of the knot has the absolute value of this sum at a root of unity, which is a
sum over one colour for each band and an inner index.

## Main results

* `KashaevVolumeConjecture.DoubleTwist.norm_ofLink_eq_twoBandSum`: the sum for two bands.
* `KashaevVolumeConjecture.DoubleTwist.norm_ofLink_eq_bandSum`: the sum over colours.
-/

open Finset
open scoped Manifold

namespace KashaevVolumeConjecture.DoubleTwist

/-- **Kashaev's invariant of a double twist knot** has the absolute value of the sum over the ends
of the two bands. -/
theorem norm_ofLink_eq_twoBandSum {k l : ℤ} (hk : k ≠ 0) (hl : l ≠ 0)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : Knot.IsDoubleTwist k l K) (N : ℕ) {q : ℂˣ}
    (hq : (q : ℂ) = TwistKnots.unitRoot (N + 1)) :
    ‖Kashaev.ofLink K (N + 1)‖ =
      ‖twoBandSum N q (decide (l < 0)) (!decide (0 < k)) l.natAbs k.natAbs‖ := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.2 hl)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.2 hk)
  obtain ⟨o, ho⟩ := h
  have hD := Checks.DoubleTwist.doubleTwistDiagram_eq k l
  rw [hn, hm] at hD ⊢
  generalize Knot.doubleTwistDiagram k l = D at o ho hD
  subst hD
  obtain ⟨C, h1, h2⟩ := exists_chart (decide (l < 0)) (decide (0 < k)) n m
  exact norm_ofLink_eq_of_openSum ho (Checks.DoubleTwist.loops_bands _ _ (by omega))
    C.isTurning_turn (C.cycleSum_west (Or.inl rfl))
    (Z := fun R _ q => twoBandSum N q (decide (l < 0)) (!decide (0 < k)) (n + 1) (m + 1))
    (fun f q => map_twoBandSum f N q _ _ _ _)
    (fun hη hφ => C.sum_vertexWeight_eq_twoBandSum hη hφ h1 h2) hq

/-- The powers of the full twist exist. -/
theorem exists_twistVector {N : ℕ} (hN : 1 < N) : ∃ v : ℤ → ℕ → ℂ,
    (∀ j < N, v 0 j = if j = 0 then 1 else 0) ∧ ∀ r, ∀ j < N, v (r + 1) j =
      ∑ i ∈ range (j + 1), TwistKnots.twistEntry (TwistKnots.unitRoot N) j i * v r i := by
  have h0 : TwistKnots.jetSum N (TwistKnots.sineWeight N) 0 ≠ 0 := by
    rw [TwistKnots.jetSum_sineWeight_zero hN]
    simp [Real.pi_ne_zero, show N ≠ 0 by omega]
  refine ⟨fun r j => TwistKnots.jetSum N
    (fun x => TwistKnots.sineWeight N x * TwistKnots.gaussExp N x ^ r) j /
      TwistKnots.jetSum N (TwistKnots.sineWeight N) 0, fun j hj => ?_, fun r j hj => ?_⟩
  · simp only [zpow_zero, mul_one]
    split_ifs with h
    · rw [h, div_self h0]
    · rw [TwistKnots.jetSum_sineWeight_of_ne_zero h hj, zero_div]
  · have hd : Differentiable ℂ fun x => TwistKnots.sineWeight N x * TwistKnots.gaussExp N x ^ r :=
      (TwistKnots.differentiable_sineWeight N).fun_mul fun x =>
        ((TwistKnots.differentiable_gaussExp N) x).zpow (.inl (TwistKnots.gaussExp_ne_zero x))
    simp only [zpow_add_one₀ (TwistKnots.gaussExp_ne_zero _), ← mul_assoc]
    rw [← TwistKnots.sum_twistEntry_mul_jetSum hd hj, sum_div]
    exact sum_congr rfl fun i _ => mul_div_assoc _ _ _

/-- **Kashaev's invariants of the double twist knots** as sums over the colours of the two bands and
one inner index. -/
theorem norm_ofLink_eq_bandSum {k l : ℤ} (hk : k ≠ 0) (hl : l ≠ 0)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : Knot.IsDoubleTwist k l K) {N : ℕ} (hN : 1 < N) :
    ‖Kashaev.ofLink K N‖ = (N / (4 * Real.pi)) ^ 2 * ‖∑ i ∈ range N,
      TwistKnots.bandSum N i k * TwistKnots.bandSum N i l / TwistKnots.sineProduct N i ^ 4‖ := by
  obtain ⟨v, h0, hv⟩ := exists_twistVector hN
  rw [← TwistKnots.norm_sum_mul_conj hN h0 hv]
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  rw [Nat.succ_eq_add_one] at *
  rw [norm_ofLink_eq_twoBandSum hk hl h M
    (q := Units.mk0 (TwistKnots.unitRoot (M + 1)) (Complex.exp_ne_zero _)) rfl,
    twoBandSum_unitRoot h0 hv _ rfl,
    show (if decide (l < 0) then (l.natAbs : ℤ) else -l.natAbs) = -l by
      split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> omega,
    show (if (!decide (0 < k)) then -(k.natAbs : ℤ) else k.natAbs) = k by
      split_ifs with h <;> simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h <;> omega,
    ← Complex.norm_conj, map_sum]
  simp only [map_mul, Complex.conj_conj, mul_comm]

end KashaevVolumeConjecture.DoubleTwist

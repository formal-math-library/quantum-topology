import Canon.Lemmas.Hyperbolic.TetrahedronVolume
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.LatticeDerivative
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.WeightBound

/-!
# The terms of a double twist knot near the boundary of the simplex

The sum of a double twist knot has terms at the lattice points of a simplex and others beyond one of
its faces.  Near the boundary of the simplex and beyond it their exponential rate is at most
`6 Λ (π / 3) / π`, four regular ideal tetrahedra over `2 π`.

## Main results

* `KashaevVolumeConjecture.DoubleTwist.exists_norm_mixedDeriv_simplexTerm_le_exp`: near the
  boundary.
* `KashaevVolumeConjecture.DoubleTwist.eventually_sineProduct_quotient_le`: beyond the face.
-/

noncomputable section

open Filter Set Topology
open Hyperbolic
open KashaevVolumeConjecture.LatticeSaddle (mixedDeriv)
open VolumeConjecture.Expansion (cellCenter complexPoint)
open WRT.FigureEightAsymptotics (sineProduct)
open scoped Real

namespace KashaevVolumeConjecture.DoubleTwist

open TwistKnots

variable {α β γ δ ε : ℝ}

/-- The volume of an ideal tetrahedron, flat ones included, is at most that of the regular one. -/
theorem lobachevsky_add_add_le_of_nonneg (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (h : α + β + γ = π) :
    lobachevsky α + lobachevsky β + lobachevsky γ ≤ 3 * lobachevsky (π / 3) := by
  have h0 : 0 ≤ 3 * lobachevsky (π / 3) := by
    linarith [three_mul_lobachevsky_pi_div_three_bounds.1]
  rcases hα.eq_or_lt with rfl | hα
  · rw [show γ = π - β by linarith, lobachevsky_pi_sub, lobachevsky_zero]
    linarith
  rcases hβ.eq_or_lt with rfl | hβ
  · rw [show γ = π - α by linarith, lobachevsky_pi_sub, lobachevsky_zero]
    linarith
  rcases hγ.eq_or_lt with rfl | hγ
  · rw [show β = π - α by linarith, lobachevsky_pi_sub, lobachevsky_zero]
    linarith
  exact lobachevsky_add_add_le hα hβ hγ h

/-- Four angles between `0` and `π` of sum `2 π`. -/
theorem sum_lobachevsky_le_of_sum_eq (hα : α ∈ Icc 0 π) (hβ : β ∈ Icc 0 π) (hγ : γ ∈ Icc 0 π)
    (hδ : δ ∈ Icc 0 π) (h : α + β + γ + δ = 2 * π) :
    lobachevsky α + lobachevsky β + lobachevsky γ + lobachevsky δ ≤ 3 * lobachevsky (π / 3) := by
  have key : ∀ {a b c d : ℝ}, a ∈ Icc 0 π → b ∈ Icc 0 π → c ∈ Icc 0 π → d ∈ Icc 0 π →
      a + b + c + d = 2 * π → a + b ≤ π → lobachevsky a + lobachevsky b + lobachevsky c +
        lobachevsky d ≤ 3 * lobachevsky (π / 3) := by
    intro a b c d ha hb hc hd hsum hab
    have h1 := lobachevsky_add_add_le_of_nonneg ha.1 hb.1 (γ := π - (a + b)) (by linarith) (by ring)
    have h2 := lobachevsky_add_le (x := π - c) (y := π - d) (by linarith [hc.2])
      (by linarith [hd.2]) (by linarith)
    rw [show π - c + (π - d) = a + b by linarith, lobachevsky_pi_sub, lobachevsky_pi_sub] at h2
    rw [lobachevsky_pi_sub] at h1
    linarith
  rcases le_total (α + β) π with h1 | h1
  · exact key hα hβ hγ hδ h h1
  · have := key hγ hδ hα hβ (by linarith) (by linarith)
    linarith

/-- Four angles of sum about `π`, one of them about `0`. -/
theorem exists_sum_lobachevsky_le (hε : 0 < ε) : ∃ δ > 0, ∀ θ : Fin 4 → ℝ, (∀ i, 0 ≤ θ i) →
    ∑ i, θ i ≤ π → π - δ ≤ ∑ i, θ i → (∃ j, θ j ≤ δ) →
      ∑ i, lobachevsky (θ i) ≤ 3 * lobachevsky (π / 3) + ε := by
  obtain ⟨η, hη, hΛ⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := π)).uniformContinuousOn_of_continuous
      lobachevsky_continuous.continuousOn) (ε / 2) (by positivity)
  have key : ∀ x a b c : ℝ, 0 ≤ x → 0 ≤ a → 0 ≤ b → 0 ≤ c → x ≤ η / 3 → x + a + b + c ≤ π →
      π - η / 3 ≤ x + a + b + c →
        lobachevsky x + lobachevsky a + lobachevsky b + lobachevsky c ≤
          3 * lobachevsky (π / 3) + ε := by
    intro x a b c hx ha hb hc hxη h1 h2
    have h3 := hΛ x ⟨hx, by linarith⟩ 0 ⟨le_rfl, Real.pi_pos.le⟩
      (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hx]; linarith)
    have h4 := hΛ a ⟨ha, by linarith⟩ (π - b - c) ⟨by linarith, by linarith⟩
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq] at h3 h4
    rw [lobachevsky_zero, sub_zero] at h3
    have h5 := lobachevsky_add_add_le_of_nonneg (α := π - b - c) (by linarith) hb hc (by ring)
    linarith [(abs_lt.1 h3).2, (abs_lt.1 h4).2]
  refine ⟨η / 3, by positivity, fun θ h0 h1 h2 ⟨j, hj⟩ => ?_⟩
  rw [Fin.sum_univ_four] at h1 h2 ⊢
  fin_cases j
  · exact key _ _ _ _ (h0 0) (h0 1) (h0 2) (h0 3) hj h1 h2
  · have := key _ _ _ _ (h0 1) (h0 0) (h0 2) (h0 3) hj (by linarith) (by linarith)
    linarith
  · have := key _ _ _ _ (h0 2) (h0 0) (h0 1) (h0 3) hj (by linarith) (by linarith)
    linarith
  · have := key _ _ _ _ (h0 3) (h0 0) (h0 1) (h0 2) hj (by linarith) (by linarith)
    linarith

/-- The products of sines in terms of Lobachevsky's function. -/
theorem eventually_abs_log_sineProduct_add_le (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop, ∀ n < N,
    |Real.log (sineProduct (2 * N) n) + N * (lobachevsky (π * (n / N)) / π)| ≤ N * ε := by
  have hπ := Real.pi_pos
  filter_upwards [VolumeConjecture.eventually_abs_logSinFactorial_sub_le (ε := π * ε)
    (by positivity)] with N hN n hn
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have e : Real.log (sineProduct (2 * N) n) + N * (lobachevsky (π * (n / N)) / π) =
      N / π * (π / N * VolumeConjecture.logSinFactorial N n + lobachevsky (n * (π / N))) := by
    rw [log_sineProduct hn, show (n : ℝ) * (π / N) = π * (n / N) by ring]
    field_simp
  rw [e, abs_mul, abs_of_pos (by positivity), show N * ε = N / π * (π * ε) by field_simp]
  exact mul_le_mul_of_nonneg_left (hN n (by omega)) (by positivity)

/-- A power of the level is small against an exponential. -/
theorem eventually_mul_pow_le_exp (D : ℝ) (m : ℕ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, D * (N : ℝ) ^ m ≤ Real.exp (N * ε) := by
  have h := ((isLittleO_pow_exp_pos_mul_atTop m hε).comp_tendsto
    tendsto_natCast_atTop_atTop).bound (c := 1 / (|D| + 1)) (by positivity)
  filter_upwards [h] with N hN
  simp only [Function.comp_apply, norm_pow, RCLike.norm_natCast, Real.norm_eq_abs,
    Real.abs_exp] at hN
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), mul_comm ε] at hN
  have h1 : D * (N : ℝ) ^ m ≤ |D| * (N : ℝ) ^ m :=
    mul_le_mul_of_nonneg_right (le_abs_self D) (by positivity)
  have h2 : (0 : ℝ) ≤ (N : ℝ) ^ m := by positivity
  linarith

/-- The angle at a lattice point is at most the corner. -/
theorem cornerIndex_div_le {N : ℕ} (hN : N ≠ 0) (κ : Fin 3 → ℤ) (i : Fin 4) :
    (cornerIndex N κ i : ℝ) / N ≤ (corner (complexPoint (cellCenter N κ) 0) i).re := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have h : ∀ j, (complexPoint (cellCenter N κ) 0 j).re = (2 * (κ j : ℝ) + 1) / (2 * N) := by
    simp only [VolumeConjecture.Expansion.complexPoint_apply, Pi.zero_apply, Complex.ofReal_zero,
      zero_mul, add_zero, Complex.ofReal_re, cellCenter, implies_true]
  fin_cases i <;> simp only [corner, cornerIndex, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val, Complex.sub_re, Complex.add_re, Complex.one_re, h] <;> push_cast <;>
    field_simp <;> linarith

/-- **The terms near the boundary of the simplex.** -/
theorem exists_norm_mixedDeriv_simplexTerm_le_exp (k l : ℤ) (hε : 0 < ε) :
    ∃ η > 0, ∀ᶠ N : ℕ in atTop, ∀ κ : Fin 3 → ℤ, (∀ i, 0 ≤ cornerIndex N κ i) →
      (∃ i, (corner (complexPoint (cellCenter N κ) 0) i).re ≤ η) →
        ‖mixedDeriv (simplexTerm N k l) (complexPoint (cellCenter N κ) 0)‖ ≤
          Real.exp (N * (6 * lobachevsky (π / 3) / π + ε)) := by
  have hπ := Real.pi_pos
  obtain ⟨D, hD0, hD⟩ := exists_norm_mixedDeriv_simplexTerm_le k l
  obtain ⟨δ, hδ0, hδ⟩ := exists_sum_lobachevsky_le (ε := π * (ε / 8)) (by positivity)
  refine ⟨δ / π, by positivity, ?_⟩
  filter_upwards [hD, eventually_abs_log_sineProduct_add_le (ε := ε / 32) (by positivity),
    eventually_mul_pow_le_exp D 10 (ε := ε / 2) (by positivity), eventually_ge_atTop 1,
    (tendsto_const_div_atTop_nhds_zero_nat π).eventually_le_const hδ0] with
    N hN hS hexp hN1 hδN κ hκ ⟨j, hj⟩
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hn : ∀ i, (cornerIndex N κ i).toNat < N := fun i => by
    have h := sum_cornerIndex N κ
    have h2 := Finset.single_le_sum (fun i _ => hκ i) (Finset.mem_univ i)
    omega
  have hcast : ∀ i, ((cornerIndex N κ i).toNat : ℝ) = cornerIndex N κ i := fun i => by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (hκ i)]
  refine (hN κ hκ).trans ?_
  have h1 : ∀ i, (sineProduct (2 * N) (cornerIndex N κ i).toNat ^ 2)⁻¹ ≤
      Real.exp (N * (2 * (lobachevsky (π * (cornerIndex N κ i / N)) / π) + ε / 16)) := fun i => by
    have h2 := (abs_le.1 (hS _ (hn i))).1
    rw [hcast] at h2
    rw [← Real.log_le_iff_le_exp (by have := sineProduct_pos (hn i); positivity), Real.log_inv,
      Real.log_pow]
    push_cast
    linarith
  have hsum : ∑ i, π * ((cornerIndex N κ i : ℝ) / N) = π - π / N := by
    rw [← Finset.mul_sum, ← Finset.sum_div, ← Int.cast_sum, sum_cornerIndex]
    push_cast
    field_simp
  have h2 := hδ (fun i => π * (cornerIndex N κ i / N)) (fun i => ?_)
    (by rw [hsum]; linarith [div_pos hπ hN0]) (by rw [hsum]; linarith) ⟨j, ?_⟩
  · calc D * N ^ 6 * ∏ i, (N * (sineProduct (2 * N) (cornerIndex N κ i).toNat ^ 2)⁻¹)
      _ ≤ D * N ^ 6 * ∏ i, (N * Real.exp
          (N * (2 * (lobachevsky (π * (cornerIndex N κ i / N)) / π) + ε / 16))) := by
        gcongr with i
        exact h1 i
      _ = D * N ^ 10 * Real.exp (∑ i,
          N * (2 * (lobachevsky (π * (cornerIndex N κ i / N)) / π) + ε / 16)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Real.exp_sum]
        ring
      _ ≤ Real.exp (N * (ε / 2)) * Real.exp (N * (6 * lobachevsky (π / 3) / π + ε / 2)) := by
        gcongr
        rw [← Finset.mul_sum]
        gcongr
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin]
        have h3 := div_le_div_of_nonneg_right h2 hπ.le
        rw [add_div, mul_div_cancel_left₀ _ hπ.ne', mul_div_assoc] at h3
        rw [mul_div_assoc, nsmul_eq_mul]
        push_cast
        linarith
      _ = _ := by
        rw [← Real.exp_add]
        ring_nf
  · have h3 : (0 : ℝ) ≤ cornerIndex N κ i := by exact_mod_cast hκ i
    positivity
  · have h3 := mul_le_mul_of_nonneg_left ((cornerIndex_div_le (by omega) κ j).trans hj) hπ.le
    rwa [mul_div_cancel₀ _ hπ.ne'] at h3

/-- **The terms beyond the simplex.** -/
theorem eventually_sineProduct_quotient_le (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop, ∀ a b c : ℕ,
    a + b < c → c < N →
      (sineProduct (2 * N) c * sineProduct (2 * N) (c - a - b - 1) /
        (sineProduct (2 * N) (c - a) * sineProduct (2 * N) (c - b))) ^ 2 ≤
          Real.exp (N * (6 * lobachevsky (π / 3) / π + ε)) := by
  have hπ := Real.pi_pos
  filter_upwards [eventually_abs_log_sineProduct_add_le (ε := ε / 16) (by positivity),
    eventually_abs_lobachevsky_sub_lt (ε := π * (ε / 8)) (by positivity) π] with
    N hS hΛ a b c hab hc
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, c = a + b + m + 1 := ⟨c - a - b - 1, by omega⟩
  rw [show a + b + m + 1 - a - b - 1 = m by omega, show a + b + m + 1 - a = b + m + 1 by omega,
    show a + b + m + 1 - b = a + m + 1 by omega]
  have p1 := sineProduct_pos hc
  have p2 := sineProduct_pos (N := N) (k := m) (by omega)
  have p3 := sineProduct_pos (N := N) (k := b + m + 1) (by omega)
  have p4 := sineProduct_pos (N := N) (k := a + m + 1) (by omega)
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow, Real.log_div (by positivity)
    (by positivity), Real.log_mul p1.ne' p2.ne', Real.log_mul p3.ne' p4.ne']
  have h1 := (abs_le.1 (hS _ hc)).2
  have h2 := (abs_le.1 (hS m (by omega))).2
  have h3 := (abs_le.1 (hS (b + m + 1) (by omega))).1
  have h4 := (abs_le.1 (hS (a + m + 1) (by omega))).1
  have hc' : (a : ℝ) + b + m + 1 ≤ N := by exact_mod_cast hc.le
  have hmem : ∀ x : ℝ, 0 ≤ x → x ≤ N → π * (x / N) ∈ Icc 0 π := fun x h0 h1 =>
    ⟨by positivity, mul_le_of_le_one_right hπ.le ((div_le_one hN0).2 h1)⟩
  have hmem' : ∀ x : ℝ, 0 ≤ x → x ≤ N → π - π * (x / N) ∈ Icc 0 π := fun x h0 h1 =>
    ⟨by linarith [(hmem x h0 h1).2], by linarith [(hmem x h0 h1).1]⟩
  have pa : (0 : ℝ) ≤ a := a.cast_nonneg
  have pb : (0 : ℝ) ≤ b := b.cast_nonneg
  have pm : (0 : ℝ) ≤ m := m.cast_nonneg
  have h5 := sum_lobachevsky_le_of_sum_eq (hmem' (a + b + m + 1) (by positivity) hc')
    (hmem' (m + 1) (by positivity) (by linarith)) (hmem (b + m + 1) (by positivity) (by linarith))
    (hmem (a + m + 1) (by positivity) (by linarith)) (by ring)
  have e : π * (((m : ℝ) + 1) / N) - π / N = π * (m / N) := by ring
  have h6 := (abs_lt.1 (hΛ (π * ((m + 1) / N)) (hmem _ (by positivity) (by linarith))
    (by rw [e]; exact hmem _ pm (by linarith)))).1
  rw [e] at h6
  rw [lobachevsky_pi_sub, lobachevsky_pi_sub] at h5
  push_cast at h1 h2 h3 h4 ⊢
  set L₁ := lobachevsky (π * (((a : ℝ) + b + m + 1) / N))
  set L₂ := lobachevsky (π * ((m : ℝ) / N))
  set L₃ := lobachevsky (π * (((b : ℝ) + m + 1) / N))
  set L₄ := lobachevsky (π * (((a : ℝ) + m + 1) / N))
  have h7 := mul_le_mul_of_nonneg_left (show -L₁ - L₂ + L₃ + L₄ ≤
    3 * lobachevsky (π / 3) + π * (ε / 8) by linarith) (by positivity : 0 ≤ (N : ℝ) / π)
  have e1 : (N : ℝ) / π * (-L₁ - L₂ + L₃ + L₄) =
      -(N * (L₁ / π)) - N * (L₂ / π) + N * (L₃ / π) + N * (L₄ / π) := by ring
  have e2 : (N : ℝ) / π * (3 * lobachevsky (π / 3) + π * (ε / 8)) =
      N * (6 * lobachevsky (π / 3) / π) / 2 + N * ε / 8 := by
    field_simp
    ring
  have h8 : 0 ≤ N * ε := by positivity
  rw [e1, e2] at h7
  linarith

end KashaevVolumeConjecture.DoubleTwist

end

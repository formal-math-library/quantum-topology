import Canon.Other.Proofs.Lemmas.QuantumInvariant.SeifertLatticeSum.LocalSum
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# A periodic partition of unity on the scaled lattice

Products of differences of smooth transitions give, for each `N`, smooth bumps of radius `1 / N`
round the points of `(1 / N) ℤ ^ n`; those with indices in `[0, N) ^ n` and their integer
translates sum to one, so a sum of an `r`-periodic function over `[0, r) ^ n` is the sum over the
lattice against these bumps. Every point has an integer translate near a stratum of the Weyl
denominator, uniformly on the unit cube.

## Main definitions

* `Canon.cubeBump`

## Main results

* `Canon.sum_periodic_eq_sum_bump`
* `Canon.exists_bump_in_blockNeighbourhood`
-/

noncomputable section

open scoped ContDiff Topology

namespace Canon

variable {n : ℕ}

/-- The difference of two smooth transitions: a bump of radius `1 / N` at the origin. -/
def gridBump (N : ℕ) (x : ℝ) : ℝ :=
  Real.smoothTransition ((N : ℝ) * x + 1) - Real.smoothTransition ((N : ℝ) * x)

/-- The bump round `j / N`, the product of the bumps of the coordinates. -/
def cubeBump (N : ℕ) (j : Fin n → ℕ) (t : Fin n → ℝ) : ℂ :=
  ∏ i, ((gridBump N (t i - (j i : ℝ) / N) : ℝ) : ℂ)

theorem gridBump_eq_zero {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : (N : ℝ)⁻¹ ≤ |x|) :
    gridBump N x = 0 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h, inv_le_iff_one_le_mul₀' hN'] at hx
    rw [gridBump, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  · rw [abs_of_neg h, inv_le_iff_one_le_mul₀' hN'] at hx
    rw [gridBump, Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]

/-- The bumps of one period and their translates by `-1, 0, 1` sum to one on the unit interval. -/
theorem sum_gridBump {N : ℕ} (hN : 0 < N) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    ∑ β ∈ Finset.Icc (-1 : ℤ) 1, ∑ j ∈ Finset.range N, gridBump N (t + β - (j : ℝ) / N) = 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have e : ∀ u : ℝ, ∑ j ∈ Finset.range N, gridBump N (u - (j : ℝ) / N) =
      Real.smoothTransition (N * u + 1) - Real.smoothTransition (N * u - N + 1) := by
    intro u
    have hterm : ∀ j : ℕ, gridBump N (u - (j : ℝ) / N) = Real.smoothTransition (N * u - j + 1) -
        Real.smoothTransition (N * u - (j + 1 : ℕ) + 1) := fun j => by
      rw [gridBump]
      congr 2
      · field_simp
      · push_cast
        field_simp
        ring
    simp only [hterm]
    rw [Finset.sum_range_sub' fun j : ℕ => Real.smoothTransition (N * u - j + 1)]
    simp
  rw [show (Finset.Icc (-1 : ℤ) 1) = {-1, 0, 1} by rfl, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, e, e, e]
  push_cast
  rw [Real.smoothTransition.one_of_one_le (x := (N : ℝ) * (t + 1) + 1) (by nlinarith),
    Real.smoothTransition.zero_of_nonpos (x := (N : ℝ) * (t + -1) - N + 1) (by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      nlinarith)]
  ring_nf

theorem contDiff_cubeBump (N : ℕ) (j : Fin n → ℕ) : ContDiff ℝ ∞ (cubeBump N j) :=
  contDiff_prod fun i _ => Complex.ofRealCLM.contDiff.comp
    ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul
      ((contDiff_apply ℝ ℝ i).sub contDiff_const)).add contDiff_const)).sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul
        ((contDiff_apply ℝ ℝ i).sub contDiff_const))))

theorem tsupport_cubeBump_subset {N : ℕ} (hN : 0 < N) (j : Fin n → ℕ) :
    tsupport (cubeBump N j) ⊆ Metric.closedBall (fun i => (j i : ℝ) / N) (N : ℝ)⁻¹ := by
  refine closure_minimal (fun t ht => ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)]
  intro i
  by_contra h
  refine ht (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
  rw [gridBump_eq_zero hN (by rw [← Real.dist_eq]; exact (not_le.1 h).le), Complex.ofReal_zero]

/-- A periodic sum over `[0, r) ^ n` against the bumps. -/
theorem sum_periodic_eq_sum_bump {N r : ℕ} (hN : 0 < N) (hr : 0 < r) {G : (Fin n → ℤ) → ℂ}
    (hG : ∀ l β : Fin n → ℤ, G (l + (r : ℤ) • β) = G l) :
    ∑ l : Fin n → Fin r, G (fun i => (l i : ℤ)) = ∑ j ∈ Fintype.piFinset fun _ : Fin n =>
      Finset.range N, ∑' l : Fin n → ℤ, cubeBump N j ((r : ℝ)⁻¹ • fun i => (l i : ℝ)) * G l := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hN1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN)
  set e : (Fin n → Fin r) × (Fin n → ℤ) → Fin n → ℤ :=
    fun p => (fun i => (p.1 i : ℤ)) + (r : ℤ) • p.2 with he
  have hinj : Function.Injective e := fun p q h => by
    have hd : ∀ i, (p.1 i : ℤ) + (r : ℤ) * p.2 i = (q.1 i : ℤ) + (r : ℤ) * q.2 i := fun i => by
      simpa [he] using congrFun h i
    have hmod : ∀ i, p.1 i = q.1 i := fun i => Fin.ext (by
      have := congrArg (· % (r : ℤ)) (hd i)
      simp only [Int.add_mul_emod_self_left] at this
      rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (p.1 i).2),
        Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (q.1 i).2)] at this
      exact_mod_cast this)
    refine Prod.ext (funext hmod) (funext fun i => ?_)
    have := hd i
    rw [hmod i, add_right_inj, mul_eq_mul_left_iff] at this
    exact this.resolve_right (by exact_mod_cast hr.ne')
  have hsum : ∀ j ∈ Fintype.piFinset (fun _ : Fin n => Finset.range N),
      ∑' l : Fin n → ℤ, cubeBump N j ((r : ℝ)⁻¹ • fun i => (l i : ℝ)) * G l =
        ∑ l₀ : Fin n → Fin r, ∑ β ∈ Fintype.piFinset fun _ : Fin n => Finset.Icc (-1 : ℤ) 1,
          cubeBump N j ((r : ℝ)⁻¹ • fun i => ((e (l₀, β) i : ℤ) : ℝ)) * G (e (l₀, β)) := by
    intro j hj
    rw [← Finset.sum_product', tsum_eq_sum (s := ((Finset.univ : Finset (Fin n → Fin r)) ×ˢ
      Fintype.piFinset fun _ : Fin n => Finset.Icc (-1 : ℤ) 1).image e) fun l hl => ?_,
      Finset.sum_image hinj.injOn]
    suffices cubeBump N j ((r : ℝ)⁻¹ • fun i => (l i : ℝ)) = 0 by rw [this, zero_mul]
    by_contra hne
    refine hl (Finset.mem_image.2 ⟨(fun i => ⟨(l i % r).toNat, ?_⟩, fun i => l i / r), ?_, ?_⟩)
    · have := Int.emod_lt_of_pos (l i) (show (0 : ℤ) < r by exact_mod_cast hr)
      have := Int.emod_nonneg (l i) (show (r : ℤ) ≠ 0 by exact_mod_cast hr.ne')
      omega
    · refine Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun i => ?_⟩
      have hi : |(r : ℝ)⁻¹ * (l i : ℝ) - (j i : ℝ) / N| < (N : ℝ)⁻¹ := by
        by_contra h
        refine hne (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
        rw [show ((r : ℝ)⁻¹ • fun i => (l i : ℝ)) i = (r : ℝ)⁻¹ * (l i : ℝ) from rfl,
          gridBump_eq_zero hN (not_lt.1 h), Complex.ofReal_zero]
      have hj0 : (j i : ℝ) / N ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hN)]
        exact_mod_cast (Finset.mem_range.1 (Fintype.mem_piFinset.1 hj i)).le
      have hj1 : 0 ≤ (j i : ℝ) / N := by positivity
      obtain ⟨h1, h2⟩ := abs_lt.1 hi
      have hlo : -(r : ℝ) < (l i : ℝ) := by
        have : -1 < (r : ℝ)⁻¹ * (l i : ℝ) := by linarith
        rw [lt_inv_mul_iff₀ hr'] at this
        linarith
      have hhi : (l i : ℝ) < 2 * r := by
        have : (r : ℝ)⁻¹ * (l i : ℝ) < 2 := by linarith
        rw [inv_mul_lt_iff₀ hr'] at this
        linarith
      have hlo' : -(r : ℤ) < l i := by exact_mod_cast hlo
      have hhi' : l i < 2 * (r : ℤ) := by exact_mod_cast hhi
      have hr0 : (0 : ℤ) < r := by exact_mod_cast hr
      exact Finset.mem_Icc.2 ⟨(Int.le_ediv_iff_mul_le hr0).2 (by linarith),
        Int.lt_add_one_iff.1 ((Int.ediv_lt_iff_lt_mul hr0).2 (by linarith))⟩
    · funext i
      have := Int.emod_nonneg (l i) (show (r : ℤ) ≠ 0 by exact_mod_cast hr.ne')
      simp only [he, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.toNat_of_nonneg this]
      exact Int.emod_add_mul_ediv _ _
  rw [Finset.sum_congr rfl hsum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l₀ _ => ?_
  rw [Finset.sum_comm]
  simp only [he, hG, ← Finset.sum_mul]
  have hone : ∑ β ∈ Fintype.piFinset (fun _ : Fin n => Finset.Icc (-1 : ℤ) 1),
      ∑ j ∈ Fintype.piFinset (fun _ : Fin n => Finset.range N),
        cubeBump N j ((r : ℝ)⁻¹ • fun i => (((l₀ i : ℤ) + (r : ℤ) * β i : ℤ) : ℝ)) = 1 := by
    simp only [cubeBump, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun β _ => (Finset.prod_univ_sum (fun _ : Fin n => Finset.range N)
      fun i k => ((gridBump N ((r : ℝ)⁻¹ * (((l₀ i : ℤ) + (r : ℤ) * β i : ℤ) : ℝ) - (k : ℝ) / N) :
        ℝ) : ℂ)).symm,
      ← Finset.prod_univ_sum (fun _ : Fin n => Finset.Icc (-1 : ℤ) 1) fun i β => ∑ k ∈
          Finset.range N,
        ((gridBump N ((r : ℝ)⁻¹ * (((l₀ i : ℤ) + (r : ℤ) * β : ℤ) : ℝ) - (k : ℝ) / N) : ℝ) : ℂ)]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← Complex.ofReal_one, ← sum_gridBump hN (t := (r : ℝ)⁻¹ * (l₀ i : ℝ)) (by positivity) (by
      rw [inv_mul_lt_iff₀ hr', mul_one]
      exact_mod_cast (l₀ i).2), Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2
    push_cast
    field_simp
  refine (Eq.trans ?_ (one_mul _)).symm
  rw [← hone]
  rfl

/-- Uniformly on the unit cube, small bumps have integer translates supported near strata. -/
theorem exists_bump_in_blockNeighbourhood (n : ℕ) : ∃ N : ℕ, 0 < N ∧
    ∀ j : Fin n → ℕ, (∀ i, j i < N) → ∃ (β : Fin n → ℤ) (b : Fin n → Fin n),
      tsupport (fun t => cubeBump N j (t + fun i => (β i : ℝ))) ⊆ blockNeighbourhood b ∧
        HasCompactSupport fun t => cubeBump N j (t + fun i => (β i : ℝ)) := by
  classical
  have key : ∀ τ : Fin n → ℝ, ∃ (β : Fin n → ℤ) (b : Fin n → Fin n),
      τ - (fun i => (β i : ℝ)) ∈ blockNeighbourhood b := by
    intro τ
    have hex : ∀ i, (Finset.univ.filter fun k => ∃ z : ℤ, τ i - τ k = z).Nonempty :=
      fun i => ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, 0, by simp⟩⟩
    let b : Fin n → Fin n := fun i => (Finset.univ.filter fun k => ∃ z : ℤ, τ i - τ k =
        z).min' (hex i)
    have hb : ∀ i, ∃ z : ℤ, τ i - τ (b i) = z := fun i =>
      (Finset.mem_filter.1 (Finset.min'_mem _ (hex i))).2
    choose β hβ using hb
    refine ⟨β, b, fun p _ => ⟨fun h => ?_, fun h hsin => h ?_⟩⟩
    · have : (τ p.1 - β p.1) - (τ p.2 - β p.2) = τ (b p.1) - τ (b p.2) := by
        linarith [hβ p.1, hβ p.2]
      simp only [Pi.sub_apply, this, h, sub_self, abs_zero, zero_lt_one]
    · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hsin
      have hd : τ p.1 - τ p.2 = ((k + β p.1 - β p.2 : ℤ) : ℝ) := by
        simp only [Pi.sub_apply] at hk
        have := mul_left_cancel₀ Real.pi_ne_zero (hk.symm.trans (mul_comm (k : ℝ) Real.pi))
        push_cast
        linarith
      refine le_antisymm ?_ ?_
      · refine Finset.min'_le _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,
            k + β p.1 - β p.2 + β p.2, ?_⟩)
        push_cast at hd ⊢
        linarith [hβ p.2]
      · refine Finset.min'_le _ _ (Finset.mem_filter.2
          ⟨Finset.mem_univ _, -(k + β p.1 - β p.2) + β p.1, ?_⟩)
        push_cast at hd ⊢
        linarith [hβ p.1]
  choose β b hβ using key
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric
    (isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (c := fun τ => (fun t => t - fun i => (β τ i : ℝ)) ⁻¹' blockNeighbourhood (b τ))
    (fun τ => (isOpen_blockNeighbourhood _).preimage (continuous_id.sub continuous_const))
    fun τ _ => Set.mem_iUnion.2 ⟨τ, hβ τ⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N + 1, N.succ_pos, fun j hj => ?_⟩
  obtain ⟨τ, hτ⟩ := hball (fun i => (j i : ℝ) / ((N + 1 : ℕ) : ℝ)) fun i _ =>
    ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast (hj i).le)⟩
  have hsub : tsupport (fun t => cubeBump (N + 1) j (t + fun i => (β τ i : ℝ))) ⊆
      Metric.closedBall ((fun i => (j i : ℝ) / ((N + 1 : ℕ) : ℝ)) - fun i => (β τ i : ℝ))
        ((N + 1 : ℕ) : ℝ)⁻¹ := by
    refine closure_minimal (fun t ht => ?_) Metric.isClosed_closedBall
    have := tsupport_cubeBump_subset N.succ_pos j (subset_tsupport _ ht)
    rw [Metric.mem_closedBall, dist_eq_norm] at this ⊢
    rwa [sub_sub_eq_add_sub]
  refine ⟨β τ, b τ, hsub.trans fun t ht => ?_, ?_⟩
  · have := hτ (show t + (fun i => (β τ i : ℝ)) ∈ Metric.ball _ δ from ?_)
    · simpa using this
    rw [Metric.mem_closedBall, dist_eq_norm] at ht
    rw [Metric.mem_ball, dist_eq_norm]
    refine lt_of_le_of_lt (le_of_eq ?_) (ht.trans_lt (by simpa [one_div] using hN))
    congr 1
    abel
  · exact (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hsub

end Canon

end

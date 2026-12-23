import Canon.Other.Proofs.Lemmas.QuantumInvariant.SeifertLatticeSum.LocalVanishing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SeifertLatticeSum.Partition

/-!
# Only phases of realisable tuples survive

The lattice sum of a periodic family is, term by term, a phase times local sums: slowly varying
ones, negligible when the tuple is not realisable. Hence in an expansion by exponential
polynomials only phases of realisable tuples have nonzero coefficients.

## Main results

* `Canon.SeifertSumData.exists_realisable_of_expansion`
-/

noncomputable section

open Filter Asymptotics Polynomial
open scoped Topology ContDiff

namespace Canon.SeifertSumData

variable {n : ℕ}

/-- The lattice sum is a sum over members and tuples of a phase times a sum of local sums. -/
theorem exists_latticeSum_eq {κ : Type*} [Fintype κ] {D : κ → SeifertSumData n}
    (hD : IsPeriodicFamily D) :
    ∃ L : ∀ k, (∀ i, Fin ((D k).terms i)) → ℕ → ℂ,
      (∀ k t, IsSlowlyVarying (L k t)) ∧
      (∀ k t, 0 < (D k).power → ¬ (D k).IsRealisable t → ∀ K : ℕ,
        (fun r : ℕ => (r : ℂ) ^ K * L k t r) =O[atTop] fun _ => (1 : ℝ)) ∧
      ∀ r : ℕ, 0 < r → latticeSum D r =
        ∑ k, ∑ t, ((D k).tuplePhase t : ℂ) ^ r * L k t r := by
  obtain ⟨N, hN, hb⟩ := exists_bump_in_blockNeighbourhood n
  set J := Fintype.piFinset fun _ : Fin n => Finset.range N
  have hJ : ∀ j ∈ J, ∀ i, j i < N := fun j hj i =>
    Finset.mem_range.1 (Fintype.mem_piFinset.1 hj i)
  choose β b hsupp hcpt using hb
  let f : ∀ j ∈ J, (Fin n → ℝ) → ℂ := fun j hj t =>
    cubeBump N j (t + fun i => (β j (hJ j hj) i : ℝ))
  have hf : ∀ j hj, ContDiff ℝ ∞ (f j hj) := fun j hj =>
    (contDiff_cubeBump N j).comp (contDiff_id.add contDiff_const)
  refine ⟨fun k t r => (∏ i, (D k).coeff i (t i)) * ∑ j ∈ J.attach,
    localSum (D k).power (f j.1 j.2) (fun i => (D k).point i (t i))
      (fun i => (D k).shift i (t i)) r, fun k t => ?_, fun k t hpow hnot K => ?_, fun r hr => ?_⟩
  · convert (IsSlowlyVarying.sum (s := J.attach) fun j _ => isSlowlyVarying_localSum (hf j.1 j.2)
      (hsupp j.1 (hJ _ j.2)) (hcpt j.1 (hJ _ j.2)) (D k).power (fun i => (D k).point i (t i))
        (fun i => (D k).shift i (t i))).const_smul (∏ i, (D k).coeff i (t i)) using 1
    funext r
    simp [Finset.sum_apply]
  · refine ((IsBigO.fun_sum (s := J.attach) fun j _ => isBigO_localSum_of_not_realisable
      (hf j.1 j.2) (hsupp j.1 (hJ _ j.2)) (hcpt j.1 (hJ _ j.2)) hpow (D k).power_add_two
        (fun i => (D k).point i (t i)) (fun i => (D k).shift i (t i))
          (fun g a c h => hnot ⟨g, a, c, h⟩) K).const_mul_left
            (∏ i, (D k).coeff i (t i))).congr_left fun r => ?_
    simp only [Finset.mul_sum, mul_left_comm]
  · have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [latticeSum, sum_periodic_eq_sum_bump hN hr (hD r hr), ← Finset.sum_attach]
    have hstep : ∀ j : J, ∑' l : Fin n → ℤ, cubeBump N j.1 ((r : ℝ)⁻¹ • fun i => (l i : ℝ)) *
        familySummand D r l = ∑ k, ∑ t : ∀ i, Fin ((D k).terms i), ((D k).tuplePhase t : ℂ) ^ r *
          ((∏ i, (D k).coeff i (t i)) * localSum (D k).power (f j.1 j.2)
            (fun i => (D k).point i (t i)) (fun i => (D k).shift i (t i)) r) := by
      intro j
      rw [← (Equiv.addRight ((r : ℤ) • β j.1 (hJ _ j.2))).tsum_eq]
      simp only [Equiv.coe_addRight, hD r hr]
      have harg : ∀ l : Fin n → ℤ,
          cubeBump N j.1 ((r : ℝ)⁻¹ • fun i => (((l + (r : ℤ) • β j.1 (hJ _ j.2)) i : ℤ) : ℝ)) =
            f j.1 j.2 ((r : ℝ)⁻¹ • fun i => (l i : ℝ)) := fun l => by
        simp only [f]
        congr 1
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        rw [mul_add, inv_mul_cancel_left₀ hr']
      simp only [harg, familySummand, summand_eq_sum, Finset.mul_sum, localSum]
      have hs : ∀ (k) (t : ∀ i, Fin ((D k).terms i)), Summable fun l : Fin n → ℤ =>
          f j.1 j.2 ((r : ℝ)⁻¹ • fun i => (l i : ℝ)) * (((D k).tuplePhase t : ℂ) ^ r *
            (∏ i, (D k).coeff i (t i)) * ((∏ i, alternant l (expTorus ((D k).point i (t i) +
              (r : ℝ)⁻¹ • (D k).shift i (t i)))) *
                (weylSine ((r : ℝ)⁻¹ • fun i => (l i : ℝ)) ^ (D k).power)⁻¹)) := fun k t =>
        summable_of_hasFiniteSupport ((finite_support_scaled (hcpt j.1 (hJ _ j.2)) hr).subset
          fun l hl => left_ne_zero_of_mul hl)
      rw [Summable.tsum_finsetSum fun k _ => summable_sum fun t _ => hs k t]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Summable.tsum_finsetSum fun t _ => hs k t]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← tsum_mul_left, ← tsum_mul_left]
      exact tsum_congr fun l => by ring
    simp only [hstep, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm

/-- If `r ^ K` times the lattice sum of a periodic family differs by a null sequence from an
exponential polynomial with distinct phases, every phase with nonzero coefficient is that of a
realisable tuple of some member. -/
theorem exists_realisable_of_expansion {κ : Type*} [Fintype κ] {D : κ → SeifertSumData n}
    (hD : IsPeriodicFamily D) (hpow : ∀ k, 0 < (D k).power) {T : ℕ} {z : Fin T → Circle}
    (hz : Function.Injective z) (K : ℕ) (P : Fin T → ℂ[X])
    (h : Tendsto (fun r : ℕ => (r : ℂ) ^ K * latticeSum D r -
      ∑ i, (z i : ℂ) ^ r * (P i).eval (r : ℂ)) atTop (𝓝 0)) (i : Fin T) (hi : P i ≠ 0) :
    ∃ (k : κ) (t : ∀ j, Fin ((D k).terms j)), (D k).IsRealisable t ∧ (D k).tuplePhase t = z i := by
  classical
  obtain ⟨L, hsv, hneg, heq⟩ := exists_latticeSum_eq hD
  by_contra hno
  let good : Finset (Σ k, ∀ j, Fin ((D k).terms j)) :=
    Finset.univ.filter fun p => (D p.1).IsRealisable p.2
  let w : (Σ k, ∀ j, Fin ((D k).terms j)) → Circle := fun p => (D p.1).tuplePhase p.2
  let S : Circle → ℕ → ℂ := fun u =>
    ∑ p ∈ good.filter (fun p => w p = u), fun r : ℕ => (r : ℂ) ^ K * L p.1 p.2 r
  let Q : Circle → ℂ[X] := fun u => ∑ j ∈ Finset.univ.filter (fun j => z j = u), P j
  have hQi : Q (z i) = P i := by
    simp only [Q]
    rw [Finset.sum_eq_single i (fun j hj hne => absurd (hz (Finset.mem_filter.1 hj).2) hne)]
    simp
  refine hi (hQi ▸ eq_zero_of_tendsto_sub_slowlyVarying (s := Finset.univ.image z)
    (G := good.image w) (z := fun u : Circle => (u : ℂ)) Circle.coe_injective.injOn
    (fun u _ => Circle.norm_coe u) (fun u _ => Circle.norm_coe u) (P := Q) (S := S)
    (fun u _ => IsSlowlyVarying.sum fun p _ => (hsv p.1 p.2).natCast_pow_mul K) ?_ (z i)
    (Finset.mem_image_of_mem z (Finset.mem_univ i)) fun hmem => ?_)
  · have hbad : Tendsto (fun r : ℕ => ∑ p ∈ Finset.univ.filter (fun p => p ∉ good),
        (w p : ℂ) ^ r * ((r : ℂ) ^ K * L p.1 p.2 r)) atTop (𝓝 0) := by
      rw [← Finset.sum_const_zero (s := Finset.univ.filter fun p => p ∉ good)]
      refine tendsto_finsetSum _ fun p hp => ?_
      have hp' : ¬ (D p.1).IsRealisable p.2 := by simpa [good] using hp
      obtain ⟨C, hC⟩ := (hneg p.1 p.2 (hpow _) hp' (K + 1)).bound
      refine squeeze_zero_norm' ?_ (tendsto_natCast_atTop_atTop.const_div_atTop C)
      filter_upwards [hC, eventually_gt_atTop 0] with r hr h0
      have h0' : (0 : ℝ) < r := by exact_mod_cast h0
      rw [norm_one, mul_one, pow_succ', mul_assoc, norm_mul, Complex.norm_natCast] at hr
      rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul, le_div_iff₀ h0', mul_comm]
      exact hr
    have h' := hbad.sub h
    rw [sub_zero] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    have hP : ∑ u ∈ Finset.univ.image z, (u : ℂ) ^ r * (Q u).eval (r : ℂ) =
        ∑ j, (z j : ℂ) ^ r * (P j).eval (r : ℂ) := by
      rw [Finset.sum_image hz.injOn]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Q]
      rw [Finset.sum_eq_single j (fun k hk hne => absurd (hz (Finset.mem_filter.1 hk).2) hne)]
      simp
    have hS : ∑ u ∈ good.image w, (u : ℂ) ^ r * S u r =
        ∑ p ∈ good, (w p : ℂ) ^ r * ((r : ℂ) ^ K * L p.1 p.2 r) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := w) fun p hp => Finset.mem_image_of_mem w hp]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [S, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]
    have hall : (r : ℂ) ^ K * latticeSum D r =
        ∑ p ∈ good, (w p : ℂ) ^ r * ((r : ℂ) ^ K * L p.1 p.2 r) +
          ∑ p ∈ Finset.univ.filter (fun p => p ∉ good),
            (w p : ℂ) ^ r * ((r : ℂ) ^ K * L p.1 p.2 r) := by
      conv_rhs =>
        arg 1
        rw [← Finset.filter_univ_mem good]
      rw [Finset.sum_filter_add_sum_filter_not, heq r hr, Fintype.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by simp only [w]; ring
    rw [hP, hS, hall]
    ring
  · obtain ⟨⟨k, t⟩, hp, hpw⟩ := Finset.mem_image.1 hmem
    exact hno ⟨k, t, (Finset.mem_filter.1 hp).2, hpw⟩

end Canon.SeifertSumData

end

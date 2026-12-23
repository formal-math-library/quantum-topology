/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.Intersection
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.Puiseux

/-!
# Roots over an axis tangent to the curve

A squarefree series `g` regular of order `k` in `y` has simple zeros in `y` off the origin.  After
`x = t ^ (k + 1)` its order is `k`, reached on the axis, so the construction of the root system
applies and gives `k` roots of `g`, also when the axis `x = 0` is tangent to the curve.

## Main results

* `SkeinStructure.PlaneCurve.eventually_partialDeriv_ne_zero`: the zeros are simple in `y`.
* `SkeinStructure.PlaneCurve.exists_isRootsOf`: the root system.
-/

open MvPowerSeries Filter Metric
open scoped Topology ContDiff

noncomputable section

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

namespace SkeinStructure.PlaneCurve

open _root_.PlaneCurve PlaneGerm

variable {g : convergentSeries} {k : ℕ}

/-- A unit does not vanish near the origin. -/
theorem eventually_germFun_unit_ne_zero (u : convergentSeriesˣ) :
    ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), germFun (u : convergentSeries) p ≠ 0 := by
  filter_upwards [eventually_germFun_mul (u : convergentSeries) (↑u⁻¹ : convergentSeries)]
    with p hp h
  rw [Units.mul_inv, Pi.mul_apply, h, zero_mul] at hp
  exact one_ne_zero ((by simpa using germFun_algebraMap 1 p :
    germFun (1 : convergentSeries) p = 1).symm.trans hp)

/-- The slice over the origin of a Weierstrass polynomial is `y ^ k`. -/
theorem slice_apply_zero {W : Polynomial xSeries} (hW : W.Monic) (hdeg : W.natDegree = k)
    (hlow : ∀ j < k, coeff 0 (W.coeff j).1.1 = 0) : slice W 0 = Polynomial.X ^ k := by
  ext j
  rw [coeff_slice, Polynomial.coeff_X_pow]
  rcases lt_trichotomy j k with hj | hj | hj
  · rw [if_neg hj.ne, xEval, ← Prod.zero_eq_mk, germFun_apply_zero,
      ← coeff_zero_eq_constantCoeff_apply, hlow j hj]
  · subst hj hdeg
    rw [if_pos rfl, hW.coeff_natDegree, xEval_one]
  · rw [if_neg hj.ne', Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hj), xEval_zero]

/-- The zeros off the origin of a squarefree series regular in `y` are simple in `y`. -/
theorem eventually_partialDeriv_ne_zero (hg : IsYRegular k g) (hsq : Squarefree g) :
    ∀ᶠ p in 𝓝[≠] (0 : ℂ × ℂ), germFun g p = 0 → germFun (partialDeriv 1 g) p ≠ 0 := by
  obtain ⟨c, hc, hmem⟩ := exists_ne_zero_mem_span_partialDeriv hg hsq
  obtain ⟨j, v, rfl⟩ := exists_pow_mul_unit hc
  obtain ⟨δ, hδ, hzero⟩ := exists_germFun_eq_zero_of_mem_span_pair hmem
  obtain ⟨W, hW, hdeg, hlow, u, hu⟩ := exists_weierstrass hg
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((ball_mem_nhds 0 hδ)),
    nhdsWithin_le_nhds (eventually_germFun_toSeries W),
    nhdsWithin_le_nhds (eventually_germFun_mul g u),
    nhdsWithin_le_nhds (eventually_germFun_mul (_root_.PlaneCurve.X 0 ^ j) (v : xSeries).1),
    nhdsWithin_le_nhds (eventually_germFun_X_pow 0 j),
    nhdsWithin_le_nhds (eventually_germFun_unit_ne_zero (Units.map xSeries.val.toMonoidHom v))]
    with p hp0 hball hpW hgu hxv hxpow hv hg0 hgy
  have h := hzero p (mem_ball_zero_iff.1 hball) hg0 hgy
  rw [show (xVar ^ j * (v : xSeries) : xSeries).1 =
    _root_.PlaneCurve.X 0 ^ j * (v : xSeries).1 from rfl, hxv, Pi.mul_apply, hxpow,
    mul_eq_zero] at h
  have hx : p.1 = 0 := eq_zero_of_pow_eq_zero (h.resolve_right hv)
  rw [hu] at hgu
  rw [hgu, Pi.mul_apply, hg0, zero_mul, hx, slice_apply_zero hW hdeg hlow, Polynomial.eval_pow,
    Polynomial.eval_X] at hpW
  exact hp0 (Prod.ext hx (eq_zero_of_pow_eq_zero hpW.symm))

/-- The value of a series in `x` vanishing at the origin is small with `x`. -/
theorem exists_bound_xEval {a : xSeries} (h : coeff 0 a.1.1 = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x in 𝓝 (0 : ℂ), ‖xEval a x‖ ≤ K * ‖x‖ := by
  have han : AnalyticAt ℂ (xEval a) 0 :=
    analyticAt_germFun_comp a.1 analyticAt_id analyticAt_const rfl rfl
  have h0 : xEval a 0 = 0 := by
    rw [xEval, ← Prod.zero_eq_mk, germFun_apply_zero, ← coeff_zero_eq_constantCoeff_apply, h]
  obtain ⟨K, hK, hb⟩ := han.differentiableAt.isBigO_sub.exists_nonneg
  exact ⟨K, hK, hb.bound.mono fun x hx => by simpa [h0] using hx⟩

/-- **A squarefree series regular of order `k` in `y` has `k` Puiseux roots.** -/
theorem exists_isRootsOf (hg : IsYRegular k g) (hsq : Squarefree g) (hk : 0 < k) :
    ∃ S : RootSystem k, S.IsRootsOf g := by
  obtain ⟨W, hW, hdeg, hlow, u, hu⟩ := exists_weierstrass hg
  have hsqW : Squarefree (toSeries W) :=
    hsq.squarefree_of_dvd (Associated.dvd' ⟨u, hu⟩)
  set M := k + 1 with hM
  have hM0 : M ≠ 0 := Nat.succ_ne_zero k
  set ψ : ℂ × ℂ → ℂ × ℂ := fun p => (p.1 ^ M, p.2) with hψ
  have hψc : Continuous ψ := by fun_prop
  have hψ0 : ψ 0 = 0 := by simp [hψ, hM0]
  have hψt : Tendsto ψ (𝓝 0) (𝓝 0) := hψc.tendsto' _ _ hψ0
  have hψne : ∀ p, ψ p = 0 → p = 0 := fun p hp =>
    Prod.ext (eq_zero_of_pow_eq_zero (congrArg Prod.fst hp))
      (show (ψ p).2 = 0 from congrArg Prod.snd hp)
  set G : ℂ × ℂ → ℂ := germFun (toSeries W) ∘ ψ with hG
  obtain ⟨R, hR, hconv⟩ := exists_convergesOn (toSeries W)
  have hder : ∀ p, ‖ψ p‖ < R →
      fderiv ℂ G p (0, 1) = germFun (partialDeriv 1 (toSeries W)) (ψ p) := fun p hp => by
    have hd : HasFDerivAt ψ _ p :=
      ((hasFDerivAt_fst (𝕜 := ℂ) (p := p)).pow M).prodMk (hasFDerivAt_snd (𝕜 := ℂ) (p := p))
    rw [((hasFDerivAt_germFun hconv hp).comp p hd).fderiv]
    simp
  choose! K hK0 hK using fun (j : ℕ) (hj : j < k) => exists_bound_xEval (hlow j hj)
  have hev : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), ‖ψ p‖ < R ∧ ‖p‖ ≤ 1 ∧
      G p = (slice W (p.1 ^ M)).eval p.2 ∧
      (∀ j ∈ Finset.range k, ‖xEval (W.coeff j) (p.1 ^ M)‖ ≤ K j * ‖p.1 ^ M‖) ∧
      (p ≠ 0 → G p = 0 → fderiv ℂ G p (0, 1) ≠ 0) := by
    have hx : Tendsto (fun p : ℂ × ℂ => p.1 ^ M) (𝓝 0) (𝓝 0) :=
      (by fun_prop : Continuous fun p : ℂ × ℂ => p.1 ^ M).tendsto' _ _ (by simp [hM0])
    filter_upwards [hψt.eventually (ball_mem_nhds 0 hR),
      ball_mem_nhds (0 : ℂ × ℂ) one_pos, hψt.eventually (eventually_germFun_toSeries W),
      (eventually_all_finset (Finset.range k)).2 fun j hj =>
        hx.eventually (hK j (Finset.mem_range.1 hj)),
      hψt.eventually (eventually_nhdsWithin_iff.1
        (eventually_partialDeriv_ne_zero
          (isYRegular_toSeries_of_coeff_eq_zero hW hdeg hlow) hsqW))]
      with p h1 h2 h3 h4 h5
    rw [dist_zero_right] at h1
    rw [mem_ball_zero_iff] at h2
    exact ⟨h1, h2.le, h3, h4, fun hp hGp => by
      rw [hder p h1]
      exact h5 (fun h => hp (hψne p h)) hGp⟩
  obtain ⟨ρ, hρ, hball⟩ := eventually_nhds_iff_ball.1 hev
  have hbound : ∀ p : ℂ × ℂ, ‖p‖ < ρ →
      ‖G p - p.2 ^ k‖ ≤ (∑ j ∈ Finset.range k, K j) * ‖p‖ ^ (k + 1) := fun p hp => by
    obtain ⟨-, h1, h2, h3, -⟩ := hball p (mem_ball_zero_iff.2 hp)
    obtain ⟨hmon, hdeg'⟩ := monic_slice hW (p.1 ^ M)
    rw [h2, Polynomial.eval_eq_sum_range, hdeg', hdeg, Finset.sum_range_succ]
    have hlead : (slice W (p.1 ^ M)).coeff k = 1 := by
      rw [coeff_slice, ← hdeg, hW.coeff_natDegree, xEval_one]
    rw [hlead, one_mul, add_sub_cancel_right, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [coeff_slice, norm_mul, norm_pow]
    calc ‖xEval (W.coeff j) (p.1 ^ M)‖ * ‖p.2‖ ^ j ≤ K j * ‖p.1 ^ M‖ * 1 :=
          mul_le_mul (h3 j hj) (pow_le_one₀ (norm_nonneg _) ((norm_snd_le p).trans h1))
            (by positivity) (mul_nonneg (hK0 j (Finset.mem_range.1 hj)) (norm_nonneg _))
      _ ≤ K j * ‖p‖ ^ (k + 1) := by
          rw [mul_one, norm_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le p) _)
            (hK0 j (Finset.mem_range.1 hj))
  have hsmooth : ContDiffOn ℂ ∞ G (ball 0 ρ) :=
    (contDiffOn_germFun hconv).comp
      (((contDiff_fst.pow M).prodMk contDiff_snd).contDiffOn) fun p hp =>
        mem_ball_zero_iff.2 (hball p hp).1
  obtain ⟨D⟩ := exists_rootDisc (φ := fun p => p.2 ^ k) (Q := Polynomial.X ^ k) hρ hsmooth hk
    (by fun_prop) (fun c a b => mul_pow c b k) (by simp) (fun t => by simp) hbound
    fun p h0 hp => (hball p (mem_ball_zero_iff.2 hp)).2.2.2.2 h0
  obtain ⟨B⟩ := D.exists_branches
  have hG0 : G 0 = 0 := by
    show germFun (toSeries W) (ψ 0) = 0
    rw [hψ0, germFun_apply_zero, ← coeff_zero_eq_constantCoeff_apply, coeff_toSeries]
    simpa using hlow 0 hk
  obtain ⟨S₀, hc, hp, -⟩ := B.exists_rootSystem hG0
  have hm : B.m = k := by
    refine S₀.eq_of_parametrizes hc hp (eventually_of_mem (ball_mem_nhds 0 hρ) fun p hp' =>
      (hsmooth.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hp')) ?_
      (one_ne_zero (α := ℂ)) (K := ∑ j ∈ Finset.range k, K j) ?_
    · filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ × ℂ) hρ), self_mem_nhdsWithin]
        with p h1 h2
      exact (hball p h1).2.2.2.2 h2
    · filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with y hy
      simpa [Prod.norm_def] using hbound (0, y) (by
        simpa [Prod.norm_def] using mem_ball_zero_iff.1 hy)
  suffices h : ∃ S : RootSystem B.m, S.IsRootsOf g by rwa [hm] at h
  rw [← hm] at hg
  obtain ⟨δ, hδ, hpar⟩ := hp
  set ζ : ℂ := Complex.exp (2 * Real.pi / (S₀.N * M : ℕ) * Complex.I) with hζ
  have hζN : (ζ ^ S₀.N) ^ M = 1 := by
    rw [← pow_mul, hζ, ← Complex.exp_nat_mul,
      show ((S₀.N * M : ℕ) : ℂ) * (2 * Real.pi / (S₀.N * M : ℕ) * Complex.I) =
        2 * Real.pi * Complex.I by
        rw [← mul_assoc,
          mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.mul_ne_zero S₀.N_pos.ne' hM0))],
      Complex.exp_two_pi_mul_I]
  have hζt : Tendsto (fun T => ζ * T) (𝓝 0) (𝓝 0) :=
    (continuous_const.mul continuous_id).tendsto' _ _ (mul_zero ζ)
  have hζt' : Tendsto (fun T => ζ * T) (𝓝[≠] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
    ⟨hζt.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun T hT => mul_ne_zero (Complex.exp_ne_zero _) hT⟩
  have hturn : ∀ i, ∃ j, ∀ᶠ T in 𝓝 0, S₀.root i (ζ * T) = S₀.root j T := fun i => by
    by_contra hno
    push Not at hno
    have hq : Tendsto (fun T => (T ^ S₀.N, S₀.root i (ζ * T))) (𝓝 0) (𝓝 (0 : ℂ × ℂ)) :=
      Tendsto.prodMk_nhds ((continuous_pow S₀.N).tendsto' _ _ (zero_pow S₀.N_pos.ne'))
        (by simpa [hc i, Function.comp_def] using
          (S₀.analyticAt i).continuousAt.tendsto.comp hζt)
    have hsome : ∀ᶠ T in 𝓝[≠] 0, ∃ j, S₀.root i (ζ * T) = S₀.root j T := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds 0 hδ.pos),
        nhdsWithin_le_nhds (hq.eventually hpar),
        nhdsWithin_le_nhds (((S₀.tendsto_point hc i).comp hζt).eventually hpar),
        nhdsWithin_le_nhds (hζt.eventually (ball_mem_nhds 0 hδ.pos))]
        with T hT0 hT hq' hp' hζT
      have hzero : G ((ζ * T) ^ S₀.N, S₀.root i (ζ * T)) = 0 := hp'.2 ⟨i, ζ * T, hζT, rfl⟩
      change germFun (toSeries W) (ψ _) = 0 at hzero
      rw [show ψ ((ζ * T) ^ S₀.N, S₀.root i (ζ * T)) =
        ψ (T ^ S₀.N, S₀.root i (ζ * T)) by simp [hψ, mul_pow, hζN]] at hzero
      obtain ⟨i', T', -, hpow⟩ := hq'.1 hzero
      obtain ⟨j, hj⟩ := S₀.exists_root_eq hδ hT hT0 (congrArg Prod.fst hpow).symm i'
      exact ⟨j, (congrArg Prod.snd hpow).trans hj⟩
    have hall : ∀ᶠ T in 𝓝[≠] 0, ∀ j, S₀.root i (ζ * T) ≠ S₀.root j T :=
      eventually_all.2 fun j => by
        by_contra hf
        rw [not_eventually] at hf
        have h := ((S₀.analyticAt i).fun_comp_of_eq (f := fun T => ζ * T) (by fun_prop)
          (mul_zero ζ)).frequently_eq_iff_eventually_eq (S₀.analyticAt j) |>.1
            (hf.mono fun T hT => not_not.1 hT)
        obtain ⟨T, h1, h2⟩ := ((hno j).and_eventually h).exists
        exact h1 h2
    obtain ⟨T, ⟨j, hj⟩, hT⟩ := (hsome.and hall).exists
    exact hT j hj
  choose σ hσ using hturn
  have hσinj : Function.Injective σ := fun i i' h => by
    by_contra hne
    obtain ⟨T, h1, h2, h3⟩ := ((hζt'.eventually (S₀.distinct i i' hne)).and
      (((hσ i).filter_mono nhdsWithin_le_nhds).and
        ((hσ i').filter_mono nhdsWithin_le_nhds))).exists
    exact h1 (h2.trans (h ▸ h3.symm))
  refine ⟨⟨S₀.N * M, Nat.mul_pos S₀.N_pos (Nat.succ_pos k), S₀.root,
    Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσinj), S₀.analyticAt, hσ,
    S₀.distinct⟩, ⟨hg, hc, fun i => ?_⟩⟩
  filter_upwards [(S₀.tendsto_point hc i).eventually hpar, ball_mem_nhds (0 : ℂ) hδ.pos,
    (hψt.comp (S₀.tendsto_point hc i)).eventually
      ((eventually_germFun_mul g u).and (eventually_germFun_unit_ne_zero u))]
    with T h1 h2 h3
  have h4 : germFun (g * u) (ψ (S₀.point i T)) = 0 := by
    rw [hu]
    exact h1.2 ⟨i, T, h2, rfl⟩
  rw [Function.comp_apply] at h3
  rw [h3.1, Pi.mul_apply, mul_eq_zero] at h4
  simpa [RootSystem.along, RootSystem.point, hψ, pow_mul] using h4.resolve_right h3.2

end SkeinStructure.PlaneCurve

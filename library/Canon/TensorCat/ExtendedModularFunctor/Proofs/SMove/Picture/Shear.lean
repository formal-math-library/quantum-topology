/-
A diffeomorphism of space straightening finitely many graphs at their levels.
-/
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Canon.RibbonGraph.Boundary
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# A shear straightening graphs at their levels

Finitely many graphs `y = a i T` over the height, each given near a level `L i`, those of one
level apart there, are made vertical near their levels by a shear of space along `y` that is the
identity on the levels and away from the graphs.

## Main results

* `BordismPresentation.ModularFunctor.exists_levelShear`.
-/

open scoped ContDiff Manifold Topology
open Set Filter RibbonGraphB

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The numbers choosing the shear: a width `r` across, a bound `τ` on the slide and a half
width `η` along. -/
private theorem exists_shear_sizes {ι : Type*} [Fintype ι] (L : ι → ℝ) (a : ι → ℝ → ℝ)
    (ha : ∀ i, ∃ U ∈ 𝓝 (L i), ContDiffOn ℝ ∞ (a i) U)
    (hne : ∀ i k, L i = L k → i ≠ k → a i (L i) ≠ a k (L k)) {δ : ℝ} (hδ : 0 < δ) (M : ℝ) :
    ∃ r > 0, ∃ τ > 0, ∃ η > 0, 4 * r ≤ δ ∧ τ ≤ r ∧ M * τ * Fintype.card ι < r ∧
      τ * Fintype.card ι ≤ r ∧ 3 * η ≤ δ ∧
      (∀ i k, L i = L k → i ≠ k → 8 * r ≤ |a i (L i) - a k (L k)|) ∧
      (∀ i k, L i ≠ L k → 6 * η ≤ |L i - L k|) ∧
      ∀ i T, |T - L i| ≤ 3 * η → ContDiffAt ℝ ∞ (a i) T ∧ |a i T - a i (L i)| < τ := by
  have hr : ∀ᶠ r in 𝓝[>] (0 : ℝ), 4 * r ≤ δ ∧
      ∀ i k, L i = L k → i ≠ k → 8 * r ≤ |a i (L i) - a k (L k)| := by
    refine ((eventually_le_nhds (by linarith : (0 : ℝ) < δ / 4)).mono fun r h => by linarith
      ).filter_mono nhdsWithin_le_nhds |>.and (eventually_all.2 fun i => eventually_all.2 fun k =>
        ?_)
    by_cases h : L i = L k ∧ i ≠ k
    · exact ((eventually_le_nhds (by
        linarith [abs_pos.2 (sub_ne_zero.2 (hne i k h.1 h.2))] :
          (0 : ℝ) < |a i (L i) - a k (L k)| / 8)).filter_mono nhdsWithin_le_nhds).mono
        fun r hr _ _ => by linarith
    · exact Eventually.of_forall fun r h1 h2 => absurd ⟨h1, h2⟩ h
  obtain ⟨r, ⟨hr4, hr8⟩, hr0 : 0 < r⟩ := (hr.and self_mem_nhdsWithin).exists
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hc : 0 < (|M| + 1) * (n + 1) := by positivity
  set τ := r / ((|M| + 1) * (n + 1))
  have hτ : 0 < τ := div_pos hr0 hc
  have hτc : τ * ((|M| + 1) * (n + 1)) = r := div_mul_cancel₀ _ hc.ne'
  have hη : ∀ᶠ η in 𝓝[>] (0 : ℝ), 3 * η ≤ δ ∧ (∀ i k, L i ≠ L k → 6 * η ≤ |L i - L k|) ∧
      ∀ i T, |T - L i| ≤ 3 * η → ContDiffAt ℝ ∞ (a i) T ∧ |a i T - a i (L i)| < τ := by
    refine ((eventually_le_nhds (by linarith : (0 : ℝ) < δ / 3)).mono fun η h => by linarith
      ).filter_mono nhdsWithin_le_nhds |>.and ((eventually_all.2 fun i => eventually_all.2 fun k =>
        ?_).and (eventually_all.2 fun i => ?_))
    · by_cases h : L i = L k
      · exact Eventually.of_forall fun η h' => absurd h h'
      · exact ((eventually_le_nhds (by linarith [abs_pos.2 (sub_ne_zero.2 h)] :
          (0 : ℝ) < |L i - L k| / 6)).filter_mono nhdsWithin_le_nhds).mono fun η h' _ => by
          linarith
    · obtain ⟨U, hU, hUa⟩ := ha i
      have hc : ContinuousAt (a i) (L i) := hUa.continuousOn.continuousAt hU
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
        ((eventually_mem_nhds_iff.2 hU).and (hc.preimage_mem_nhds (Metric.ball_mem_nhds _ hτ)))
      refine ((eventually_lt_nhds (by linarith : (0 : ℝ) < ε / 3)).filter_mono
        nhdsWithin_le_nhds).mono fun η h T hT => ?_
      obtain ⟨h1, h2⟩ := hball (y := T) (by rw [Real.dist_eq]; linarith)
      exact ⟨hUa.contDiffAt h1, by simpa [Real.dist_eq] using h2⟩
  obtain ⟨η, ⟨hη3, hη6, hηa⟩, hη0 : 0 < η⟩ := (hη.and self_mem_nhdsWithin).exists
  have h1 : τ * n * M ≤ τ * n * |M| := mul_le_mul_of_nonneg_left (le_abs_self M) (by positivity)
  have h2 : 0 ≤ τ * |M| := by positivity
  have h3 : 0 ≤ τ * n := by positivity
  have h4 : 0 ≤ τ * n * |M| := by positivity
  refine ⟨r, hr0, τ, hτ, η, hη0, hr4, ?_, ?_, ?_, hη3, hr8, hη6, hηa⟩ <;> nlinarith only [h1, h2,
    h3, h4, hτ, hτc]

/-- **The shear straightening graphs at their levels.**  It keeps `x` and the height, increases
along `y`, moves points less than `δ`, fixes those on the levels and those not `δ`-close to one
of the points `(a i (L i), L i)`, and makes each graph vertical near its level. -/
theorem exists_levelShear {ι : Type*} [Finite ι] (L : ι → ℝ) (a : ι → ℝ → ℝ)
    (ha : ∀ i, ∃ U ∈ 𝓝 (L i), ContDiffOn ℝ ∞ (a i) U)
    (hne : ∀ i k, L i = L k → i ≠ k → a i (L i) ≠ a k (L k)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Φ : Diffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ∞,
      (∀ p, (Φ p).1 = p.1 ∧ (Φ p).2.2 = p.2.2) ∧
      (∀ x T, StrictMono fun y => (Φ (x, y, T)).2.1) ∧
      (∀ p, 0 < det3 (fderiv ℝ Φ p (1, 0, 0)) (fderiv ℝ Φ p (0, 1, 0))
        (fderiv ℝ Φ p (0, 0, 1))) ∧
      (∀ p, |(Φ p).2.1 - p.2.1| < δ) ∧
      (∀ p i, p.2.2 = L i → Φ p = p) ∧
      (∀ p, (∀ i, δ ≤ |p.2.2 - L i| ∨ δ ≤ |p.2.1 - a i (L i)|) → Φ p = p) ∧
      ∀ i, ∀ᶠ T in 𝓝 (L i), ∀ x, Φ (x, a i T, T) = (x, a i (L i), T) := by
  have := Fintype.ofFinite ι
  let h : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨M, hM⟩ := h.hasCompactSupport.deriv.exists_bound_of_continuous
    (h.contDiff.continuous_deriv (n := ∞) (by simp))
  obtain ⟨r, hr, τ, hτ, η, hη, hr4, hτr, hMτ, hnτ, hη3, hsep, hlev, hnear⟩ :=
    exists_shear_sizes L a ha hne hδ M
  let g : ι → ℝ × ℝ → ℝ := fun i q =>
    h ((q.2 - L i) / η) * (a i (L i) - a i q.2) * h ((q.1 - a i q.2) / r)
  let φ : ℝ × ℝ → ℝ := fun q => q.1 + ∑ i, g i q
  have hfar : ∀ i, ∀ q : ℝ × ℝ, 2 * η ≤ |q.2 - L i| → g i q = 0 := fun i q hq => by
    have : h ((q.2 - L i) / η) = 0 := h.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hη, le_div_iff₀ hη]; exact hq)
    simp only [g, this, zero_mul]
  have hside : ∀ i, ∀ q : ℝ × ℝ, 2 * r ≤ |q.1 - a i q.2| → g i q = 0 := fun i q hq => by
    have : h ((q.1 - a i q.2) / r) = 0 := h.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hr, le_div_iff₀ hr]; exact hq)
    simp only [g, this, mul_zero]
  have hg : ∀ i, ContDiff ℝ ∞ (g i) := fun i => contDiff_iff_contDiffAt.2 fun q => by
    rcases lt_or_ge |q.2 - L i| (3 * η) with hq | hq
    · have had : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => a i q.2) q :=
        (hnear i _ hq.le).1.comp q contDiffAt_snd
      exact ((h.contDiffAt.comp q ((contDiffAt_snd.sub contDiffAt_const).div_const _)).mul
        (contDiffAt_const.sub had)).mul
          (h.contDiffAt.comp q ((contDiffAt_fst.sub had).div_const _))
    · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const (by fun_prop :
        Continuous fun q : ℝ × ℝ => |q.2 - L i|)).mem_nhds (show 2 * η < |q.2 - L i| by
          linarith)] with q' hq'
      exact hfar i q' (le_of_lt hq')
  have hφ : ContDiff ℝ ∞ φ := contDiff_fst.add (ContDiff.sum fun i _ => hg i)
  have hslide : ∀ i, ∀ q : ℝ × ℝ, |h ((q.2 - L i) / η) * (a i (L i) - a i q.2)| ≤ τ := fun i q => by
    rcases le_or_gt |q.2 - L i| (3 * η) with hq | hq
    · rw [abs_mul, abs_of_nonneg h.nonneg, abs_sub_comm (a i (L i))]
      exact (mul_le_mul h.le_one (hnear i _ hq).2.le (abs_nonneg _) zero_le_one).trans_eq
        (one_mul τ)
    · have : h ((q.2 - L i) / η) = 0 := h.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hη, le_div_iff₀ hη]; linarith)
      rw [this, zero_mul, abs_zero]
      exact hτ.le
  have hmove : ∀ q : ℝ × ℝ, |φ q - q.1| < δ := fun q => by
    have h1 : |∑ i, g i q| ≤ ∑ _i : ι, τ := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => by
        rw [show g i q = _ from rfl, abs_mul, abs_of_nonneg h.nonneg]
        exact (mul_le_mul (hslide i q) h.le_one h.nonneg hτ.le).trans_eq (mul_one τ))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] at h1
    simp only [φ, add_sub_cancel_left]
    linarith
  have hslice : ∀ y T, HasDerivAt (fun y => φ (y, T)) (fderiv ℝ φ (y, T) (1, 0)) y := fun y T =>
    HasFDerivAt.comp_hasDerivAt (f := fun y => (y, T)) y
      (hφ.differentiable (by simp) (y, T)).hasFDerivAt
      (HasDerivAt.prodMk (hasDerivAt_id' y) (hasDerivAt_const y T))
  have hdy : ∀ q : ℝ × ℝ, 0 < fderiv ℝ φ q (1, 0) := by
    rintro ⟨y, T⟩
    have hd : HasDerivAt (fun y => φ (y, T)) (1 + ∑ i, h ((T - L i) / η) * (a i (L i) - a i T) *
        (deriv h ((y - a i T) / r) * (1 / r))) y := by
      refine (hasDerivAt_id y).add (HasDerivAt.fun_sum fun i _ => ?_)
      exact (HasDerivAt.comp (h₂ := h) y
        ((h.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
        (((hasDerivAt_id' y).sub_const (a i T)).div_const r)).const_mul
          (h ((T - L i) / η) * (a i (L i) - a i T))
    rw [(hslice y T).unique hd]
    have h1 : |∑ i, h ((T - L i) / η) * (a i (L i) - a i T) *
        (deriv h ((y - a i T) / r) * (1 / r))| ≤ ∑ _i : ι, τ * (M * (1 / r)) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
        rw [abs_mul _ (deriv _ _ * _), abs_mul (deriv _ _), abs_of_pos (one_div_pos.2 hr)]
        exact mul_le_mul (hslide i (y, T))
          (mul_le_mul_of_nonneg_right (hM _) (one_div_pos.2 hr).le) (by positivity) hτ.le)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    have h2 : (Fintype.card ι : ℝ) * (τ * (M * (1 / r))) < 1 := by
      rw [show (Fintype.card ι : ℝ) * (τ * (M * (1 / r))) = M * τ * Fintype.card ι / r by ring,
        div_lt_one hr]
      exact hMτ
    linarith [(abs_le.1 h1).1]
  let F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.1, φ p.2, p.2.2)
  have hF : ∀ p : ℝ × ℝ × ℝ, HasFDerivAt F ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (((fderiv ℝ φ p.2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p :=
    fun p => hasFDerivAt_fst.prodMk
      (((hφ.differentiable (by simp) _).hasFDerivAt.comp p hasFDerivAt_snd).prodMk
        (hasFDerivAt_snd.comp p (hasFDerivAt_snd (𝕜 := ℝ))))
  have hmono : ∀ T, StrictMono fun y => φ (y, T) := fun T => strictMono_of_deriv_pos
    fun y => (hslice y T).deriv.symm ▸ hdy (y, T)
  have hbij : Function.Bijective F := by
    refine ⟨fun p q e => ?_, fun p => ?_⟩
    · simp only [F, Prod.mk.injEq] at e
      refine Prod.ext e.1 (Prod.ext ((hmono p.2.2).injective ?_) e.2.2)
      rw [e.2.1, e.2.2]
    · obtain ⟨y, hy⟩ := (by fun_prop : Continuous fun y => φ (y, p.2.2)).surjective
        (tendsto_atTop_mono (fun y => by linarith [(abs_lt.1 (hmove (y, p.2.2))).1] :
          ∀ y, y + -δ ≤ φ (y, p.2.2)) (tendsto_atTop_add_const_right _ _ tendsto_id))
        (tendsto_atBot_mono (fun y => by linarith [(abs_lt.1 (hmove (y, p.2.2))).2] :
          ∀ y, φ (y, p.2.2) ≤ y + δ) (tendsto_atBot_add_const_right _ _ tendsto_id)) p.2.1
      exact ⟨(p.1, y, p.2.2), by simp only [F, hy]⟩
  have hd : ∀ p, Function.Bijective (fderiv ℝ F p) := fun p => by
    rw [(hF p).fderiv]
    refine ⟨(injective_iff_map_eq_zero _).2 ?_, ?_⟩
    · rintro ⟨x, y, z⟩ e
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.mk_eq_zero] at e
      obtain ⟨rfl, e, rfl⟩ := e
      rw [show ((y, (0 : ℝ)) : ℝ × ℝ) = y • ((1 : ℝ), (0 : ℝ)) by simp, map_smul,
        smul_eq_mul, mul_eq_zero] at e
      simp [e.resolve_right (hdy p.2).ne']
    · rintro ⟨x, y, z⟩
      refine ⟨(x, (y - z * fderiv ℝ φ p.2 (0, 1)) / fderiv ℝ φ p.2 (1, 0), z), ?_⟩
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.mk.injEq, true_and,
        and_true]
      set w := (y - z * fderiv ℝ φ p.2 (0, 1)) / fderiv ℝ φ p.2 (1, 0) with hw
      have hwz : ((w, z) : ℝ × ℝ) = w • ((1 : ℝ), (0 : ℝ)) + z • ((0 : ℝ), (1 : ℝ)) := by simp
      rw [hwz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hw,
        div_mul_cancel₀ _ (hdy p.2).ne', sub_add_cancel]
  obtain ⟨Φ, hΦ⟩ := Manifold.exists_diffeomorph_of_bijective_mfderiv (n := ∞) (by simp)
    (contMDiff_iff_contDiff.2 (contDiff_fst.prodMk ((hφ.comp contDiff_snd).prodMk
      contDiff_snd.snd)) : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ F) hbij fun p => by
      rw [mfderiv_eq_fderiv]
      exact hd p
  refine ⟨Φ, fun p => by simp [hΦ, F], fun x T => by simpa [hΦ, F] using hmono T,
    fun p => ?_, fun p => by simpa [hΦ, F] using hmove p.2, fun p i hi => ?_, fun p hp => ?_,
    fun i => ?_⟩
  · rw [hΦ, (hF p).fderiv]
    simp [det3, hdy p.2]
  · have : ∑ k, g k p.2 = 0 := Finset.sum_eq_zero fun k _ => by
      by_cases hk : L k = L i
      · simp [g, hi, ← hk]
      · exact hfar k _ (by rw [hi, abs_sub_comm]; linarith [hlev k i hk])
    simp [hΦ, F, φ, this]
  · have : ∑ k, g k p.2 = 0 := Finset.sum_eq_zero fun k _ => by
      rcases le_or_gt (2 * η) |p.2.2 - L k| with hk | hk
      · exact hfar k _ hk
      · refine hside k _ ?_
        have := (hnear k p.2.2 (by linarith)).2
        linarith [(hp k).resolve_left (by linarith), abs_sub_le p.2.1 (a k p.2.2) (a k (L k))]
    simp [hΦ, F, φ, this]
  · filter_upwards [Metric.closedBall_mem_nhds (L i) hη] with T hT x
    rw [Metric.mem_closedBall, Real.dist_eq] at hT
    have : ∑ k, g k (a i T, T) = a i (L i) - a i T := by
      rw [Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)]
      · simp only [g, sub_self, zero_div]
        rw [h.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hη]
          exact (div_le_one hη).2 hT),
          h.one_of_mem_closedBall (Metric.mem_closedBall_self h.rIn_pos.le)]
        ring
      · by_cases hL : L k = L i
        · refine hside k _ ?_
          have hk' := (hnear k T (by rw [hL]; linarith)).2
          have hi' := (hnear i T (by linarith)).2
          dsimp only
          rw [abs_sub_comm (a k T)] at hk'
          linarith [hsep i k hL.symm hk.symm, abs_sub_le (a i (L i)) (a i T) (a k (L k)),
            abs_sub_le (a i T) (a k T) (a k (L k)), abs_sub_comm (a i T) (a i (L i)),
            abs_sub_comm (a k T) (a k (L k))]
        · refine hfar k _ ?_
          dsimp only
          linarith [hlev k i hL, abs_sub_le (L k) T (L i), abs_sub_comm T (L k)]
    simp [hΦ, F, φ, this]

end BordismPresentation.ModularFunctor

end

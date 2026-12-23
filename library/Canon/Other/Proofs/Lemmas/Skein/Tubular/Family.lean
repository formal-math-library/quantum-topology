import Canon.Other.Proofs.Lemmas.Skein.Tubular.Increment
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tubular maps along a periodic family of curves

Charts along a periodic family of curves, with a periodic partition of unity over the parameters
in `[0, 1]`, give a smooth map of parameters and normal coordinates with the curves in the middle
and prescribed derivatives across them.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology Real

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*} [Fintype ι]

/-- A function of an angle supported near the turns of `m`, positive at `m`. -/
theorem exists_periodic_bump {d : ℝ} (hd : 0 < d) (m : ℝ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Periodic g 1 ∧ (∀ t, 0 ≤ g t) ∧ 0 < g m ∧
      ∀ t ∈ tsupport g, ∃ k : ℤ, |t - k - m| < d := by
  set e := min d (1 / 2) with he
  have he0 : 0 < e := lt_min hd (by norm_num)
  have he1 : e ≤ 1 / 2 := min_le_right _ _
  set c := Real.cos (2 * π * (e / 2))
  have hc : c < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by nlinarith [Real.pi_pos])
      (by positivity)
  refine ⟨fun t => expNegInvGlue (Real.cos (2 * π * (t - m)) - c),
    expNegInvGlue.contDiff.comp ((Real.contDiff_cos.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))).sub contDiff_const),
    fun t => ?_, fun t => expNegInvGlue.nonneg _,
    expNegInvGlue.pos_of_pos (by simp [hc]), fun t ht => ?_⟩
  · show expNegInvGlue _ = expNegInvGlue _
    rw [show 2 * π * (t + 1 - m) = 2 * π * (t - m) + 2 * π by ring, Real.cos_add_two_pi]
  · have h : c ≤ Real.cos (2 * π * (t - m)) := by
      refine closure_minimal (fun t ht => ?_) (isClosed_le
        (g := fun t : ℝ => Real.cos (2 * π * (t - m))) continuous_const (by fun_prop)) ht
      by_contra hlt
      exact ht (expNegInvGlue.zero_of_nonpos
          (by simp only [mem_ofPred_eq, not_le] at hlt; linarith))
    refine ⟨round (t - m), ?_⟩
    set r := t - m - round (t - m) with hr
    have hr' : |r| ≤ 1 / 2 := abs_sub_round (t - m)
    rw [show t - round (t - m) - m = r by rw [hr]; ring]
    have hcr : Real.cos (2 * π * (t - m)) = Real.cos (2 * π * |r|) := by
      rw [show 2 * π * |r| = |2 * π * r| by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)],
        Real.cos_abs, show 2 * π * r = 2 * π * (t - m) - (round (t - m) : ℤ) * (2 * π) by
          rw [hr]; ring, Real.cos_sub_int_mul_two_pi]
    by_contra hge
    have : e / 2 < |r| := by linarith [min_le_left d (1 / 2), not_lt.1 hge]
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ 2 * π * (e / 2))
      (by nlinarith [Real.pi_pos] : 2 * π * |r| ≤ π) (by nlinarith [Real.pi_pos])
    linarith

/-- A periodic partition of unity over parameters in `[0, 1]`, subordinate to a property that
holds near every point of the strip and does not change by a turn. -/
theorem exists_periodic_partition {X : Type*} {C : X → ℝ × ℝ → Prop}
    (hC : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, ∃ x, ∀ᶠ p in 𝓝 (u, t), C x p)
    (hper : ∀ x u t (k : ℤ), C x (u, t) → C x (u, t + k)) :
    ∃ (S : Finset (ℝ × ℝ)) (β : ℝ × ℝ → ℝ × ℝ → ℝ),
      (∀ m, ContDiff ℝ ∞ (β m)) ∧ (∀ m p, β m (p + ((0, 1) : ℝ × ℝ)) = β m p) ∧
      (∀ m p, 0 ≤ β m p) ∧ (∀ m ∈ S, ∃ x, ∀ p ∈ tsupport (β m), C x p) ∧
      (∀ m ∉ S, β m = 0) ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, ∑ m ∈ S, β m (u, t) = 1 := by
  classical
  have hloc : ∀ p : ℝ × ℝ, ∃ f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ f ∧
      (∀ q, f (q + ((0, 1) : ℝ × ℝ)) = f q) ∧ (∀ q, 0 ≤ f q) ∧ (p.1 ∈ Icc (0 : ℝ) 1 → 0 < f p ∧
        ∃ x, ∀ q ∈ tsupport f, C x q) := by
    intro p
    by_cases hp : p.1 ∈ Icc (0 : ℝ) 1
    · obtain ⟨x, hx⟩ := hC p.1 hp p.2
      obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff.1 hx
      let χ : ContDiffBump p.1 := ⟨d / 4, d / 2, by linarith, by linarith⟩
      obtain ⟨g, hg, hgper, hg0, hgm, hgs⟩ := exists_periodic_bump (half_pos hd) p.2
      refine ⟨fun q => χ q.1 * g q.2, (χ.contDiff.comp contDiff_fst).mul (hg.comp contDiff_snd),
        fun q => ?_, fun q => mul_nonneg χ.nonneg (hg0 _), fun _ => ⟨?_, x, fun q hq => ?_⟩⟩
      · show χ (q.1 + 0) * g (q.2 + 1) = _
        rw [add_zero, hgper]
      · exact mul_pos (χ.pos_of_mem_ball (Metric.mem_ball_self χ.rOut_pos)) hgm
      · have h₁ : dist q.1 p.1 ≤ d / 2 := by
          refine closure_minimal (fun y hy => ?_)
            (isClosed_le (f := fun y : ℝ × ℝ => dist y.1 p.1) (by fun_prop) continuous_const) hq
          by_contra hlt
          simp only [mem_ofPred_eq, not_le] at hlt
          exact hy (mul_eq_zero_of_left (χ.zero_of_le_dist hlt.le) _)
        have h₂ : q.2 ∈ tsupport g := by
          refine closure_minimal (t := Prod.snd ⁻¹' tsupport g) (fun y hy => ?_)
            ((isClosed_tsupport g).preimage continuous_snd) hq
          exact subset_tsupport g fun e => hy (mul_eq_zero_of_right _ e)
        obtain ⟨k, hk⟩ := hgs _ h₂
        have h : C x (q.1, q.2 - k) := hd' (by
          rw [Prod.dist_eq, Real.dist_eq (q.2 - k)]
          exact max_lt (by linarith) (by linarith))
        simpa using hper x _ _ k h
    · exact ⟨0, contDiff_const, fun _ => rfl, fun _ => le_rfl, fun h => absurd h hp⟩
  choose f hf hfper hf0 hfpos using hloc
  have hU : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, {q | 0 < f p q} ∈ 𝓝 p := fun p hp =>
    (isOpen_lt continuous_const (hf p).continuous).mem_nhds (hfpos p hp.1).1
  obtain ⟨S, hSI, hS⟩ := (isCompact_Icc.prod isCompact_Icc).elim_nhds_subcover _ hU
  set g : ℝ → ℝ := fun u => expNegInvGlue (u - 1) + expNegInvGlue (-u)
  set den : ℝ × ℝ → ℝ := fun q => ∑ p ∈ S, f p q + g q.1
  have hden : ContDiff ℝ ∞ den :=
    (ContDiff.sum fun p _ => hf p).add
      (((expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).add
        (expNegInvGlue.contDiff.comp contDiff_neg)).comp contDiff_fst)
  have hfk : ∀ p u t (k : ℤ), f p (u, t + k) = f p (u, t) := fun p u t k => by
    have h : Periodic (fun t => f p (u, t)) 1 := fun t => by simpa using hfper p (u, t)
    simpa using h.int_mul k t
  have hsum : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, 0 < ∑ p ∈ S, f p (u, t) := by
    intro u hu t
    obtain ⟨p, hp, hpq⟩ := mem_iUnion₂.1
      (hS (show (u, Int.fract t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 from
        ⟨hu, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩))
    refine Finset.sum_pos' (fun p _ => hf0 p _) ⟨p, hp, ?_⟩
    have hfr : t = Int.fract t + (⌊t⌋ : ℤ) := (Int.fract_add_floor t).symm
    rw [hfr, hfk]
    exact hpq
  have hdpos : ∀ q, 0 < den q := by
    intro q
    by_cases hq : q.1 ∈ Icc (0 : ℝ) 1
    · exact add_pos_of_pos_of_nonneg (hsum q.1 hq q.2)
        (add_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))
    · refine add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun p _ => hf0 p q) ?_
      simp only [mem_Icc, not_and_or, not_le] at hq
      rcases hq with hq | hq
      · exact add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg _)
          (expNegInvGlue.pos_of_pos (by linarith))
      · exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos (by linarith))
          (expNegInvGlue.nonneg _)
  refine ⟨S, fun m q => if m ∈ S then f m q / den q else 0, fun m => ?_, fun m q => ?_,
    fun m q => ?_, fun m hm => ?_, fun m hm => funext fun q => if_neg hm, fun u hu t => ?_⟩
  · by_cases hm : m ∈ S
    · simp only [if_pos hm]
      exact (hf m).div hden fun q => (hdpos q).ne'
    · simp only [if_neg hm]
      exact contDiff_const
  · have : den (q + ((0, 1) : ℝ × ℝ)) = den q := by simp [den, hfper]
    simp only [hfper, this]
  · dsimp only
    split_ifs
    exacts [div_nonneg (hf0 m q) (hdpos q).le, le_rfl]
  · obtain ⟨x, hx⟩ := (hfpos m (hSI m hm).1).2
    refine ⟨x, fun p hp => hx p ?_⟩
    simp only [if_pos hm, div_eq_mul_inv] at hp
    exact tsupport_mul_subset_left hp
  · rw [Finset.sum_congr rfl fun m hm => if_pos hm, ← Finset.sum_div]
    have : g u = 0 := by
      simp [g, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 hu.2),
        expNegInvGlue.zero_of_nonpos (neg_nonpos.2 hu.1)]
    rw [show den (u, t) = ∑ p ∈ S, f p (u, t) by simp [den, this]]
    exact div_self (hsum u hu t).ne'

/-- A map that is smooth near the middle of a strip, made smooth everywhere by reparametrising the
parameters into `[0, 1]` and cutting off the normal coordinates. -/
theorem exists_cutoff {O : Set ((ℝ × ℝ) × (ι → ℝ))} (hO : IsOpen O) (h0 : ∀ p, (p, 0) ∈ O)
    {G : (ℝ × ℝ) × (ι → ℝ) → M} (hG : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (ι → ℝ)) I ∞ G O)
    (hper : ∀ p w, G (p + (0, 1), w) = G (p, w)) :
    ∃ G' : (ℝ × ℝ) × (ι → ℝ) → M, ContMDiff 𝓘(ℝ, (ℝ × ℝ) × (ι → ℝ)) I ∞ G' ∧
      (∀ p w, G' (p + (0, 1), w) = G' (p, w)) ∧ ∃ η > 0, ∀ (u t : ℝ) (w : ι → ℝ), ‖w‖ < η →
        G' ((u, t), w) = G ((Real.smoothTransition u, t), w) := by
  have hev : ∀ᶠ w in 𝓝 (0 : ι → ℝ), ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 2, (q, w) ∈ O :=
    (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun q _ =>
      (Continuous.tendsto' (f := fun z : (ι → ℝ) × (ℝ × ℝ) => (z.2, z.1)) (by fun_prop) (0, q) _
        rfl).eventually_mem (hO.mem_nhds (h0 q))
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 hev
  let χ : ContDiffBump (0 : ι → ℝ) := ⟨r / 4, r / 2, by linarith, by linarith⟩
  set ρ : (ι → ℝ) → ι → ℝ := fun w => χ w • w
  have hρc : ContDiff ℝ ∞ ρ := χ.contDiff.smul contDiff_id
  have hρ : ∀ w, dist (ρ w) 0 < r := fun w => by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg χ.nonneg]
    rcases lt_or_ge ‖w‖ (r / 2) with h | h
    · calc χ w * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right χ.le_one (norm_nonneg w)
        _ < r := by linarith
    · rw [χ.zero_of_le_dist (by rwa [dist_zero_right]), zero_mul]
      exact hr
  have hk : ∀ u t (k : ℤ) w, G ((u, t + k), w) = G ((u, t), w) := fun u t k w => by
    have h : Periodic (fun t => G ((u, t), w)) 1 := fun t => by simpa using hper (u, t) w
    simpa using h.int_mul k t
  refine ⟨fun z => G ((Real.smoothTransition z.1.1, z.1.2), ρ z.2), fun z => ?_, fun p w => ?_,
    r / 4, by linarith, fun u t w hw => ?_⟩
  · set k : ℤ := ⌊z.1.2⌋
    set Q : (ℝ × ℝ) × (ι → ℝ) → (ℝ × ℝ) × (ι → ℝ) := fun z =>
      ((Real.smoothTransition z.1.1, z.1.2 - k), ρ z.2)
    have hQ : ContDiff ℝ ∞ Q :=
      ((Real.smoothTransition.contDiff.comp (contDiff_fst.comp contDiff_fst)).prodMk
        ((contDiff_snd.comp contDiff_fst).sub contDiff_const)).prodMk (hρc.comp contDiff_snd)
    have hmem : Q z ∈ O := hr' (hρ z.2) (Real.smoothTransition z.1.1, z.1.2 - k)
      ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
        by linarith [Int.floor_le z.1.2], by linarith [Int.lt_floor_add_one z.1.2]⟩
    refine ((hG.contMDiffAt (hO.mem_nhds hmem)).comp z hQ.contMDiff.contMDiffAt
      ).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    show G ((_, y.1.2), ρ y.2) = G ((_, y.1.2 - k), ρ y.2)
    conv_rhs => rw [← hk _ _ k, sub_add_cancel]
  · have := hk (Real.smoothTransition p.1) p.2 1 (ρ w)
    simpa using this
  · have : χ w = 1 := χ.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hw.le)
    simp only [ρ, this, one_smul]

variable [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- Along a periodic family of curves, the derivative across the middle of a map may be changed by
any smooth periodic fields over the curves, for parameters in `[0, 1]`, keeping the map near the
middle where the fields vanish. -/
theorem exists_add_linear_family {O : Set ((ℝ × ℝ) × (ι → ℝ))} (hO : IsOpen O)
    (h0 : ∀ p, (p, 0) ∈ O) {G : (ℝ × ℝ) × (ι → ℝ) → M}
    (hG : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (ι → ℝ)) I ∞ G O)
    (hper : ∀ p w, G (p + (0, 1), w) = G (p, w)) {R : ι → ℝ × ℝ → TangentBundle I M}
    (hR : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (R i))
    (hRper : ∀ i p, R i (p + ((0, 1) : ℝ × ℝ)) = R i p) (hRp : ∀ i p, (R i p).proj = G (p, 0)) :
    ∃ G' : (ℝ × ℝ) × (ι → ℝ) → M, ContMDiff 𝓘(ℝ, (ℝ × ℝ) × (ι → ℝ)) I ∞ G' ∧
      (∀ p w, G' (p + (0, 1), w) = G' (p, w)) ∧
      (∀ u t, G' ((u, t), 0) = G ((Real.smoothTransition u, t), 0)) ∧
      (∀ u t w, differential 𝓘(ℝ, ι → ℝ) I (fun w => G' ((u, t), w)) 0 w =
        differential 𝓘(ℝ, ι → ℝ) I (fun w => G ((Real.smoothTransition u, t), w)) 0 w +
          ∑ i, w i • ((R i (Real.smoothTransition u, t)).2 : E)) ∧
      ∃ η > 0, ∀ (u t : ℝ) (w : ι → ℝ), ‖w‖ < η →
        (∀ i, ((R i (Real.smoothTransition u, t)).2 : E) = 0) →
          G' ((u, t), w) = G ((Real.smoothTransition u, t), w) := by
  classical
  have hmid : Continuous fun p => G (p, 0) := continuous_iff_continuousAt.2 fun p =>
    (hG.continuousOn.continuousAt (hO.mem_nhds (h0 p))).comp
      (f := fun p : ℝ × ℝ => (p, (0 : ι → ℝ))) (by fun_prop : Continuous _).continuousAt
  have hk : ∀ u t (k : ℤ), G ((u, t + k), 0) = G ((u, t), 0) := fun u t k => by
    have h : Periodic (fun t => G ((u, t), (0 : ι → ℝ))) 1 := fun t => by
      simpa using hper (u, t) 0
    simpa using h.int_mul k t
  obtain ⟨S, β, hβ, hβper, -, hβsrc, hβ0, hβ1⟩ := exists_periodic_partition
    (C := fun x p => G (p, 0) ∈ (extChartAt I x).source)
    (fun u _ t => ⟨G ((u, t), 0), hmid.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := I) _)⟩)
    (fun x u t k h => by rwa [hk])
  let x : ℝ × ℝ → M := fun m => if hm : m ∈ S then (hβsrc m hm).choose else G (m, 0)
  have hx : ∀ m, ∀ p ∈ tsupport (β m), G (p, 0) ∈ (extChartAt I (x m)).source := fun m p hp => by
    by_cases hm : m ∈ S
    · simp only [x, dif_pos hm]
      exact (hβsrc m hm).choose_spec p hp
    · exact absurd hp (by simp [hβ0 m hm, tsupport])
  obtain ⟨O₁, G₁, hO₁, h0₁, hG₁, hper₁, hmid₁, hfix₁, hd₁⟩ :=
    exists_add_linear hO h0 hG hper hR hRper hRp S hβ hβper hx
  obtain ⟨G', hG', hper', η, hη, hG'eq⟩ := exists_cutoff hO₁ h0₁ hG₁ hper₁
  refine ⟨G', hG', hper', fun u t => ?_, fun u t w => ?_, η, hη, fun u t w hw hR0 => ?_⟩
  · rw [hG'eq u t 0 (by simpa using hη), hmid₁]
  · have e : (fun w => G' ((u, t), w)) =ᶠ[𝓝 0] fun w => G₁ ((Real.smoothTransition u, t), w) :=
      Metric.eventually_nhds_iff.2 ⟨η, hη, fun w hw => hG'eq u t w (by rwa [← dist_zero_right])⟩
    rw [show differential 𝓘(ℝ, ι → ℝ) I (fun w => G' ((u, t), w)) 0 =
      differential 𝓘(ℝ, ι → ℝ) I (fun w => G₁ ((Real.smoothTransition u, t), w)) 0 from
        e.mfderiv_eq, hd₁, hβ1 _ ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩,
      one_smul]
  · rw [hG'eq u t w hw, hfix₁ _ _ hR0]

end Canon.Skein

end

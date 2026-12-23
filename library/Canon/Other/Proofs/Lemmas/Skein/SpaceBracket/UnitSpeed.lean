import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.RateReparam
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Reparam
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Reversal
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Descending
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Ambient

/-!
# Branches over the origin at unit speed

A link in general position can be run through so that its shadow has unit speed near the origin.
Where it runs in the model of a crossing its two branches over the origin are then the axes, the
upper one the first, each run at unit speed in one of its directions.
-/

noncomputable section

open scoped ContDiff Topology
open Set Function Filter

namespace Canon.Skein.SpaceBracket

open FrameParity WritheForm

/-- Near every parameter over the origin the shadow has unit speed. -/
def HasUnitSpeed (L : Link) : Prop :=
  ∀ q : Fin L.numComponents × ℝ, L.shadow q.1 q.2 = 0 →
    ∀ᶠ u in 𝓝 q.2, (deriv (L.shadow q.1) u).1 ^ 2 + (deriv (L.shadow q.1) u).2 ^ 2 = 1

/-- A link in general position can be run through forwards with unit speed over the origin. -/
theorem exists_hasUnitSpeed {L : Link} (hg : L.IsGeneric) :
    ∃ (M : Link) (e : Fin L.numComponents ≃ Fin M.numComponents)
      (h : Fin L.numComponents → CircleReparam), M.IsGeneric ∧
      (∀ i t, M.curve (e i) ((h i).toFun t) = L.curve i t) ∧
      (⋃ i, range (M.curve i)) = (⋃ i, range (L.curve i)) ∧ HasUnitSpeed M := by
  have hab : ∀ i, ∃ a b : ℝ, a < b ∧ b < a + 1 ∧
      ∀ t, L.shadow i t = 0 → ∃ k : ℤ, t = a + k ∨ t = b + k := by
    intro i
    by_cases h₀ : ∃ t, L.shadow i t = 0
    swap
    · exact ⟨0, 1 / 2, by norm_num, by norm_num, fun t ht => absurd ⟨t, ht⟩ h₀⟩
    obtain ⟨t₁, h₁⟩ := h₀
    by_cases h : ∃ t, L.shadow i t = 0 ∧ ¬SameParam (i, t₁) (i, t)
    swap
    · refine ⟨t₁, t₁ + 1 / 2, by linarith, by linarith, fun t ht => ?_⟩
      by_contra hc
      exact h ⟨t, ht, fun ⟨_, k, hk⟩ => hc ⟨k, .inl hk⟩⟩
    obtain ⟨t₂, h₂, hne⟩ := h
    have hfr : Int.fract (t₂ - t₁) ≠ 0 := fun e => hne ⟨rfl, ⌊t₂ - t₁⌋, by
      have := Int.fract_add_floor (t₂ - t₁)
      simp only
      linarith⟩
    refine ⟨t₁, t₁ + Int.fract (t₂ - t₁), ?_, by linarith [Int.fract_lt_one (t₂ - t₁)],
      fun t ht => ?_⟩
    · linarith [(Int.fract_nonneg (t₂ - t₁)).lt_of_ne' hfr]
    · rcases hg.sameParam_or (p := (i, t₁)) (q := (i, t₂)) (r := (i, t))
        (h₁.trans h₂.symm) (h₁.trans ht.symm) with e | ⟨-, k, hk⟩ | ⟨-, k, hk⟩
      · exact absurd e hne
      · exact ⟨k, .inl hk⟩
      · refine ⟨k + ⌊t₂ - t₁⌋, .inr ?_⟩
        have := Int.fract_add_floor (t₂ - t₁)
        simp only at hk
        push_cast
        linarith
  choose a b hlt hlt' hcover using hab
  let G : Fin L.numComponents → ℝ → ℝ := fun i t =>
    √((deriv (L.shadow i) t).1 ^ 2 + (deriv (L.shadow i) t).2 ^ 2)
  have hsq : ∀ i t, 0 < (deriv (L.shadow i) t).1 ^ 2 + (deriv (L.shadow i) t).2 ^ 2 := by
    intro i t
    by_contra h
    have h₁ := sq_nonneg (deriv (L.shadow i) t).1
    have h₂ := sq_nonneg (deriv (L.shadow i) t).2
    exact hg.immersed i t (Prod.ext (sq_eq_zero_iff.1 (by linarith))
      (sq_eq_zero_iff.1 (by linarith)))
  have hGp : ∀ i, Periodic (G i) 1 := fun i t => by
    have := L.deriv_shadow_add_int i t 1
    rw [Int.cast_one] at this
    simp only [G, this]
  have hcd : ∀ i, ContDiff ℝ ∞ (G i) := fun i => by
    have hs : ContDiff ℝ ∞ (L.shadow i) :=
      (contDiff_euclidean.1 (L.smooth i) 0).prodMk (contDiff_euclidean.1 (L.smooth i) 1)
    have hd : ContDiff ℝ ∞ (deriv (L.shadow i)) := hs.deriv'
    exact ((hd.fst.pow 2).add (hd.snd.pow 2)).sqrt fun t => (hsq i t).ne'
  choose h hha hhb hra hrb using fun i => CircleReparam.exists_of_rate (hlt i) (hlt' i) (hGp i)
    isOpen_univ (hcd i).contDiffOn (mem_univ _) (mem_univ _)
    (Real.sqrt_pos.2 (hsq i (a i))) (Real.sqrt_pos.2 (hsq i (b i)))
  obtain ⟨M, -, e, hM⟩ := L.exists_isIsotopic_reparam fun i => (h i).symm
  have H : ∀ i t, M.curve (e i) ((h i).toFun t) = L.curve i t := fun i t => by
    rw [hM]
    exact congrArg (L.curve i) ((h i).toOrderIso.symm_apply_apply t)
  refine ⟨M, e, h, hg.of_reparam H, H, ?_, fun q hq => ?_⟩
  · refine Set.ext fun x => ?_
    simp only [mem_iUnion, mem_range]
    constructor
    · rintro ⟨j, t, rfl⟩
      exact ⟨e.symm j, _, by rw [← hM, e.apply_symm_apply]⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨e i, _, H i t⟩
  obtain ⟨⟨i, t⟩, rfl⟩ := Link.moveParam_surjective (e := e) (h := h) q
  rw [Link.shadow_moveParam H] at hq
  obtain ⟨k, hk⟩ := hcover i t hq
  have hper : Periodic (deriv (h i).toFun) 1 := fun s => by
    rw [← deriv_comp_add_const (f := (h i).toFun), funext fun u => (h i).map_add_one u]
    simp
  have hrate : ∀ᶠ s in 𝓝 t, deriv (h i).toFun s = G i s := by
    have key : ∀ c, (∀ᶠ s in 𝓝 c, deriv (h i).toFun s = G i s) →
        ∀ᶠ s in 𝓝 (c + (k : ℝ)), deriv (h i).toFun s = G i s := fun c hc => by
      have hc' : Tendsto (fun s : ℝ => s - k) (𝓝 (c + (k : ℝ))) (𝓝 c) := by
        simpa using (continuous_sub_right (k : ℝ)).tendsto (c + (k : ℝ))
      filter_upwards [hc'.eventually hc] with s hs
      have e₁ := hper.sub_int_mul_eq (x := s) (n := k)
      have e₂ := (hGp i).sub_int_mul_eq (x := s) (n := k)
      rw [mul_one] at e₁ e₂
      rw [← e₁, ← e₂, hs]
    rcases hk with rfl | rfl
    exacts [key _ (hra i), key _ (hrb i)]
  have hcont : Tendsto (h i).toOrderIso.symm (𝓝 ((h i).toFun t)) (𝓝 t) := by
    have := (h i).contDiff_symm.continuous.tendsto ((h i).toFun t)
    rwa [show (h i).toOrderIso.symm ((h i).toFun t) = t from
      (h i).toOrderIso.symm_apply_apply t] at this
  show ∀ᶠ u in 𝓝 ((h i).toFun t),
    (deriv (M.shadow (e i)) u).1 ^ 2 + (deriv (M.shadow (e i)) u).2 ^ 2 = 1
  filter_upwards [hcont.eventually hrate] with u hu
  have hd := Link.deriv_shadow_moveParam H (i, (h i).toOrderIso.symm u)
  simp only [Link.moveParam, CircleReparam.toFun_symm, hu] at hd
  have hG : G i ((h i).toOrderIso.symm u) ^ 2 =
      (deriv (L.shadow i) ((h i).toOrderIso.symm u)).1 ^ 2 +
        (deriv (L.shadow i) ((h i).toOrderIso.symm u)).2 ^ 2 := Real.sq_sqrt (hsq _ _).le
  have hpos := hsq i ((h i).toOrderIso.symm u)
  rw [← hG] at hpos
  rw [hd] at hG
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, ← mul_add] at hG
  nlinarith [hG, hpos]

/-- Reversing components keeps unit speed over the origin. -/
lemma HasUnitSpeed.reverseComponents {L : Link} (hu : HasUnitSpeed L)
    (r : Fin L.numComponents → Bool) : HasUnitSpeed (L.reverseComponents r) := by
  intro q hq
  obtain ⟨⟨i, t⟩, rfl⟩ := Link.reverseParam_surjective r q
  rw [Link.shadow_reverseParam] at hq
  have hev := hu (i, t) hq
  have hcont : Tendsto (fun u : ℝ => if r i then -u else u)
      (𝓝 (Link.reverseParam r (i, t)).2) (𝓝 t) := by
    cases hr : r i
    · simp only [Link.reverseParam, hr, Bool.false_eq_true, if_false]
      exact tendsto_id
    · simp only [Link.reverseParam, hr, if_true]
      simpa using (continuous_neg (G := ℝ)).tendsto (-t)
  filter_upwards [hcont.eventually hev] with u hu'
  have hd := Link.deriv_shadow_reverseParam r (i, if r i then -u else u)
  rw [show Link.reverseParam r (i, if r i then -u else u) = (i, u) from Prod.ext rfl (by
    cases hr : r i <;> simp [Link.reverseParam, hr])] at hd
  show (deriv ((L.reverseComponents r).shadow i) u).1 ^ 2 +
    (deriv ((L.reverseComponents r).shadow i) u).2 ^ 2 = 1
  rw [hd]
  cases hr : r i <;> simpa [hr] using hu'

/-- Reversing components keeps the points of a link. -/
lemma iUnion_range_reverseComponents (L : Link) (r : Fin L.numComponents → Bool) :
    (⋃ i, range ((L.reverseComponents r).curve i)) = ⋃ i, range (L.curve i) := by
  refine iUnion_congr fun i => ?_
  show range (fun t => if r i then L.curve i (-t) else L.curve i t) = range (L.curve i)
  cases r i
  · rfl
  · exact neg_surjective.range_comp (L.curve i)

variable {L : Link} {ε : ℝ}

/-- The link runs in the scaled model of a crossing over a square about the origin. -/
def IsCrossingOverSquare (L : Link) (ε : ℝ) : Prop :=
  ∀ x : E3, |x 0| < 3 * ε → |x 1| < 3 * ε →
    ((∃ i t, L.curve i t = x) ↔ ε⁻¹ • x ∈ crossingModel)

/-- The branches over the origin of the model of a crossing are the axes, run at unit speed, the
higher one the first axis. -/
theorem exists_branch (hε : 0 < ε) (hL : IsCrossingOverSquare L ε) (hu : HasUnitSpeed L)
    {q : Fin L.numComponents × ℝ} (hq : L.shadow q.1 q.2 = 0) :
    (L.curve q.1 q.2 2 = ε * bend 0 ∧ ∃ s : ℝ, s ^ 2 = 1 ∧
      ∀ᶠ u in 𝓝 0, L.shadow q.1 (q.2 + u) = (s * u, 0)) ∨
    (L.curve q.1 q.2 2 = 0 ∧ ∃ s : ℝ, s ^ 2 = 1 ∧
      ∀ᶠ u in 𝓝 0, L.shadow q.1 (q.2 + u) = (0, s * u)) := by
  set c := L.curve q.1
  obtain ⟨hc0, hc1⟩ := Prod.ext_iff.1 hq
  simp only [Link.shadow, Prod.fst_zero, Prod.snd_zero] at hc0 hc1
  have hcj : ∀ j : Fin 3, Continuous fun s => c s j := fun j =>
    (contDiff_euclidean.1 (L.smooth q.1) j).continuous
  have hsmooth : ∀ j : Fin 3, Differentiable ℝ fun s => c s j := fun j =>
    (contDiff_euclidean.1 (L.smooth q.1) j).differentiable (by simp)
  have hnear : ∀ j : Fin 3, c q.2 j = 0 → ∀ᶠ s in 𝓝 q.2, |c s j| < 3 * ε := fun j hj =>
    (hcj j).abs.continuousAt.eventually_lt continuousAt_const (by rw [hj, abs_zero]; positivity)
  have hmodel : ∀ᶠ s in 𝓝 q.2, ε⁻¹ • c s ∈ crossingModel := by
    filter_upwards [hnear 0 hc0, hnear 1 hc1] with s h0 h1
    exact (hL _ h0 h1).1 ⟨_, _, rfl⟩
  -- the coordinate that vanishes, and the one that has unit speed
  have line : ∀ j k : Fin 3, (∀ᶠ s in 𝓝 q.2, c s j = 0) → c q.2 k = 0 →
      (∀ s, (deriv (L.shadow q.1) s).1 ^ 2 + (deriv (L.shadow q.1) s).2 ^ 2 =
        deriv (fun w => c w j) s ^ 2 + deriv (fun w => c w k) s ^ 2) →
      ∃ s : ℝ, s ^ 2 = 1 ∧ ∀ᶠ u in 𝓝 0, c (q.2 + u) j = 0 ∧ c (q.2 + u) k = s * u := by
    intro j k hj hk hsum
    have hd : ∀ᶠ s in 𝓝 q.2, deriv (fun w => c w k) s ^ 2 = 1 := by
      filter_upwards [hu q hq, hj.eventually_nhds] with s hs hs'
      rw [hsum, Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) hs'] at hs
      simpa using hs
    set s₀ := deriv (fun w => c w k) q.2
    have hs₀ : s₀ ^ 2 = 1 := hd.self_of_nhds
    have hd' : ∀ᶠ s in 𝓝 q.2, deriv (fun w => c w k) s = s₀ := by
      have hclose : ∀ᶠ s in 𝓝 q.2, |deriv (fun w => c w k) s - s₀| < 1 :=
        ((((contDiff_euclidean.1 (L.smooth q.1) k).continuous_deriv (by simp)).sub
          continuous_const).abs).continuousAt.eventually_lt continuousAt_const (by simp [c])
      filter_upwards [hd, hclose] with s h₁ h₂
      rw [← sub_eq_zero]
      have h := abs_lt.1 h₂
      rcases sq_eq_one_iff.1 h₁ with e | e <;> rcases sq_eq_one_iff.1 hs₀ with e' | e' <;>
        linarith
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hd'.and hj)
    refine ⟨s₀, hs₀, Metric.eventually_nhds_iff_ball.2 ⟨r, hr, fun u hu' => ?_⟩⟩
    have hmem : q.2 + u ∈ Metric.ball q.2 r := by simpa [Real.dist_eq] using hu'
    refine ⟨(hball _ hmem).2, ?_⟩
    have := Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball q.2 r).isPreconnected
      (hsmooth k).differentiableOn
      (g := fun s => s₀ * (s - q.2))
      ((differentiable_id.sub_const q.2).const_mul s₀).differentiableOn
      (fun s hs => by
        rw [(hball s hs).1]
        simp)
      (Metric.mem_ball_self hr) (by simp [hk]) hmem
    simpa using this
  have hsum : ∀ s, (deriv (L.shadow q.1) s).1 ^ 2 + (deriv (L.shadow q.1) s).2 ^ 2 =
      deriv (fun w => c w 0) s ^ 2 + deriv (fun w => c w 1) s ^ 2 := fun s => by
    rw [show deriv (L.shadow q.1) s = (deriv (fun w => c w 0) s, deriv (fun w => c w 1) s) from
      (((hsmooth 0) s).hasDerivAt.prodMk ((hsmooth 1) s).hasDerivAt).deriv]
  rcases hmodel.self_of_nhds with ⟨-, hz⟩ | ⟨-, hz⟩
  · have hc0' : c q.2 0 = 0 := hc0
    simp only [PiLp.smul_apply, smul_eq_mul, hc0', mul_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at hz
    rw [inv_mul_eq_iff_eq_mul₀ hε.ne'] at hz
    refine .inl ⟨hz, ?_⟩
    have hpos : ∀ᶠ s in 𝓝 q.2, 0 < c s 2 :=
      continuousAt_const.eventually_lt (hcj 2).continuousAt
        (by show 0 < c q.2 2; rw [hz]; exact mul_pos hε (bend_pos (by norm_num)))
    obtain ⟨s, hs, he⟩ := line 1 0 (by
      filter_upwards [hmodel, hpos] with w hw hw'
      rcases hw with ⟨h, -⟩ | ⟨-, h⟩
      · simpa [hε.ne'] using h
      · simp [hε.ne', hw'.ne'] at h) hc0 (fun w => by rw [hsum]; ring)
    exact ⟨s, hs, he.mono fun u hu' => Prod.ext hu'.2 hu'.1⟩
  · simp only [PiLp.smul_apply, smul_eq_mul, mul_eq_zero, inv_eq_zero, hε.ne', false_or] at hz
    refine .inr ⟨hz, ?_⟩
    have hlow : ∀ᶠ s in 𝓝 q.2, ε⁻¹ * c s 2 < bend ((ε⁻¹ * c s 0) ^ 2) := by
      refine ((hcj 2).const_mul ε⁻¹).continuousAt.eventually_lt
        (continuous_bend.comp ((hcj 0).const_mul ε⁻¹ |>.pow 2)).continuousAt ?_
      rw [hz, show c q.2 0 = 0 from hc0, mul_zero]
      exact bend_pos (by norm_num)
    obtain ⟨s, hs, he⟩ := line 0 1 (by
      filter_upwards [hmodel, hlow] with w hw hw'
      rcases hw with ⟨-, h⟩ | ⟨h, -⟩
      · simp only [PiLp.smul_apply, smul_eq_mul] at h
        exact absurd h hw'.ne
      · simpa [hε.ne'] using h) hc1 hsum
    exact ⟨s, hs, he.mono fun u hu' => Prod.ext hu'.1 hu'.2⟩

end Canon.Skein.SpaceBracket

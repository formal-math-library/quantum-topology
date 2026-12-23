/-
Turning under injective maps of the plane.
-/
import Canon.Lemmas.HandleCalculus.LineField.PuncturedTube
import Canon.Lemmas.Port.Topology.InvarianceOfDomain
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Crosscut

/-!
# Turning under injective maps and reparametrisations

An injective continuous map of a square into the plane which fixes the centre keeps the turning of
the closed curves round the centre up to one sign, by invariance of domain.  Running through a
curve by a bijection of the time keeps the turning or changes its sign.

## Main results

* `Canon.MarkedSphere.logChange_comp_injective`: injective maps.
* `Canon.MarkedSphere.logChange_comp_bijective`: reparametrisations.
-/

noncomputable section

open Set Topology Metric
open scoped Real

namespace Canon.MarkedSphere

/-- Running through a curve by a bijection of the segment keeps or negates the turning. -/
theorem logChange_comp_bijective {γ : unitInterval → ℂ} (hγ : Continuous γ) (h0 : ∀ t, γ t ≠ 0)
    {u : unitInterval → unitInterval} (hu : Continuous u) (hb : Function.Bijective u) :
    Complex.logChange (γ ∘ u) = Complex.logChange γ ∨
      Complex.logChange (γ ∘ u) = -Complex.logChange γ := by
  obtain ⟨ℓ, hℓ, hexp⟩ := Complex.exists_continuous_log_of_ne_zero hγ h0
  have h := Complex.logChange_eq (γ := γ ∘ u) (hℓ.comp hu) fun t ↦ hexp (u t)
  obtain ⟨a, ha⟩ := hb.2 0
  obtain ⟨b, hb'⟩ := hb.2 1
  rw [h, Complex.logChange_eq hℓ hexp]
  rcases hu.strictMono_of_inj hb.1 with hm | hm
  · left
    have h₀ : u 0 = 0 := le_antisymm
      ((hm.monotone (unitInterval.nonneg' (t := a))).trans ha.le)
      unitInterval.nonneg'
    have h₁ : u 1 = 1 := le_antisymm unitInterval.le_one'
      (hb'.ge.trans (hm.monotone (unitInterval.le_one' (t := b))))
    rw [Function.comp_apply, Function.comp_apply, h₀, h₁]
  · right
    have h₀ : u 0 = 1 := le_antisymm unitInterval.le_one'
      (hb'.ge.trans (hm.antitone (unitInterval.nonneg' (t := b))))
    have h₁ : u 1 = 0 := le_antisymm
      ((hm.antitone (unitInterval.le_one' (t := a))).trans ha.le)
      unitInterval.nonneg'
    rw [Function.comp_apply, Function.comp_apply, h₀, h₁, neg_sub]

/-- **Injective maps of the square.** -/
theorem logChange_comp_injective {f : (Fin 2 → ℝ) → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (closedBall 0 r)) (hi : InjOn f (closedBall 0 r)) (hf0 : f 0 = 0)
    {γ : unitInterval → Fin 2 → ℝ} (hγ : Continuous γ) (hγr : ∀ t, ‖γ t‖ ≤ r)
    (hγ0 : ∀ t, γ t ≠ 0) (hloop : γ 0 = γ 1) :
    Complex.logChange (fun t ↦ f (γ t)) = Complex.logChange (fun t ↦ toComplex (γ t)) ∨
      Complex.logChange (fun t ↦ f (γ t)) = -Complex.logChange (fun t ↦ toComplex (γ t)) := by
  set τ : (Fin 2 → ℝ) ≃L[ℝ] ℂ := toComplex
  set B := closedBall (0 : Fin 2 → ℝ) r
  have h0B : (0 : Fin 2 → ℝ) ∈ B := mem_closedBall_self hr.le
  have hne : ∀ x ∈ B, x ≠ 0 → f x ≠ 0 := fun x hx hx0 h ↦ hx0 (hi hx h0B (h.trans hf0.symm))
  obtain ⟨a, ha, haB⟩ : ∃ a > 0, ∀ z : ℂ, ‖z‖ < a → τ.symm z ∈ B := by
    obtain ⟨a, ha, h⟩ := Metric.mem_nhds_iff.1
      ((τ.symm.continuous.tendsto' 0 0 (map_zero _)).eventually (closedBall_mem_nhds _ hr))
    exact ⟨a, ha, fun z hz ↦ h (mem_ball_zero_iff.2 hz)⟩
  -- the power of the map
  set A : Set (ℝ × ℂ) := ({0} : Set ℝ) ×ˢ (ball (0 : ℂ) a \ {0})
  have hA : ∀ p ∈ A, τ.symm p.2 ∈ B ∧ τ.symm p.2 ≠ 0 := fun p hp ↦
    ⟨haB _ (mem_ball_zero_iff.1 hp.2.1), by simpa using hp.2.2⟩
  obtain ⟨m, l, hl, hfl⟩ := Complex.exists_zpow_mul_exp (convex_singleton (0 : ℝ)) ha
    (F := fun p ↦ f (τ.symm p.2))
    (hf.comp (τ.symm.continuous.comp continuous_snd).continuousOn fun p hp ↦ (hA p hp).1)
    fun p hp ↦ hne _ (hA p hp).1 (hA p hp).2
  have hturn : ∀ w : unitInterval → ℂ, Continuous w → (∀ t, ‖w t‖ < a ∧ w t ≠ 0) → w 0 = w 1 →
      Complex.logChange (fun t ↦ f (τ.symm (w t))) = m * Complex.logChange w := by
    intro w hw hwa hw01
    have h := Complex.logChange_zpow_mul_exp (F := fun p : ℝ × ℂ ↦ f (τ.symm p.2))
      (fun p hp ↦ hp.2.2) hl hfl (γ := fun t ↦ ((0 : ℝ), w t)) (continuous_const.prodMk hw)
      fun t ↦ ⟨rfl, mem_ball_zero_iff.2 (hwa t).1, (hwa t).2⟩
    simpa [hw01] using h
  -- the image surrounds the origin, where the inverse is continuous
  have hsur : f '' B ∈ 𝓝 (0 : ℂ) := by
    set g : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ τ.symm (f (r • x))
    have hsmul : MapsTo (fun x : Fin 2 → ℝ ↦ r • x) (closedBall 0 1) B := fun x hx ↦ by
      rw [mem_closedBall_zero_iff] at hx ⊢
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      nlinarith
    have h := Port.apply_zero_mem_interior_image (f := g)
      (τ.symm.continuous.comp_continuousOn (hf.comp (continuous_const_smul r).continuousOn hsmul))
      fun x hx y hy h ↦ smul_right_injective _ hr.ne'
        (hi (hsmul hx) (hsmul hy) (τ.symm.injective h))
    rw [show g 0 = 0 by simp [g, hf0], mem_interior_iff_mem_nhds] at h
    have h' := τ.toHomeomorph.isOpenMap.image_mem_nhds h
    rw [show τ.toHomeomorph 0 = (0 : ℂ) from map_zero τ] at h'
    refine Filter.mem_of_superset h' ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨r • x, hsmul hx, (τ.apply_symm_apply _).symm⟩
  obtain ⟨b, hb, hbB⟩ := Metric.mem_nhds_iff.1 hsur
  set g := Function.invFunOn f B
  have hgc : ContinuousOn g (f '' B) := by
    refine continuousOn_iff_isClosed.2 fun s hs ↦ ⟨f '' (B ∩ s),
      (((isCompact_closedBall _ _).inter_right hs).image_of_continuousOn
        (hf.mono inter_subset_left)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, p, hp, rfl⟩
      exact ⟨⟨p, ⟨hp, by simpa [g, hi.leftInvOn_invFunOn hp] using hy⟩, rfl⟩, p, hp, rfl⟩
    · rintro ⟨⟨p, ⟨hp, hps⟩, rfl⟩, -⟩
      exact ⟨by simpa [g, hi.leftInvOn_invFunOn hp] using hps, p, hp, rfl⟩
  set A' : Set (ℝ × ℂ) := ({0} : Set ℝ) ×ˢ (ball (0 : ℂ) b \ {0})
  have hA' : ∀ p ∈ A', τ (g p.2) ≠ 0 := fun p hp h ↦ hp.2.2 (by
    rw [mem_singleton_iff, ← Function.invFunOn_eq (hbB hp.2.1),
      show Function.invFunOn f B p.2 = 0 from τ.injective (h.trans (map_zero τ).symm), hf0])
  obtain ⟨n, l', hl', hgl⟩ := Complex.exists_zpow_mul_exp (convex_singleton (0 : ℝ)) hb
    (F := fun p ↦ τ (g p.2))
    (τ.continuous.comp_continuousOn (hgc.comp continuousOn_snd fun p hp ↦ hbB hp.2.1))
    hA'
  -- a small circle
  have hunit : m = 1 ∨ m = -1 := by
    obtain ⟨d, hd, hdb⟩ : ∃ d > 0, ∀ z : ℂ, ‖z‖ < d → ‖z‖ < a ∧ ‖f (τ.symm z)‖ < b := by
      have hc : ContinuousAt (fun z ↦ f (τ.symm z)) 0 :=
        (hf.continuousAt (closedBall_mem_nhds _ hr)).comp_of_eq τ.symm.continuous.continuousAt
          (map_zero _)
      obtain ⟨d, hd, h⟩ := Metric.continuousAt_iff.1 hc b hb
      refine ⟨min d a, lt_min hd ha, fun z hz ↦ ⟨hz.trans_le (min_le_right _ _), ?_⟩⟩
      simpa [hf0] using h (show dist z 0 < d by
        rw [dist_zero_right]; exact hz.trans_le (min_le_left _ _))
    set c : unitInterval → ℂ := fun t ↦ (d / 2 : ℝ) * Complex.exp (2 * π * Complex.I * t)
    have hcc : Continuous c := by fun_prop
    have hcn : ∀ t, ‖c t‖ < d ∧ c t ≠ 0 := fun t ↦ by
      refine ⟨?_, mul_ne_zero (by simp [hd.ne']) (Complex.exp_ne_zero _)⟩
      simp only [c, norm_mul, Complex.norm_real, Real.norm_of_nonneg (half_pos hd).le,
        Complex.norm_exp]
      norm_num
      linarith
    have hc01 : c 0 = c 1 := by simp [c, Complex.exp_two_pi_mul_I]
    have hcturn : Complex.logChange c = 2 * π * Complex.I := by
      simp only [c]
      rw [Complex.logChange_const_mul (by simp [hd.ne']) (by fun_prop)
        (fun t ↦ Complex.exp_ne_zero _), Complex.logChange_exp_two_pi]
    set w : unitInterval → ℂ := fun t ↦ f (τ.symm (c t))
    have hmem : ∀ t, τ.symm (c t) ∈ B := fun t ↦ haB _ (hdb _ (hcn t).1).1
    have hwc : Continuous w := hf.comp_continuous (τ.symm.continuous.comp hcc) hmem
    have h1 : Complex.logChange w = m * (2 * π * Complex.I) :=
      (hturn c hcc (fun t ↦ ⟨(hdb _ (hcn t).1).1, (hcn t).2⟩) hc01).trans (by rw [hcturn])
    have h2 := Complex.logChange_zpow_mul_exp (F := fun p : ℝ × ℂ ↦ τ (g p.2))
      (fun p hp ↦ hp.2.2) hl' hgl (γ := fun t ↦ ((0 : ℝ), w t)) (continuous_const.prodMk hwc)
      fun t ↦ ⟨rfl, mem_ball_zero_iff.2 (hdb _ (hcn t).1).2,
        hne _ (hmem t) (by simpa using (hcn t).2)⟩
    have hback : (fun t ↦ τ (g (w t))) = c := funext fun t ↦ by
      simp only [w, g, hi.leftInvOn_invFunOn (hmem t), τ.apply_symm_apply]
    simp only [hback, hcturn, h1, w, hc01, sub_self, add_zero] at h2
    have h3 : ((n * m : ℤ) : ℂ) = 1 := mul_right_cancel₀ Complex.two_pi_I_ne_zero
      (by push_cast; rw [mul_assoc, ← h2, one_mul])
    exact Int.eq_one_or_neg_one_of_mul_eq_one (by rw [mul_comm]; exact_mod_cast h3)
  -- the curve drawn to the centre
  obtain ⟨k, hk, hk1, hka⟩ : ∃ k > (0 : ℝ), k ≤ 1 ∧ ∀ t, ‖τ (k • γ t)‖ < a := by
    obtain ⟨M, hM⟩ := (isCompact_range (τ.continuous.comp hγ).norm).bddAbove
    set d := a / (max M 0 + 1)
    have hd : 0 < d := by positivity
    refine ⟨min 1 d, lt_min one_pos hd, min_le_left _ _, fun t ↦ ?_⟩
    have hMt : ‖τ (γ t)‖ ≤ max M 0 := (hM ⟨t, rfl⟩).trans (le_max_left _ _)
    rw [map_smul, norm_smul, Real.norm_of_nonneg (le_min zero_le_one hd.le)]
    calc min 1 d * ‖τ (γ t)‖ ≤ d * max M 0 := by gcongr; exact min_le_right _ _
      _ < d * (max M 0 + 1) := by nlinarith
      _ = a := div_mul_cancel₀ _ (by positivity)
  set c : ℝ → ℝ := fun s ↦ 1 - s * (1 - k)
  have hc : ∀ s ∈ Icc (0 : ℝ) 1, 0 < c s ∧ c s ≤ 1 := fun s hs ↦
    ⟨by simp only [c]; nlinarith [hs.1, hs.2], by simp only [c]; nlinarith [hs.1, hs.2]⟩
  set G : unitInterval × unitInterval → ℂ := fun p ↦ f (c (p.1 : ℝ) • γ p.2)
  have hmem : ∀ p : unitInterval × unitInterval, c (p.1 : ℝ) • γ p.2 ∈ B := fun p ↦ by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hc _ p.1.2).1.le]
    nlinarith [hγr p.2, norm_nonneg (γ p.2), (hc _ p.1.2).1, (hc _ p.1.2).2]
  have hGc : Continuous G := hf.comp_continuous (by simp only [c]; fun_prop) hmem
  have hG0 : ∀ p, G p ≠ 0 := fun p ↦
    hne _ (hmem p) (smul_ne_zero (hc _ p.1.2).1.ne' (hγ0 p.2))
  have hside := Complex.logChange_boundary hGc hG0
  have hbot : (fun s : unitInterval ↦ G (s, 0)) = fun s : unitInterval ↦ G (s, 1) :=
    funext fun s ↦ by simp only [G, hloop]
  rw [hbot, add_comm (Complex.logChange fun u ↦ G (0, u)), add_right_inj] at hside
  have hl0 : (fun u ↦ G (0, u)) = fun t ↦ f (γ t) := by simp [G, c]
  have hl1 : (fun u ↦ G (1, u)) = fun t ↦ f (τ.symm (τ (k • γ t))) :=
    funext fun u ↦ by rw [τ.symm_apply_apply]; simp [G, c]
  rw [hl0, hl1, hturn (fun t ↦ τ (k • γ t)) (τ.continuous.comp (hγ.const_smul k))
    (fun t ↦ ⟨hka t, by simp [hk.ne', hγ0 t]⟩) (by simp only [hloop])] at hside
  have hsm : (fun t ↦ τ (k • γ t)) = fun t ↦ (k : ℂ) * τ (γ t) :=
    funext fun t ↦ by rw [map_smul, Complex.real_smul]
  have hscale : Complex.logChange (fun t ↦ τ (k • γ t)) = Complex.logChange (fun t ↦ τ (γ t)) := by
    rw [hsm]
    exact Complex.logChange_const_mul (by simp [hk.ne']) (τ.continuous.comp hγ)
      fun t ↦ by simp [hγ0 t]
  rw [hscale] at hside
  rcases hunit with rfl | rfl <;> [left; right] <;> simp [← hside]

end Canon.MarkedSphere

import Canon.Bridge.Proofs.HigherBord.Smoothing.Hyperplanes
import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.TangleGeneral.Generation.Proofs.Pair.Follow
import Canon.TangleGeneral.Generation.Proofs.Pair.FormSlot
import Canon.TangleGeneral.Generation.Proofs.Pair.UnitCurve

/-!
# Families of pair members have the form of a pair

When each member of a marked family of curves is a pair member, the centres move smoothly, as the
critical points of the slope do, and following the smooth curves with unit speed from a centre
shows that the pair curves together are one smooth family.  So the family has the form of a pair.

## Main results

* `TangleGeneral.Generation.exists_isFormOf_of_isPairMember`: the form.
-/

open Filter Metric Set HigherBord HigherTangle
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation

variable {k l : ℕ} {kk : Fin (k + 1) → ℕ} {σ : MarkedSimplex kk l}
  {c : ExtSimplex l → ∀ i, Fin (kk i)} {D : ExtSimplex l → Set ℝ}
  {γ : ExtSimplex l → ℝ → Fin (k + 1) → ℝ}
  (hγ : ∀ s, IsPairCurveIn (fun i j ↦ (σ.I i).a j s) (fun i j ↦ (σ.I i).b j s) (c s) (D s) (γ s))
  (hS : ∀ s, γ s '' D s = memberSet σ s)
  (hw : ∀ s, ∀ v ∈ D s, 0 < memberMark σ s (γ s v) ⬝ᵥ deriv (γ s) v)

include hγ hS hw

/-- About a point of a pair member smooth curves with unit speed follow the nearby members. -/
theorem exists_followingCurve {s₀ : ExtSimplex l} {v₀ : ℝ} (hv₀ : v₀ ∈ D s₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ (Φ : ℝ × (Fin (l + 1) → ℝ) → Fin (k + 1) → ℝ) (u : ExtSimplex l → ℝ),
      ContDiffOn ℝ ∞ Φ (Ioo (-ε) ε ×ˢ ball s₀.1 ε) ∧ u s₀ = v₀ ∧
      (∀ s : ExtSimplex l, s.1 ∈ ball s₀.1 ε → ∀ v ∈ Ioo (-ε) ε,
        v + u s ∈ D s ∧ γ s (v + u s) = Φ (v, s.1)) ∧
      ∀ t₀ ∈ Ioo (-ε) ε, ∀ (O : Set (Fin (l + 1) → ℝ))
        (e : (Fin (l + 1) → ℝ) → Fin (k + 1) → ℝ), IsOpen O → s₀.1 ∈ O →
        ContDiffOn ℝ ∞ e O → e s₀.1 = Φ (t₀, s₀.1) →
        (∀ s : ExtSimplex l, s.1 ∈ O → e s.1 ∈ memberSet σ s) →
        ∃ T : (Fin (l + 1) → ℝ) → ℝ, ContDiff ℝ ∞ T ∧ T s₀.1 = t₀ ∧
          ∀ᶠ p in 𝓝 s₀.1, ∀ s : ExtSimplex l, s.1 = p → Φ (T p, p) = e p := by
  have h₀ := hγ s₀
  have hx : ((0 : Fin 0 → ℝ), γ s₀ v₀, s₀) ∈ σ.M :=
    (hS s₀).subset (mem_image_of_mem (γ s₀) hv₀)
  have hV : ((0 : Fin 0 → ℝ), deriv (γ s₀) v₀) ∈
      verticalSpace σ.M ((0 : Fin 0 → ℝ), γ s₀ v₀, s₀) := by
    change ((0, deriv (γ s₀) v₀, 0) : Ambient 0 (k + 1) l) ∈ tangentSpace _ _
    refine mem_tangentSpace_of_hasDerivAt
      (γ := fun t ↦ ((0 : Fin 0 → ℝ), γ s₀ (v₀ + t), s₀.1))
      ((hasDerivAt_const 0 _).prodMk ((HasDerivAt.comp_const_add v₀ 0
        (by simpa using h₀.hasDerivAt hv₀)).prodMk (hasDerivAt_const 0 _)))
      (by simp [Total.toAmbient]) ?_
    have hc : Continuous fun t : ℝ ↦ v₀ + t := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (h₀.isOpen.mem_nhds (by simpa using hv₀ : v₀ + 0 ∈ D s₀))] with t ht
    exact ⟨_, (hS s₀).subset (mem_image_of_mem (γ s₀) ht), rfl⟩
  obtain ⟨ε, hε, Φ, hΦ, hΦ₀, hmem, hsec⟩ := exists_unitCurve σ hx hV
    (by simpa only [h₀.deriv_coord hv₀] using h₀.speed v₀ hv₀)
    (memberMark_of_mem hx ▸ hw s₀ v₀ hv₀)
  have hsl : ∀ s : ExtSimplex l, s.1 ∈ ball s₀.1 ε →
      ∃ u, ∀ v ∈ Ioo (-ε) ε, v + u ∈ D s ∧ γ s (v + u) = Φ (v, s.1) := fun s hs ↦ by
    refine (hγ s).exists_eq_comp_add (hw s) isOpen_Ioo ordConnected_Ioo (fun v hv ↦ ?_)
      (fun v hv ↦ (hmem v s hv hs).2.1) (fun v hv ↦ (hS s).symm ▸ (hmem v s hv hs).1)
      fun v hv ↦ (hmem v s hv hs).2.2
    exact DifferentiableAt.comp (f := fun t : ℝ ↦ (t, s.1)) v
      ((hΦ.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨hv, hs⟩)).differentiableAt
        (by simp)) (differentiableAt_id.prodMk (differentiableAt_const _))
  choose! u hu using hsl
  refine ⟨ε, hε, Φ, u, hΦ, ?_, hu, hsec⟩
  have h := hu s₀ (mem_ball_self hε) 0 ⟨neg_lt_zero.2 hε, hε⟩
  rw [zero_add, hΦ₀] at h
  exact h₀.injOn h.1 hv₀ h.2

omit hγ hS hw in
/-- The members are given by a smooth family near a time and a parameter. -/
private def IsSmoothAt (D : ExtSimplex l → Set ℝ) (γ : ExtSimplex l → ℝ → Fin (k + 1) → ℝ)
    (s₀ : ExtSimplex l) (v₀ : ℝ) : Prop :=
  ∃ (Ψ : ℝ × (Fin (l + 1) → ℝ) → Fin (k + 1) → ℝ) (O : Set (ℝ × (Fin (l + 1) → ℝ))),
    IsOpen O ∧ (v₀, s₀.1) ∈ O ∧ ContDiffOn ℝ ∞ Ψ O ∧
      ∀ (v : ℝ) (s : ExtSimplex l), (v, s.1) ∈ O → v ∈ D s ∧ γ s v = Ψ (v, s.1)

omit hγ hS hw in
/-- A smooth translation of time keeps smoothness. -/
private theorem isSmoothAt_of_translation {s₀ : ExtSimplex l} {v₀ ε : ℝ}
    {Φ : ℝ × (Fin (l + 1) → ℝ) → Fin (k + 1) → ℝ} {τ : (Fin (l + 1) → ℝ) → ℝ}
    {u : ExtSimplex l → ℝ} (hε : 0 < ε)
    (hΦ : ContDiffOn ℝ ∞ Φ (Ioo (-ε) ε ×ˢ ball s₀.1 ε))
    (hu : ∀ s : ExtSimplex l, s.1 ∈ ball s₀.1 ε → ∀ v ∈ Ioo (-ε) ε,
      v + u s ∈ D s ∧ γ s (v + u s) = Φ (v, s.1))
    (hτ : ContDiff ℝ ∞ τ) (hτ₀ : τ s₀.1 = v₀)
    (hτu : ∀ᶠ p in 𝓝 s₀.1, ∀ s : ExtSimplex l, s.1 = p → τ p = u s) :
    IsSmoothAt D γ s₀ v₀ := by
  obtain ⟨N, hN, hNo, hsN⟩ := _root_.eventually_nhds_iff.1 hτu
  set F : ℝ × (Fin (l + 1) → ℝ) → ℝ × (Fin (l + 1) → ℝ) := fun q ↦ (q.1 - τ q.2, q.2)
  have hF : ContDiff ℝ ∞ F := (contDiff_fst.sub (hτ.comp contDiff_snd)).prodMk contDiff_snd
  refine ⟨fun q ↦ Φ (F q), F ⁻¹' (Ioo (-ε) ε ×ˢ (ball s₀.1 ε ∩ N)),
    (isOpen_Ioo.prod (isOpen_ball.inter hNo)).preimage hF.continuous,
    ⟨by simp [F, hτ₀, hε], mem_ball_self hε, hsN⟩,
    hΦ.comp hF.contDiffOn fun q hq ↦ ⟨hq.1, hq.2.1⟩, fun v s ⟨hv, hs, hsn⟩ ↦ ?_⟩
  have h := hu s hs _ hv
  have e : v - τ s.1 + u s = v := by rw [hN s.1 hsn s rfl, sub_add_cancel]
  simp only [F] at hv h ⊢
  rwa [e] at h

/-- The family is smooth at the centres. -/
private theorem isSmoothAt_zero (s₀ : ExtSimplex l) : IsSmoothAt D γ s₀ 0 := by
  obtain ⟨ε, hε, Φ, u, hΦ, hu₀, hu, -⟩ := exists_followingCurve hγ hS hw (hγ s₀).zero_mem
  set h₀ : ℝ → ℝ := fun v ↦ γ s₀ v (Fin.last k)
  have hR : IsOpen (Ioo (-ε) ε ×ˢ ball s₀.1 ε) := isOpen_Ioo.prod isOpen_ball
  have hq : ((0 : ℝ), s₀.1) ∈ Ioo (-ε) ε ×ˢ ball s₀.1 ε :=
    ⟨⟨neg_lt_zero.2 hε, hε⟩, mem_ball_self hε⟩
  obtain ⟨H, hH, hHe⟩ := exists_contDiff_eventuallyEq
    ((contDiff_apply ℝ ℝ (Fin.last k)).comp_contDiffOn hΦ) hR hq
  have hd : ∀ {G : ℝ × (Fin (l + 1) → ℝ) → ℝ}, ContDiff ℝ ∞ G → ∀ p,
      (deriv fun t ↦ G (t, p)) = fun t ↦ timeDeriv G (t, p) :=
    fun hG p ↦ funext fun t ↦ (hasDerivAt_timeDeriv hG t p).deriv
  have hline : (fun t ↦ H (t, s₀.1)) =ᶠ[𝓝 0] h₀ := by
    have hc : Continuous fun t : ℝ ↦ (t, s₀.1) := by fun_prop
    filter_upwards [hc.continuousAt.eventually hHe, hc.continuousAt.eventually (hR.mem_nhds hq)]
      with t ht htR
    have h := (hu s₀ htR.2 t htR.1).2
    rw [hu₀, add_zero] at h
    rw [ht]
    exact (congrFun h _).symm
  have hp := (hγ s₀).profile
  have hmin : IsLocalMin (deriv h₀) 0 := eventually_of_mem
    ((hγ s₀).isOpen.mem_nhds (hγ s₀).zero_mem) fun v hv ↦ (eq_or_ne v 0).elim (fun e ↦ e ▸ le_rfl)
      fun hne ↦ (hp.deriv_zero_lt (hγ s₀).isOpen (hγ s₀).ordConnected (hγ s₀).zero_mem hv hne).le
  have hH' := contDiff_timeDeriv (contDiff_timeDeriv hH)
  have e₂ : timeDeriv (timeDeriv H) (0, s₀.1) = 0 := by
    have := hline.deriv.deriv_eq
    rw [hd hH, hd (contDiff_timeDeriv hH), hmin.deriv_eq_zero] at this
    exact this
  have e₃ : deriv (fun t ↦ timeDeriv (timeDeriv H) (t, s₀.1)) 0 ≠ 0 := by
    have := hline.deriv.deriv.deriv_eq
    rw [hd hH, hd (contDiff_timeDeriv hH)] at this
    exact this ▸ hp.third_pos.ne'
  obtain ⟨ψ, η, _, hη, -, -, hψ, hψ₀, hsol⟩ := ParametricMorse.exists_contDiff_implicit
    (Φ := fun z : (Fin (l + 1) → ℝ) × ℝ ↦ timeDeriv (timeDeriv H) (z.2, z.1))
    (hH'.comp (contDiff_snd.prodMk contDiff_fst)) (p₀ := s₀.1) (y₀ := 0) e₂ e₃ one_pos
  have hc : ContinuousAt (fun p ↦ (ψ p, p)) s₀.1 :=
    (hψ.continuous.prodMk continuous_id).continuousAt
  refine isSmoothAt_of_translation hε hΦ hu hψ.neg (by rw [hψ₀, neg_zero]) ?_
  filter_upwards [ball_mem_nhds _ hη,
    hc.eventually (show ∀ᶠ q in 𝓝 (ψ s₀.1, s₀.1), (∀ᶠ z in 𝓝 q, H z = Φ z (Fin.last k)) ∧
      q ∈ Ioo (-ε) ε ×ˢ ball s₀.1 ε by
        rw [hψ₀]; exact hHe.eventuallyEq_nhds.and (hR.eventually_mem hq))] with
    p hpη hp' s hs
  subst hs
  obtain ⟨heq, hν, hsball⟩ := hp'
  have hline' : (fun t ↦ H (t, s.1)) =ᶠ[𝓝 (ψ s.1)] fun t ↦ Φ (t, s.1) (Fin.last k) :=
    (Continuous.prodMk_left s.1).continuousAt.eventually heq
  have e := hline'.deriv.deriv_eq
  rw [hd hH, hd (contDiff_timeDeriv hH)] at e
  exact neg_eq_of_add_eq_zero_right
    ((hγ s).add_eq_zero isOpen_Ioo hν (hu s hsball) (e.symm.trans (hsol s.1 hpη).2.1))

/-- **The family is smooth at every time of every member.** -/
private theorem isSmoothAt {s₀ : ExtSimplex l} {v₀ : ℝ} (hv₀ : v₀ ∈ D s₀) :
    IsSmoothAt D γ s₀ v₀ := by
  refine (hγ s₀).ordConnected.isPreconnected.subset_of_closure_inter_subset
    (u := {v | IsSmoothAt D γ s₀ v}) ?_ ⟨0, (hγ s₀).zero_mem, isSmoothAt_zero hγ hS hw s₀⟩ ?_ hv₀
  · rw [isOpen_iff_mem_nhds]
    rintro v ⟨Ψ, O, hO, hv, hΨ, hΨe⟩
    exact eventually_of_mem ((hO.preimage (Continuous.prodMk_left s₀.1)).mem_nhds hv)
      fun t ht ↦ ⟨Ψ, O, hO, ht, hΨ, hΨe⟩
  rintro v ⟨hcl, hv⟩
  obtain ⟨ε, hε, Φ, u, hΦ, hu₀, hu, hsec⟩ := exists_followingCurve hγ hS hw hv
  obtain ⟨v₁, ⟨Ψ, O, hO, hv₁, hΨ, hΨe⟩, hdist⟩ := Metric.mem_closure_iff.1 hcl ε hε
  have ht₀ : v₁ - v ∈ Ioo (-ε) ε := by
    rw [Real.dist_eq, abs_lt] at hdist
    exact ⟨by linarith [hdist.2], by linarith [hdist.1]⟩
  have he₀ : Ψ (v₁, s₀.1) = Φ (v₁ - v, s₀.1) := by
    rw [← (hu s₀ (mem_ball_self hε) _ ht₀).2, hu₀, sub_add_cancel]
    exact (hΨe v₁ s₀ hv₁).2.symm
  obtain ⟨T, hT, hT₀, hTe⟩ := hsec _ ht₀ _ (fun p ↦ Ψ (v₁, p))
    (hO.preimage (Continuous.prodMk_right v₁)) hv₁
    (hΨ.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hp ↦ hp) he₀
    fun s hs ↦ (hΨe v₁ s hs).2 ▸ (hS s).subset (mem_image_of_mem (γ s) (hΨe v₁ s hs).1)
  refine isSmoothAt_of_translation hε hΦ hu (τ := fun p ↦ v₁ - T p) (contDiff_const.sub hT)
    (by rw [hT₀, sub_sub_cancel]) ?_
  filter_upwards [hTe, ball_mem_nhds s₀.1 hε,
    (hO.preimage (Continuous.prodMk_right v₁)).mem_nhds hv₁,
    hT.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds (hT₀.symm ▸ ht₀))] with
    p hp hpε hpO hpT s hs
  subst hs
  have h₁ := hu s hpε _ hpT
  have h₂ := hΨe v₁ s hpO
  have e := (hγ s).injOn h₁.1 h₂.1 (h₁.2.trans ((hp s rfl).trans h₂.2.symm))
  rw [← e, add_sub_cancel_left]

omit hγ hS hw in
/-- The projection to the extended simplex along the first vertex. -/
private def proj (p : Fin (l + 1) → ℝ) : ExtSimplex l :=
  (ExtSimplex.chart l).symm fun i ↦ p i.succ

omit hγ hS hw in
/-- The projection to the extended simplex is smooth. -/
private theorem contDiff_proj : ContDiff ℝ ∞ fun p : Fin (l + 1) → ℝ ↦ (proj p).1 :=
  ExtSimplex.contDiff_chart_symm.comp (contDiff_pi.2 fun i ↦ contDiff_apply ℝ ℝ i.succ)

omit hγ hS hw in
/-- The projection fixes the extended simplex. -/
private theorem proj_val (s : ExtSimplex l) : proj s.1 = s :=
  (ExtSimplex.chart l).symm_apply_apply s

/-- Near each parameter the times are bounded. -/
private theorem eventually_bounded (s₀ : ExtSimplex l) :
    ∃ R, ∀ᶠ s in 𝓝 s₀, ∀ v ∈ D s, |v| ≤ R := by
  set I := σ.I (Fin.last k) with hI
  set top : ExtSimplex l → ℝ := fun s ↦ I.b (Fin.last _) s
  set bot : ExtSimplex l → ℝ := fun s ↦ I.a 0 s
  set h : ExtSimplex l → ℝ → ℝ := fun s v ↦ γ s v (Fin.last k)
  have hh : ∀ s, ∀ v ∈ D s, h s v ∈ Ioo (bot s) (top s) := fun s ↦ (hγ s).inside
  obtain ⟨a, ha, ha0, had⟩ := (hγ s₀).profile.rise_left
  obtain ⟨b, hb, hb0, hbd⟩ := (hγ s₀).profile.rise_right
  have hslope : ∀ t, t ∈ D s₀ → ∀ m, m < deriv (h s₀) t →
      ∀ᶠ s in 𝓝 s₀, t ∈ D s ∧ m < deriv (h s) t := fun t ht m hm ↦ by
    obtain ⟨Ψ, O, hO, htO, hΨ, hΨe⟩ := isSmoothAt hγ hS hw ht
    have hΨl := (contDiff_apply ℝ ℝ (Fin.last k)).comp_contDiffOn hΨ
    have hd : ∀ s : ExtSimplex l, (t, s.1) ∈ O →
        deriv (h s) t = timeDeriv (fun q ↦ Ψ q (Fin.last k)) (t, s.1) := fun s hs ↦
      ((hasDerivAt_timeDeriv_of_contDiffOn hO hΨl hs).congr_of_eventuallyEq
        (eventually_of_mem ((hO.preimage (Continuous.prodMk_left s.1)).mem_nhds hs)
          fun v hv ↦ congrFun (hΨe v s hv).2 _)).deriv
    have hc : Continuous fun s : ExtSimplex l ↦ (t, s.1) :=
      continuous_const.prodMk continuous_subtype_val
    filter_upwards [hc.continuousAt.eventually (hO.mem_nhds htO),
      (hc.tendsto s₀).eventually (((contDiffOn_timeDeriv hO hΨl).continuousOn.continuousAt
        (hO.mem_nhds htO)).eventually_const_lt (hd s₀ htO ▸ hm))] with s hs hs'
    exact ⟨(hΨe t s hs).1, (hd s hs).symm ▸ hs'⟩
  set m := min (deriv (h s₀) a) (deriv (h s₀) b) / 2
  have hm : 0 < m := half_pos (lt_min had hbd)
  set w := top s₀ - bot s₀ + 1
  have hw₀ : ∀ᶠ s in 𝓝 s₀, top s - bot s < w :=
    ((I.continuous_b _).sub (I.continuous_a _)).continuousAt.eventually_lt_const
      (show top s₀ - bot s₀ < w from lt_add_one _)
  refine ⟨|a| + |b| + w / m, ?_⟩
  filter_upwards [hslope a ha m ((half_lt_self (lt_min had hbd)).trans_le (min_le_left _ _)),
    hslope b hb m ((half_lt_self (lt_min had hbd)).trans_le (min_le_right _ _)), hw₀] with
    s has hbs hws v hv
  have hp := (hγ s).profile
  have hd : ∀ t ∈ D s, HasDerivAt (h s) (deriv (h s) t) t := fun t ht ↦
    hasDerivAt_deriv_of_mem (hγ s).isOpen hp.smooth ht
  have key : ∀ x ∈ D s, ∀ y ∈ D s, x ≤ y → (∀ t ∈ Icc x y, m ≤ deriv (h s) t) → y - x ≤ w / m :=
    fun x hx y hy hxy hxy' ↦ by
      have := (convex_Icc x y).mul_sub_le_image_sub_of_le_deriv
        (fun t ht ↦ (hd t ((hγ s).ordConnected.out hx hy ht)).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hd t ((hγ s).ordConnected.out hx hy
          (interior_subset ht))).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ hxy' t (interior_subset ht)) x (left_mem_Icc.2 hxy) y (right_mem_Icc.2 hxy) hxy
      rw [le_div_iff₀ hm]
      linarith [(hh s x hx).1, (hh s y hy).2]
  have hw1 : 0 ≤ w / m := by
    have := (hh s₀ 0 (hγ s₀).zero_mem)
    exact div_nonneg (by linarith [this.1, this.2]) hm.le
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · by_contra hlt
    have hva : v ≤ a := by linarith [neg_abs_le a, abs_nonneg b]
    have := key v hv a has.1 hva fun t ht ↦ has.2.le.trans
      ((hp.strictAntiOn_deriv (hγ s).isOpen (hγ s).ordConnected).antitoneOn
        ⟨(hγ s).ordConnected.out hv has.1 ht, ht.2.trans ha0.le⟩ ⟨has.1, ha0.le⟩ ht.2)
    linarith [neg_abs_le a, abs_nonneg b]
  · by_contra hlt
    have hbv : b ≤ v := by linarith [le_abs_self b, abs_nonneg a]
    have := key b hbs.1 v hv hbv fun t ht ↦ hbs.2.le.trans
      ((hp.strictMonoOn_deriv (hγ s).isOpen (hγ s).ordConnected).monotoneOn
        ⟨hbs.1, hb0.le⟩ ⟨(hγ s).ordConnected.out hbs.1 hv ht, hb0.le.trans ht.1⟩ ht.1)
    linarith [le_abs_self b, abs_nonneg a]

/-- The centres lie in one cell. -/
private theorem cell_const (s s' : ExtSimplex l) : c s = c s' := by
  have := ExtSimplex.preconnectedSpace l
  refine ((IsLocallyConstant.iff_eventually_eq c).2 fun s₀ ↦ ?_).apply_eq_of_preconnectedSpace s s'
  obtain ⟨Ψ, O, hO, h0, hΨ, hΨe⟩ := isSmoothAt_zero hγ hS hw s₀
  have hgap : ∀ t i, γ t 0 i ∈
      Ioo ((σ.I i).b (c t i).castSucc t) ((σ.I i).a (c t i).succ t) := fun t i ↦ by
    induction i using Fin.lastCases with
    | last =>
      exact ⟨(hγ t).profile.above 0 (hγ t).zero_mem le_rfl,
        (hγ t).profile.below 0 (hγ t).zero_mem le_rfl⟩
    | cast i => exact (hγ t).cell 0 (hγ t).zero_mem i
  have hc : Continuous fun t : ExtSimplex l ↦ ((0 : ℝ), t.1) :=
    continuous_const.prodMk continuous_subtype_val
  have hev : ∀ i, ∀ᶠ t in 𝓝 s₀, γ t 0 i ∈
      Ioo ((σ.I i).b (c s₀ i).castSucc t) ((σ.I i).a (c s₀ i).succ t) := fun i ↦ by
    have hcont : ContinuousAt (fun t : ExtSimplex l ↦ Ψ (0, t.1) i) s₀ :=
      ContinuousAt.comp (f := fun t : ExtSimplex l ↦ ((0 : ℝ), t.1)) (x := s₀)
        ((continuous_apply i).continuousAt.comp (hΨ.continuousOn.continuousAt (hO.mem_nhds h0)))
        hc.continuousAt
    have h₁ := hgap s₀ i
    rw [(hΨe 0 s₀ h0).2] at h₁
    filter_upwards [((σ.I i).continuous_b _).continuousAt.eventually_lt hcont h₁.1,
      hcont.eventually_lt ((σ.I i).continuous_a _).continuousAt h₁.2,
      hc.continuousAt.eventually (hO.mem_nhds h0)] with t h₂ h₃ ht
    rw [(hΨe 0 t ht).2]
    exact ⟨h₂, h₃⟩
  filter_upwards [eventually_all.2 hev] with t ht
  exact funext fun i ↦ Fin.castSucc_injective _ (le_antisymm
    ((side_of_mem_gap (ht i) _).1 ((side_of_mem_gap (hgap t i) _).2 le_rfl))
    ((side_of_mem_gap (hgap t i) _).1 ((side_of_mem_gap (ht i) _).2 le_rfl)))

omit hγ hS hw

/-- **A family of pair members has the form of a pair.** -/
theorem exists_isFormOf_of_isPairMember (h : ∀ s, IsPairMember (fun i j ↦ (σ.I i).a j s)
    (fun i j ↦ (σ.I i).b j s) (memberSet σ s) (memberMark σ s)) :
    ∃ c, ∃ A : PairArc k l, A.IsFormOf σ c := by
  choose c D γ hγ hS hw using h
  set dom : Set (ℝ × (Fin (l + 1) → ℝ)) := {q | q.1 ∈ D (proj q.2)}
  set path : ℝ × (Fin (l + 1) → ℝ) → Fin (k + 1) → ℝ := fun q ↦ γ (proj q.2) q.1
  set F : ℝ × (Fin (l + 1) → ℝ) → ℝ × (Fin (l + 1) → ℝ) := fun q ↦ (q.1, (proj q.2).1)
  have hF : ContDiff ℝ ∞ F := contDiff_fst.prodMk (contDiff_proj.comp contDiff_snd)
  have hloc : ∀ q ∈ dom, ∃ U, IsOpen U ∧ q ∈ U ∧ U ⊆ dom ∧ ContDiffOn ℝ ∞ path U := by
    intro q hq
    obtain ⟨Ψ, O, hO, hqO, hΨ, hΨe⟩ := isSmoothAt hγ hS hw hq
    refine ⟨F ⁻¹' O, hO.preimage hF.continuous, hqO, fun z hz ↦ (hΨe _ _ hz).1, ?_⟩
    exact (hΨ.comp hF.contDiffOn fun z hz ↦ hz).congr fun z hz ↦ (hΨe _ _ hz).2
  have htimes : ∀ s : ExtSimplex l, {v | (v, s.1) ∈ dom} = D s := fun s ↦ by
    simp [dom, proj_val]
  have hpath : ∀ s : ExtSimplex l, (fun v ↦ path (v, s.1)) = γ s := fun s ↦ by
    simp [path, proj_val]
  let A : PairArc k l :=
    { domain := dom
      path := path
      isOpen_domain := isOpen_iff_forall_mem_open.2 fun q hq ↦ by
        obtain ⟨U, hU, hqU, hUd, -⟩ := hloc q hq
        exact ⟨U, hUd, hU, hqU⟩
      zero_mem := fun s ↦ (htimes s).symm.subset (hγ s).zero_mem
      ordConnected := fun s ↦ htimes s ▸ (hγ s).ordConnected
      bounded := fun s₀ ↦ (eventually_bounded hγ hS hw s₀).imp fun _ h ↦
        h.mono fun s hs v hv ↦ hs v ((htimes s).subset hv)
      smooth := fun q hq ↦ by
        obtain ⟨U, hU, hqU, -, hUs⟩ := hloc q hq
        exact (hUs.contDiffAt (hU.mem_nhds hqU)).contDiffWithinAt
      speed := fun s v hv ↦ by
        simp only [path, proj_val]
        exact ((hγ s).speed v ((htimes s).subset hv)).trans
          ((hγ s).speed 0 (hγ s).zero_mem).symm
      forward := fun s ↦ (hγ s).forward.imp fun ξ hξ v hv ↦ by
        simp only [path, proj_val]
        exact hξ v ((htimes s).subset hv) }
  have hcell := fun s ↦ cell_const hγ hS hw (ExtSimplex.vertex 0) s
  refine ⟨c (ExtSimplex.vertex 0), A, ⟨fun x ↦ ?_, fun s v hv i ↦ ?_, fun s ↦ ?_,
    fun s v hv hm ↦ ?_⟩⟩
  · have hx : x = ((0 : Fin 0 → ℝ), x.2.1, x.2.2) := Prod.ext (Subsingleton.elim _ _) rfl
    refine ⟨fun hm ↦ ⟨σ.subset_box x hm, ?_⟩, fun ⟨_, v, hv, e⟩ ↦ ?_⟩
    · obtain ⟨v, hv, e⟩ := (hS x.2.2).symm.subset (show x.2.1 ∈ memberSet σ x.2.2 from hx ▸ hm)
      exact ⟨v, (htimes _).symm.subset hv, (congrFun (hpath _) v).trans e⟩
    · rw [hx, ← e, show A.path (v, x.2.2.1) = γ x.2.2 v from congrFun (hpath _) v]
      exact (hS x.2.2).subset (mem_image_of_mem (γ x.2.2) ((htimes _).subset hv))
  · rw [hcell s, show A.path (v, s.1) = γ s v from congrFun (hpath s) v]
    exact (hγ s).cell v ((htimes s).subset hv) i
  · rw [hcell s, show A.times s = D s from htimes s, show A.height s = fun v ↦ γ s v (Fin.last k)
      from funext fun v ↦ congrFun (congrFun (hpath s) v) _]
    exact (hγ s).profile
  · have e := congrFun (hpath s) v
    have h := hw s v ((htimes s).subset hv)
    rw [show A.velocity s v = deriv (γ s) v from congrArg (fun f ↦ deriv f v) (hpath s)]
    rw [← e, show path (v, s.1) = A.path (v, s.1) from rfl, memberMark_of_mem hm] at h
    exact h

end TangleGeneral.Generation

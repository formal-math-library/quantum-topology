import Canon.CobordismGeneral.Generation.Proofs.Classes.Disjoint
import Canon.TangleGeneral.Higher.Proofs.Models
import Canon.TangleGeneral.Higher.Proofs.StepLocal.NewPoints

/-!
# The points of a member with data outside a step are finitely many

A critical point whose Hessian has no kernel vector with vanishing cubic term has no other
critical point near it: a limit direction of critical points is such a vector.  The data allowed
in the filtration are such, so the points of a member which are outside an earlier step are
isolated.  They avoid the intervals, as they are horizontal, so they form a compact discrete set.

## Main results

* `TangleGeneral.Higher.eventually_fderiv_ne_zero`: **isolation of Morse points and births.**
* `TangleGeneral.Higher.finite_setOf_isNewPointIn`: **finitely many new points.**
-/

open Set Filter Canon.Bordism HigherBord CobordismGeneral
open TangleGeneral.Generation (IsHorizontalIn)
open TangleGeneral.Continuous
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

section Isolation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The expansion to second order at a critical zero. -/
theorem isLittleO_sub_half_quadratic {g : E → ℝ} (hg : ContDiffAt ℝ 2 g 0) (h₀ : g 0 = 0)
    (h₁ : fderiv ℝ g 0 = 0) :
    (fun y ↦ g y - (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ g) 0 y y) =o[𝓝 0] fun y : E ↦ ‖y‖ ^ 2 := by
  set Q := fderiv ℝ (fderiv ℝ g) 0
  have hQ : ∀ a b, Q a b = Q b a := hg.isSymmSndFDerivAt (by simp)
  have hd := ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hev : ∀ᶠ y in 𝓝 (0 : E), DifferentiableAt ℝ g y :=
    (hg.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  refine Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_
  have hb : ∀ᶠ y in 𝓝 (0 : E), ‖fderiv ℝ g y - Q y‖ ≤ ε * ‖y‖ := by
    simpa [h₁] using hd.isLittleO.def hε
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (hev.and hb)
  refine Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun {y} hy ↦ ?_⟩
  have hin : ∀ {z}, z ∈ Metric.closedBall (0 : E) ‖y‖ → dist z 0 < δ := fun {z} hz ↦ by
    rw [dist_zero_right] at hy ⊢
    exact (mem_closedBall_zero_iff.1 hz).trans_lt hy
  let r : E → ℝ := fun z ↦ g z - (1 / 2 : ℝ) * Q z z
  have hr : ∀ z ∈ Metric.closedBall (0 : E) ‖y‖,
      HasFDerivWithinAt r (fderiv ℝ g z - Q z) (Metric.closedBall 0 ‖y‖) z := fun z hz ↦ by
    have hq : HasFDerivAt (fun z ↦ Q z z) ((2 : ℝ) • Q z) z := by
      refine (Q.hasFDerivAt_of_bilinear (hasFDerivAt_id z) (hasFDerivAt_id z)).congr_fderiv ?_
      ext w
      simp [hQ w z, two_mul]
    refine (((h (hin hz)).1.hasFDerivAt.sub (hq.const_mul (1 / 2 : ℝ))).congr_fderiv
      ?_).hasFDerivWithinAt
    rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  have hmv := (convex_closedBall (0 : E) ‖y‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (C := ε * ‖y‖) hr (fun z hz ↦ (h (hin hz)).2.trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz) hε.le))
    (Metric.mem_closedBall_self (norm_nonneg y)) (mem_closedBall_zero_iff.2 le_rfl)
  simpa [r, h₀, pow_two, mul_assoc] using hmv

variable [FiniteDimensional ℝ E]

/-- **Isolation.** Near a critical point at which no kernel vector of the Hessian has vanishing
third derivative there is no other critical point. -/
theorem eventually_fderiv_ne_zero {f : E → ℝ} (hf : ContDiffAt ℝ 3 f 0) (h₁ : fderiv ℝ f 0 = 0)
    (hker : ∀ u, fderiv ℝ (fderiv ℝ f) 0 u = 0 → u ≠ 0 →
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) 0 u u u ≠ 0) :
    ∀ᶠ y in 𝓝[≠] (0 : E), fderiv ℝ f y ≠ 0 := by
  by_contra hfr
  simp only [ne_eq, not_eventually, not_not] at hfr
  let l : Filter E := 𝓝[≠] 0 ⊓ 𝓟 {y | fderiv ℝ f y = 0}
  have : l.NeBot := frequently_mem_iff_neBot.1 hfr
  have hl₀ : l ≤ 𝓝 (0 : E) := inf_le_left.trans nhdsWithin_le_nhds
  have hne : ∀ᶠ y in l, y ≠ 0 :=
    (eventually_mem_nhdsWithin (s := {(0 : E)}ᶜ)).filter_mono inf_le_left
  have hcrit : ∀ᶠ y in l, fderiv ℝ f y = 0 :=
    (eventually_principal.2 fun _ h ↦ h).filter_mono inf_le_right
  let d : E → E := fun y ↦ ‖y‖⁻¹ • y
  obtain ⟨d₀, hd₀, hcl⟩ := (isCompact_sphere (0 : E) 1) (f := map d l)
    (le_principal_iff.2 (hne.mono fun y hy ↦ by
      simp [d, norm_smul, hy]))
  have hd₀ne : d₀ ≠ 0 := fun h ↦ by simp [h] at hd₀
  have limit : ∀ (Φ : E → ℝ), Continuous Φ →
      Tendsto (fun y ↦ Φ (d y)) l (𝓝 0) → Φ d₀ = 0 := fun Φ hΦ hlim ↦
    eq_of_nhds_neBot ((hcl.map hΦ.continuousAt (Filter.map_mono le_rfl :
      Tendsto Φ (map d l) (map Φ (map d l)))).mono hlim)
  -- the kernel
  set H := fderiv ℝ (fderiv ℝ f) 0
  have hf' : ContDiffAt ℝ 2 (fderiv ℝ f) 0 := hf.fderiv_right (by norm_num)
  have hHd : H d₀ = 0 := by
    refine norm_eq_zero.1 (limit (fun u ↦ ‖H u‖) H.continuous.norm ?_)
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    have hb := ((hf'.differentiableAt (by simp)).hasFDerivAt.isLittleO.def
      (half_pos hε)).filter_mono hl₀
    filter_upwards [hb, hne, hcrit] with y hy hy0 hyc
    rw [h₁, hyc, sub_zero, sub_zero, zero_sub, norm_neg] at hy
    rw [dist_zero_right, norm_norm, map_smul, norm_smul, norm_inv, norm_norm,
      inv_mul_lt_iff₀ (norm_pos_iff.2 hy0)]
    exact hy.trans_lt (by nlinarith [norm_pos_iff.2 hy0])
  -- the cubic term
  refine hker d₀ hHd hd₀ne ?_
  let g : E → ℝ := fun y ↦ fderiv ℝ f y d₀
  let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ d₀
  have hg : ContDiffAt ℝ 2 g 0 := ev.contDiff.contDiffAt.comp 0 hf'
  have hev : ∀ᶠ z in 𝓝 (0 : E), fderiv ℝ g z = ev.comp (fderiv ℝ (fderiv ℝ f) z) :=
    (hf'.eventually (by simp)).mono fun z hz ↦
      (ev.hasFDerivAt.comp z (hz.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hg₁ : fderiv ℝ g 0 = 0 := by
    rw [hev.self_of_nhds]
    refine ContinuousLinearMap.ext fun w ↦ ?_
    show H w d₀ = 0
    rw [(hf.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).isSymmSndFDerivAt (by simp) w d₀]
    exact DFunLike.congr_fun hHd w
  have hQ : fderiv ℝ (fderiv ℝ g) 0 d₀ d₀ = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) 0 d₀ d₀ d₀ := by
    rw [Filter.EventuallyEq.fderiv_eq hev, fderiv_clm_comp (differentiableAt_const _)
      ((hf'.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))]
    simp [ev]
  rw [← hQ]
  set Q := fderiv ℝ (fderiv ℝ g) 0
  refine limit (fun u ↦ Q u u) (Q.continuous.clm_apply continuous_id) ?_
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hb := ((isLittleO_sub_half_quadratic hg (by simp [g, h₁]) hg₁).def
    (show 0 < ε / 4 by positivity)).filter_mono hl₀
  filter_upwards [hb, hne, hcrit] with y hy hy0 hyc
  have hpos := norm_pos_iff.2 hy0
  rw [show g y = 0 by simp [g, hyc], zero_sub, norm_neg, norm_mul, norm_pow, norm_norm] at hy
  rw [dist_zero_right]
  simp only [d, map_smul, smul_apply, smul_eq_mul, norm_mul, norm_inv, norm_norm]
  rw [← mul_assoc, ← mul_inv, inv_mul_lt_iff₀ (by positivity)]
  norm_num at hy
  change 1 / 2 * |Q y y| ≤ ε / 4 * ‖y‖ ^ 2 at hy
  rw [Real.norm_eq_abs]
  nlinarith [mul_pos (pow_pos hpos 2) hε]

end Isolation

variable {k n : ℕ}

/-- Allowed data of charts have no kernel vector of the Hessian with vanishing cubic term. -/
theorem cubic_ne_zero_of_isAllowed {z : CriticalJet (n + 1)} {m : ℕ}
    (h : (ofJet z).IsAllowed m) {u : Fin (n + 1) → ℝ} (hu : z.1 u = 0) (hu0 : u ≠ 0) :
    z.2.1 u u u ≠ 0 := by
  have hP : ∀ {i P}, (ofJet z).IsSplitting i P → P u = 0 := fun {i P} hS ↦ by
    by_contra hne
    have h₁ := hS.neg u hne
    have h₂ : z.1 (u - P u) (P u) = 0 := (hS.orth u u).2
    have h₃ : z.1 u (P u) = 0 := DFunLike.congr_fun hu _
    rw [map_sub, sub_apply, h₃, zero_sub, neg_eq_zero] at h₂
    change z.1 (P u) (P u) < 0 at h₁
    linarith
  rcases h with ⟨i, -, -, P, hS, hpos, -⟩ | ⟨i, -, -, P, v, w, hS, hPv, hv, hker, hpos, -, -, -, -,
    hsign⟩
  · exact absurd (show z.1 u u = 0 from DFunLike.congr_fun hu u) (hpos u (hP hS) hu0).ne'
  · have hvv : v ⬝ᵥ v ≠ 0 := fun h ↦ hv (dotProduct_self_eq_zero.1 h)
    set a := u ⬝ᵥ v / v ⬝ᵥ v with ha
    have hua : u = a • v := by
      rw [← sub_eq_zero]
      by_contra hne
      refine (hpos (u - a • v) (by rw [map_sub, map_smul, hP hS, hPv, smul_zero, sub_zero]) ?_
        hne).ne' ?_
      · rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, ha, div_mul_cancel₀ _ hvv, sub_self]
      · have hv' : z.1 v = 0 := ContinuousLinearMap.ext hker
        show z.1 (u - a • v) (u - a • v) = 0
        rw [map_sub z.1, map_smul, hu, hv', smul_zero, sub_zero]
        rfl
    have ha0 : a ≠ 0 := fun h ↦ hu0 (by rw [hua, h, zero_smul])
    have hc : z.2.1 v v v ≠ 0 := fun h ↦ by
      change 0 < (w ⬝ᵥ v) * z.2.1 v v v at hsign
      rw [h, mul_zero] at hsign
      exact lt_irrefl _ hsign
    rw [hua]
    simp [ha0, hc]

variable {K : Fin (k + (n + 1)) → ℕ}

/-- A point of a member outside a class, with data in some step of the filtration, is horizontal
and has no other horizontal point near it. -/
theorem isHorizontalIn_and_eventually_eq_of_not_hasFrameData {P : Type} [TopologicalSpace P]
    {v : P → FamilyMember (k + (n + 1)) 1 K} (hv : IsMemberFamily (n + 1) v)
    (h0 : ∀ s, ∀ e ∈ (v s).part 0, e.1 = 0) {x : P} {e : Canon.Bordism.Ambient (k + (n + 1))}
    (he : e ∈ (v x).part 0) {Q : CriticalData (n + 1) → Prop} {i : ℕ} {w : Mark k n}
    (hd : HasFrameData (CriticalData.IsInFiltration i) ((v x).part 0) e w)
    (hnew : ¬ HasFrameData Q ((v x).part 0) e w) :
    IsHorizontalIn (k := k + n) (v x) e ∧
      ∀ᶠ y in 𝓝 e, IsHorizontalIn (k := k + n) (v x) y → y = e := by
  simp only [HasFrameData, FramedFunctions.HasDataAt, not_forall] at hnew
  obtain ⟨f, hf, c₀, hc, hcrit, -⟩ := hnew
  obtain ⟨j, -, hall⟩ := hd f hf c₀ hc hcrit
  rw [criticalData_eq_ofJet hc.contDiffAt_snd] at hall
  obtain ⟨c, hcs, hce, hci, hcm, hfun⟩ := exists_timesParam (h0 x) hf hc
  set t : (Fin (n + 1) → ℝ) → ℝ := fun ξ ↦ c ξ (Fin.last (k + n)) with ht
  have htc : t = fun ξ ↦ (c₀ ξ).2 (Fin.last n) := hfun (Fin.last n)
  have ht₁ : fderiv ℝ t 0 = 0 := htc ▸ hcrit
  have hhor : IsHorizontalIn (k := k + n) (v x) e :=
    (isHorizontalIn_iff_fderiv (k := k + n) hv h0 he hcs hce hci hcm).2 ht₁
  refine ⟨hhor, ?_⟩
  have hiso : ∀ᶠ ξ in 𝓝 (0 : Fin (n + 1) → ℝ), fderiv ℝ t ξ = 0 → ξ = 0 := by
    have h := eventually_fderiv_ne_zero (f := t) (htc ▸ contDiffAt_lastTime hc.contDiffAt_snd)
      ht₁ fun u hu hu0 ↦ by
        rw [htc] at hu ⊢
        exact cubic_ne_zero_of_isAllowed hall hu hu0
    rw [eventually_nhdsWithin_iff] at h
    exact h.mono fun ξ hξ hz ↦ by_contra fun hne ↦ hξ hne hz
  -- the parametrisation covers a neighbourhood in the member
  obtain ⟨O, W, ρ, g, hO, hW, heW, hg, -, huniq⟩ := exists_memberGraph (k := k + n) hv h0 he
  obtain ⟨hO₀, hge, -⟩ := huniq e x heW he
  have he0 : ((0 : ℕ → ℝ), e.2) = e := Prod.ext (h0 x e he).symm rfl
  let ψ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun ξ ↦ ρ ((0 : ℕ → ℝ), c ξ)
  have hψ : ContDiffAt ℝ ∞ ψ 0 :=
    (ρ.comp (ContinuousLinearMap.inr ℝ _ _)).contDiff.contDiffAt.comp 0 hcs
  have hψ₀ : ψ 0 = ρ e := by
    show ρ _ = _
    rw [hce, he0]
  have hin : ∀ᶠ ξ in 𝓝 (0 : Fin (n + 1) → ℝ),
      (((0 : ℕ → ℝ), c ξ) : Canon.Bordism.Ambient (k + (n + 1))) ∈ {y | (y, x) ∈ W} ∩
        (v x).part 0 := by
    refine Eventually.and ?_ hcm
    refine ((continuousAt_const.prodMk hcs.continuousAt).prodMk
      continuousAt_const).eventually (hW.mem_nhds ?_)
    show ((((0 : ℕ → ℝ), c 0) : Canon.Bordism.Ambient (k + (n + 1))), x) ∈ W
    rwa [hce, he0]
  have hfac : c =ᶠ[𝓝 0] (fun a ↦ g (a, x)) ∘ ψ :=
    hin.mono fun ξ hξ ↦ (huniq _ x hξ.1 hξ.2).2.1.symm
  have hsurj : (fderiv ℝ ψ 0).toLinearMap.range = ⊤ := by
    have hgd : DifferentiableAt ℝ (fun a ↦ g (a, x)) (ψ 0) := by
      rw [hψ₀]
      exact (hg.1 _ hO₀).differentiableAt (by simp)
    have hd : fderiv ℝ c 0 = (fderiv ℝ (fun a ↦ g (a, x)) (ψ 0)).comp (fderiv ℝ ψ 0) := by
      rw [hfac.fderiv_eq, fderiv_comp 0 hgd (hψ.differentiableAt (by simp))]
    refine LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 fun a b hab ↦ hci ?_)
    rw [hd]
    exact congrArg (fderiv ℝ (fun a ↦ g (a, x)) (ψ 0)) hab
  have hmap := (hψ.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj hsurj
  rw [hψ₀] at hmap
  have hgood : ∀ᶠ ξ in 𝓝 (0 : Fin (n + 1) → ℝ), (fderiv ℝ t ξ = 0 → ξ = 0) ∧
      c =ᶠ[𝓝 ξ] (fun a ↦ g (a, x)) ∘ ψ ∧ ContDiffAt ℝ 1 ψ ξ :=
    hiso.and ((eventually_eventually_nhds.2 hfac).and
      ((hψ.of_le (WithTop.coe_le_coe.2 le_top)).eventually (by simp)))
  have himage : ψ '' {ξ | (fderiv ℝ t ξ = 0 → ξ = 0) ∧ c =ᶠ[𝓝 ξ] (fun a ↦ g (a, x)) ∘ ψ ∧
      ContDiffAt ℝ 1 ψ ξ} ∈ 𝓝 (ρ e) := hmap ▸ image_mem_map hgood
  filter_upwards [ρ.continuous.continuousAt.eventually himage,
    (continuous_id.prodMk continuous_const).continuousAt.eventually (hW.mem_nhds heW)]
    with y ⟨ξ, ⟨hξ, hξe, hξd⟩, hξy⟩ hyW hy
  obtain ⟨hyO, hgy, hyh⟩ := huniq y x hyW hy.1
  have hgd : DifferentiableAt ℝ (fun a ↦ g (a, x) (Fin.last (k + n))) (ψ ξ) := by
    rw [hξy]
    exact differentiableAt_pi.1 ((hg.1 _ hyO).differentiableAt (by simp)) _
  have hzero : fderiv ℝ t ξ = 0 := by
    have he' : t =ᶠ[𝓝 ξ] (fun a ↦ g (a, x) (Fin.last (k + n))) ∘ ψ :=
      hξe.fun_comp fun y : Fin (k + n + 1) → ℝ ↦ y (Fin.last (k + n))
    rw [he'.fderiv_eq, fderiv_comp ξ hgd (hξd.differentiableAt (by simp)), hξy,
      show fderiv ℝ (fun a ↦ g (a, x) (Fin.last (k + n))) (ρ y) = 0 from hyh.1 hy]
    exact ContinuousLinearMap.zero_comp _
  obtain rfl := hξ hzero
  rw [hψ₀] at hξy
  exact Prod.ext ((h0 x y hy.1).trans (h0 x e he).symm)
    (hgy.symm.trans ((congrArg (fun a ↦ g (a, x)) hξy.symm).trans hge))

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {G : MarkCondition k (n + 1) (Mark k n)}

/-- **Finitely many new points.** A member of a class within some step of the filtration has
finitely many points with data outside a step. -/
theorem finite_setOf_isNewPointIn {i : ℕ}
    (hG : ∀ {U : Set (Canon.Bordism.Ambient (k + (n + 1)))} {e w},
      G.Good U e w → (filtrationCondition k n i).Good U e w)
    {P : Type} [TopologicalSpace P] {v : P → TangMember (markProj π (Mark k n)) K}
    (hv : IsMarkedFamily G v) (j : ℕ) (s : P) :
    {e | IsNewPointIn (filtrationCondition k n j) (v s) e}.Finite := by
  set N := {e | IsNewPointIn (filtrationCondition k n j) (v s) e}
  have hopen := isOpenCondition_filtrationCondition k n j
  have hv' : IsMemberFamily (n + 1) fun s ↦ (v s).base := hv.isTangFamily.isMemberFamily
  have h0 : ∀ s, ∀ e ∈ (v s).base.part 0, e.1 = 0 := fun s e he ↦
    hv.isTangFamily.fst_eq_zero s e (mem_iUnion.2 ⟨0, he⟩)
  have hpart : ∀ s, (v s).base.union = (v s).base.part 0 := fun s ↦
    iUnion_eq_const fun β : Fin 1 ↦ by rw [Subsingleton.elim β 0]
  have key : ∀ e ∈ N, e ∈ (v s).base.part 0 ∧
      IsHorizontalIn (k := k + n) (v s).base e ∧
        ∀ᶠ y in 𝓝 e, IsHorizontalIn (k := k + n) (v s).base y → y = e := fun e ⟨z, hz, hbad⟩ ↦ by
    have he : e ∈ (v s).base.part 0 := hpart s ▸ hv.isTangFamily.mem_union hz
    have hd := hG (hv.good s e z hz)
    rw [hpart] at hd hbad
    exact ⟨he, isHorizontalIn_and_eventually_eq_of_not_hasFrameData hv' h0 he hd hbad⟩
  obtain ⟨F, hF⟩ := hv'
  obtain ⟨M, hM⟩ := F.isFamily 0
  have hbase : (v s).base = F.member s := (congrFun hF s).symm
  have hmemF : ∀ {e}, e ∈ (v s).base.part 0 ↔ (e, s) ∈ F.part 0 := fun {e} ↦ by
    rw [hbase]; exact Iff.rfl
  -- the box without the outer intervals
  let C : Set (Fin (k + (n + 1)) → ℝ) :=
    Set.univ.pi fun a ↦ Icc (F.grid.hi a 0 s) (F.grid.lo a (Fin.last _) s)
  let ι : (Fin (k + (n + 1)) → ℝ) → Canon.Bordism.Ambient (k + (n + 1)) := fun y ↦ (0, y)
  have hι : Continuous ι := continuous_const.prodMk continuous_id
  have hNC : N ⊆ ι '' C := fun e he ↦ by
    obtain ⟨hm, ⟨-, hns⟩, -⟩ := key e he
    refine ⟨e.2, fun a _ ↦ ?_, Prod.ext (h0 s e hm).symm rfl⟩
    have hbox := hM.mem_box _ (hmemF.1 hm) a
    have hno : ∀ b, e.2 a ∉ Icc (F.grid.lo a b s) (F.grid.hi a b s) := fun b hb ↦ hns <| by
      intro u
      obtain ⟨w, hw, hwu⟩ := hM.submersive _ (hmemF.1 hm) a b hb u
      refine ⟨w, ?_, fun b' hb' ↦ hwu b' ((Fin.le_last a).trans hb')⟩
      rw [hbase]
      exact hw
    constructor
    · exact le_of_lt (lt_of_not_ge fun h ↦ hno 0 ⟨hbox.1.le, h⟩)
    · exact le_of_lt (lt_of_not_ge fun h ↦ hno _ ⟨h, hbox.2.le⟩)
  have hclosed : IsClosed N := isClosed_of_closure_subset fun e he ↦ by
    have hC : IsClosed (ι '' C) :=
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image hι).isClosed
    obtain ⟨y, hy, rfl⟩ := closure_minimal hNC hC he
    have hm : ι y ∈ (v s).base.part 0 := hmemF.2 <| hM.isClosed _
      (map_mem_closure (f := fun e' ↦ (e', s)) (continuous_id.prodMk continuous_const) he
        fun e' he' ↦ hmemF.1 (key e' he').1) fun a ↦
      ⟨(F.grid.lo_lt_hi a 0 s).trans_le (hy a trivial).1,
        (hy a trivial).2.trans_lt (F.grid.lo_lt_hi a (Fin.last _) s)⟩
    by_contra hnot
    have hno := eventually_not_isNewPointIn hopen hv.isTangFamily (x := s)
      (hpart s ▸ hm) hnot
    have hno' : ∀ᶠ e' in 𝓝 (ι y), e' ∈ (v s).base.union →
        ¬ IsNewPointIn (filtrationCondition k n j) (v s) e' :=
      ((continuous_id.prodMk continuous_const).tendsto (ι y)).eventually hno
    obtain ⟨e', he', hnew⟩ := ((mem_closure_iff_frequently.1 he).and_eventually hno').exists
    exact hnew (hpart s ▸ (key e' he').1) he'
  have hcpt : IsCompact N :=
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image hι).of_isClosed_subset hclosed hNC
  refine hcpt.finite (IsDiscrete.of_nhdsWithin fun e he ↦ le_pure_iff.2 ?_)
  exact mem_nhdsWithin_iff_eventually.2
    ((key e he).2.2.mono fun y hy hyN ↦ hy (key y hyN).2.1)

end TangleGeneral.Higher

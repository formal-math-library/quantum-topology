import Canon.TangleGeneral.Generation.Proofs.StepLocal.Centred
import Canon.TangleGeneral.Generation.Proofs.StepLocal.MemberFamily
import Canon.TangleGeneral.Generation.Proofs.StepLocal.MemberPoints
import Canon.TangleGeneral.Generation.Proofs.StepLocal.OverTimes
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# One arc through an extremum is one extremum of the height

In a family whose horizontal points are nondegenerate extrema of the height, and whose new points
are those of one sign, being old or having one arc through a new point in every member is the
same as having one extremum of that sign in every member.  An extremum of a member is least on
the whole member as the part below it is connected and the extremum is alone in it; conversely a
part of a member on which the height stays off the extremum would have a least point, which
would be horizontal.

## Main results

* `TangleGeneral.Generation.isHorizontal_of_isLocalMinOn`: least points nearby are horizontal.
* `TangleGeneral.Generation.hasPoints_or_hasCentre_iff`: the comparison for a sign.
* `TangleGeneral.Generation.mem_oneMinimum_iff`, `mem_oneMaximum_iff`: the classes of the two
  steps.
-/

open CategoryTheory Set Filter HigherBord HigherTangle
open TangleGeneral.Continuous (stableTuple)
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Generation

variable {k l : ℕ} {kk : Fin (k + 1) → ℕ} {σ : MarkedSimplex kk l} {s : ExtSimplex l}
  {y : Fin (k + 1) → ℝ} {c : ℝ → Fin (k + 1) → ℝ} {ε : ℝ}

/-- A parameter through a point of a member runs in the member. -/
theorem IsCurveAt.tendsto_memberSet (hc : IsCurveAt σ.M ((0 : Fin 0 → ℝ), y, s) c) :
    Tendsto c (𝓝 0) (𝓝[memberSet σ s] y) :=
  tendsto_nhdsWithin_iff.2
    ⟨by simpa [hc.apply_zero] using hc.contDiffAt.continuousAt.tendsto, hc.eventually_mem⟩

/-- **A point which is least nearby for the height, up to a sign, is horizontal.** -/
theorem isHorizontal_of_isLocalMinOn (hy : y ∈ memberSet σ s) (hε : ε ≠ 0)
    (h : IsLocalMinOn (fun z ↦ ε * z (Fin.last k)) (memberSet σ s) y) :
    IsHorizontal σ.M ((0 : Fin 0 → ℝ), y, s) := by
  by_contra hh
  obtain ⟨c, hc, hne⟩ := exists_isCurveAt_of_not_isHorizontal (σ := σ.toPBordSimplex) hy hh
  have h0 : IsLocalMin (fun t ↦ ε * c t (Fin.last k)) 0 := by
    filter_upwards [hc.tendsto_memberSet.eventually h] with t ht
    rwa [hc.apply_zero]
  have := h0.deriv_eq_zero
  rw [deriv_const_mul_field] at this
  exact hne ((mul_eq_zero.1 this).resolve_left hε)

/-- At a horizontal point with a second derivative of the height of one sign the height times the
sign is strictly least nearby in the member. -/
theorem eventually_lt_of_heightDeriv (hy : y ∈ memberSet σ s)
    (hh : IsHorizontal σ.M ((0 : Fin 0 → ℝ), y, s))
    (hc : IsCurveAt σ.M ((0 : Fin 0 → ℝ), y, s) c) (h : 0 < ε * heightDeriv c 2) :
    ∀ᶠ z in 𝓝[memberSet σ s] y, z ≠ y → ε * y (Fin.last k) < ε * z (Fin.last k) := by
  set f : ℝ → ℝ := fun t ↦ c t (Fin.last k) with hf
  have hmin : IsLocalMin (fun t ↦ ε * f t) 0 := by
    refine isLocalMin_of_deriv_deriv_pos ?_ ?_ ?_
    · rw [show deriv (fun t ↦ ε * f t) = fun t ↦ ε * deriv f t from
        funext fun t ↦ deriv_const_mul_field ε, deriv_const_mul_field]
      rwa [heightDeriv, iteratedDeriv_succ, iteratedDeriv_one] at h
    · rw [deriv_const_mul_field, hh.deriv_height hc, mul_zero]
    · exact continuousAt_const.mul (contDiffAt_pi.1 hc.contDiffAt _).continuousAt
  have hε : ε ≠ 0 := left_ne_zero_of_mul h.ne'
  have hcov := hc.eventually_exists (σ := σ.toPBordSimplex) hy (T :=
    {t | ε * f 0 ≤ ε * f t ∧ (t ≠ 0 → f t ≠ f 0)}) (hmin.and (eventually_nhdsWithin_iff.1
      (eventually_ne_of_iteratedDeriv (contDiffAt_pi.1 hc.contDiffAt _)
        (Or.inr (Or.inl (right_ne_zero_of_mul h.ne'))))))
  have hι : Continuous fun z : Fin (k + 1) → ℝ ↦
      (((0 : Fin 0 → ℝ), z, s) : Total 0 (k + 1) l) := by fun_prop
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((hι.tendsto y).eventually hcov),
    self_mem_nhdsWithin] with z hz hzM hzy
  obtain ⟨t, ⟨hle, hne⟩, hct⟩ := hz hzM rfl
  have h0 : t ≠ 0 := fun e ↦ hzy (hct.symm.trans (e ▸ hc.apply_zero))
  have hlt := lt_of_le_of_ne hle fun e ↦ hne h0 (mul_left_cancel₀ hε e).symm
  simpa [hf, hc.apply_zero, congrFun hct] using hlt

section Comparison

variable {P₀ : PointCondition k}
  (hd : ∀ x ∈ σ.M, IsHorizontal σ.M x → ∃ c, IsCurveAt σ.M x c ∧ heightDeriv c 2 ≠ 0)
  (hnew : ∀ x ∈ σ.M, IsHorizontal σ.M x →
    (IsNewPoint P₀ σ x ↔ ∃ c, IsCurveAt σ.M x c ∧ 0 < ε * heightDeriv c 2))

include hd hnew in
/-- The new points are the points which are least nearby for the signed height. -/
theorem isNewPoint_iff_isLocalMinOn (hε : ε ≠ 0) :
    IsNewPoint P₀ σ ((0 : Fin 0 → ℝ), y, s) ↔
      y ∈ memberSet σ s ∧ IsLocalMinOn (fun z ↦ ε * z (Fin.last k)) (memberSet σ s) y := by
  refine ⟨fun hn ↦ ?_, fun ⟨hy, h⟩ ↦ ?_⟩
  · have ⟨hx, hh, _⟩ := hn
    obtain ⟨c, hc, h2⟩ := (hnew _ hx hh).1 hn
    exact ⟨hx, (eventually_lt_of_heightDeriv hx hh hc h2).mono fun z hz ↦
      (eq_or_ne z y).elim (fun e ↦ (congrArg (fun z : Fin (k + 1) → ℝ ↦ ε * z (Fin.last k)) e).ge)
        fun e ↦ (hz e).le⟩
  · have hh := isHorizontal_of_isLocalMinOn hy hε h
    obtain ⟨c, hc, h2⟩ := hd _ hy hh
    refine (hnew _ hy hh).2 ⟨c, hc, lt_of_not_ge fun hle ↦ ?_⟩
    have hlt := eventually_lt_of_heightDeriv hy hh hc (ε := -ε)
      (by have := hle.lt_of_ne (mul_ne_zero hε h2); linarith)
    have hne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), c t ≠ c 0 :=
      (hc.contDiffAt.differentiableAt (by simp)).hasDerivAt.eventually_ne hc.deriv_ne_zero
    obtain ⟨t, ht, h₁, h₂⟩ := (hne.and ((hc.tendsto_memberSet.mono_left nhdsWithin_le_nhds
      ).eventually (hlt.and h))).exists
    have := h₁ fun e ↦ ht (e.trans hc.apply_zero.symm)
    linarith

include hd hnew in
/-- A member has one extremum of the sign exactly when a new point in it is its only horizontal
point and least for the signed height. -/
theorem hasOneExtremum_member_iff (hε : ε ≠ 0) :
    HasOneExtremum ε ((stableTuple σ.toPBordSimplex).toFamily.member s) ↔
      ∀ z, IsNewPoint P₀ σ ((0 : Fin 0 → ℝ), z, s) → ∀ y ∈ memberSet σ s,
        (IsHorizontal σ.M ((0 : Fin 0 → ℝ), y, s) → y = z) ∧
          ε * z (Fin.last k) ≤ ε * y (Fin.last k) := by
  refine ⟨fun h z hz y hy ↦ ?_, fun h e he e' he' ↦ ?_⟩
  · have hz' := (isNewPoint_iff_isLocalMinOn hd hnew hε).1 hz
    have h' := h ((0 : ℕ → ℝ), z) ((isExtremumIn_member_iff σ s).2
      ⟨rfl, hz'.1, isHorizontal_of_isLocalMinOn hz'.1 hε hz'.2, hz'.2⟩)
      ((0 : ℕ → ℝ), y) (mk_mem_part_member σ s hy)
    exact ⟨fun hh ↦ congrArg Prod.snd (h'.1 ((isHorizontalIn_member_iff σ s).2 ⟨rfl, hy, hh⟩)),
      h'.2⟩
  · obtain ⟨he0, hez, hhz, hmz⟩ := (isExtremumIn_member_iff σ s).1 he
    obtain ⟨he'0, hy⟩ := (mem_part_member_iff σ s).1 he'
    have h' := h e.2 ((isNewPoint_iff_isLocalMinOn hd hnew hε).2 ⟨hez, hmz⟩) e'.2 hy
    exact ⟨fun hh ↦ Prod.ext (he'0.trans he0.symm)
      (h'.1 ((isHorizontalIn_member_iff σ s).1 hh).2.2), h'.2⟩

include hnew in
/-- **A new point on one arc is least on its member.** -/
theorem IsArcMember.le_height (ha : IsArcMember P₀ σ) (hε : ε = 1 ∨ ε = -1)
    {z : Fin (k + 1) → ℝ} (hz : IsNewPoint P₀ σ ((0 : Fin 0 → ℝ), z, s))
    (hy : y ∈ memberSet σ s) : ε * z (Fin.last k) ≤ ε * y (Fin.last k) := by
  by_contra! hlt
  have ⟨hx, hh, _⟩ := hz
  obtain ⟨c, hc, h2⟩ := (hnew _ hx hh).1 hz
  obtain ⟨U, hU, hUo, hzU⟩ := eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (eventually_lt_of_heightDeriv hx hh hc h2))
  set J : Set ℝ := {t | ε * t ≤ ε * z (Fin.last k)}
  have hJ : J.OrdConnected := by
    refine ⟨fun a ha b hb t ht ↦ ?_⟩
    rcases hε with rfl | rfl <;> simp only [J, mem_ofPred_eq] at * <;> linarith [ht.1, ht.2]
  obtain ⟨p, ⟨hpM, hpJ⟩, hpU, hpne⟩ := ha.isPreconnected s J hJ ⟨z, hz, le_refl (ε * _)⟩ U {z}ᶜ
    hUo isClosed_singleton.isOpen_compl
    (fun p _ ↦ (eq_or_ne p z).imp (fun e ↦ by subst e; exact hzU) fun e ↦ e)
    ⟨z, ⟨hx, le_refl (ε * _)⟩, hzU⟩ ⟨y, ⟨hy, hlt.le⟩, fun e ↦ hlt.ne (by rw [show y = z from e])⟩
  exact (hU p hpU hpM hpne).not_ge hpJ

/-- The points of a member at heights between those of two of its points form a compact set. -/
theorem isCompact_memberSet_inter_height {y' : Fin (k + 1) → ℝ} (hy : y ∈ memberSet σ s)
    (hy' : y' ∈ memberSet σ s) :
    IsCompact {p ∈ memberSet σ s | p (Fin.last k) ∈ uIcc (y (Fin.last k)) (y' (Fin.last k))} := by
  let C : Set ((Fin 1 → ℝ) × ExtSimplex l) :=
    (fun t : ℝ ↦ ((fun _ : Fin 1 ↦ t), s)) '' uIcc (y (Fin.last k)) (y' (Fin.last k))
  have hC : IsCompact C := isCompact_uIcc.image (by fun_prop)
  have hj : ∀ j : Fin 1, Fin.natAdd k j = Fin.last k := fun j ↦ by
    rw [Subsingleton.elim j 0]; rfl
  have hsub : C ⊆ timeBox (e := k) (n := 1) σ.I := by
    rintro _ ⟨t, ht, rfl⟩ j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    change t ∈ Ioo ((σ.I (Fin.last k)).a 0 s) ((σ.I (Fin.last k)).b (Fin.last _) s)
    refine ordConnected_Ioo.uIcc_subset ?_ ?_ ht
    · exact σ.subset_box _ hy (Fin.last k)
    · exact σ.subset_box _ hy' (Fin.last k)
  convert (isCompact_over σ.toTangSimplex hC hsub).image
    (f := fun x : Total 0 (k + 1) l ↦ x.2.1) (by fun_prop) using 1
  ext p
  refine ⟨fun ⟨hp, hpt⟩ ↦ ⟨((0 : Fin 0 → ℝ), p, s),
    ⟨hp, p (Fin.last k), hpt, Prod.ext (funext fun j ↦ ?_) rfl⟩, rfl⟩, ?_⟩
  · exact congrArg p (hj j).symm
  · rintro ⟨⟨x₀, x₁, x₂⟩, ⟨hx, t, ht, e⟩, rfl⟩
    obtain rfl : x₀ = 0 := Subsingleton.elim _ _
    obtain rfl : s = x₂ := congrArg Prod.snd e
    refine ⟨hx, ?_⟩
    have e' : x₁ (Fin.last k) = t := by
      rw [← hj 0]
      exact (congrFun (congrArg Prod.fst e) 0).symm
    change x₁ (Fin.last k) ∈ _
    rwa [e']

/-- **A least point which is the only horizontal one has the member connected around it.** -/
theorem isPreconnected_of_isMinOn {z : Fin (k + 1) → ℝ} (hε : ε = 1 ∨ ε = -1)
    (hz : z ∈ memberSet σ s)
    (h : ∀ p ∈ memberSet σ s, (IsHorizontal σ.M ((0 : Fin 0 → ℝ), p, s) → p = z) ∧
      ε * z (Fin.last k) ≤ ε * p (Fin.last k))
    {J : Set ℝ} (hJ : J.OrdConnected) (hzJ : z (Fin.last k) ∈ J) :
    _root_.IsPreconnected {p ∈ memberSet σ s | p (Fin.last k) ∈ J} := by
  set T := {p ∈ memberSet σ s | p (Fin.last k) ∈ J}
  have key : ∀ u v : Set (Fin (k + 1) → ℝ), IsClosed u → IsClosed v → T ⊆ u ∪ v →
      ∀ e ∈ T, e ∈ v → z ∈ u → ¬ Disjoint (T ∩ u) v := by
    intro u v hu hv hcov e he hev hzu hdis
    let B := {p ∈ memberSet σ s | p (Fin.last k) ∈ uIcc (z (Fin.last k)) (e (Fin.last k))} ∩ v
    have hBT : ∀ p ∈ B, p ∈ T := fun p hp ↦ ⟨hp.1.1, hJ.uIcc_subset hzJ he.2 hp.1.2⟩
    obtain ⟨m, hm, hmin⟩ := ((isCompact_memberSet_inter_height hz he.1).inter_right
      hv).exists_isMinOn (f := fun p ↦ ε * p (Fin.last k))
        ⟨e, ⟨he.1, right_mem_uIcc⟩, hev⟩ (by fun_prop)
    have hmu : m ∉ u := fun hmu ↦ disjoint_left.1 hdis ⟨hBT m hm, hmu⟩ hm.2
    have hloc : IsLocalMinOn (fun p ↦ ε * p (Fin.last k)) (memberSet σ s) m := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hu.isOpen_compl.mem_nhds hmu),
        self_mem_nhdsWithin] with p hpu hp
      by_contra! hlt
      have hle : ε * m (Fin.last k) ≤ ε * e (Fin.last k) :=
        hmin ⟨⟨he.1, right_mem_uIcc⟩, hev⟩
      have hge := (h p hp).2
      have hpI : p (Fin.last k) ∈ uIcc (z (Fin.last k)) (e (Fin.last k)) := by
        rcases hε with rfl | rfl
        · exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
        · exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
      exact hlt.not_ge (hmin ⟨⟨hp, hpI⟩,
        (hcov ⟨hp, hJ.uIcc_subset hzJ he.2 hpI⟩).resolve_left hpu⟩)
    have hmz := (h m hm.1.1).1 (isHorizontal_of_isLocalMinOn hm.1.1
      (by rcases hε with rfl | rfl <;> norm_num) hloc)
    exact hmu (hmz ▸ hzu)
  refine isPreconnected_closed_iff.2 fun u v hu hv hcov ⟨a, ha, hau⟩ ⟨b, hb, hbv⟩ ↦ ?_
  by_contra hne
  rcases hcov ⟨hz, hzJ⟩ with hzu | hzv
  · exact key u v hu hv hcov b hb hbv hzu
      (disjoint_left.2 fun p hp hpv ↦ hne ⟨p, hp.1, hp.2, hpv⟩)
  · exact key v u hv hu (union_comm u v ▸ hcov) a ha hau hzv
      (disjoint_left.2 fun p hp hpu ↦ hne ⟨p, hp.1, hpu, hp.2⟩)

include hd hnew in
/-- **Members with a new point are nearby members with a new point.** -/
theorem eventually_exists_isNewPoint (hε : ε = 1 ∨ ε = -1) {z : Fin (k + 1) → ℝ}
    (hz : IsNewPoint P₀ σ ((0 : Fin 0 → ℝ), z, s)) :
    ∀ᶠ s' in 𝓝 s, ∃ y, IsNewPoint P₀ σ ((0 : Fin 0 → ℝ), y, s') := by
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have ⟨hx, hh, _⟩ := hz
  obtain ⟨c, hc, h2⟩ := (hnew _ hx hh).1 hz
  obtain ⟨δ, η, g, hg, -⟩ := exists_chartAt σ hx
  set a₀ := (g.param (z, s.1)).1
  have hb : g.param (z, s.1) = (a₀, s.1) := rfl
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, Metric.ball (a₀, s.1) r ⊆ g.dom :=
    Metric.isOpen_iff.1 g.isOpen_dom _ hg.param_mem
  have hcont : ∀ b ∈ g.dom, ContinuousAt (fun b ↦ ε * g.curve b (Fin.last k)) b := fun b hb ↦
    continuousAt_const.mul ((continuous_apply (Fin.last k)).continuousAt.comp
      (g.smooth_curve.continuousOn.continuousAt (g.isOpen_dom.mem_nhds hb)))
  have htend : Tendsto (fun a ↦ g.curve (a, s.1)) (𝓝 a₀) (𝓝[memberSet σ s] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (g.smooth_curve.continuousOn.continuousAt (g.isOpen_dom.mem_nhds hg.param_mem)).comp
        (f := fun a : ℝ ↦ (a, s.1)) (x := a₀) (continuousAt_id.prodMk continuousAt_const)
      simpa [ContinuousAt, Function.comp_def, ← hb, hg.curve_param] using this
    · have h1 : Continuous fun a : ℝ ↦ (a, s.1) := by fun_prop
      filter_upwards [(h1.tendsto a₀).eventually (g.isOpen_dom.mem_nhds hg.param_mem)] with a ha
      exact hg.curve_mem ha
  obtain ⟨ρ, hρ, hlt⟩ := Metric.eventually_nhds_iff.1
    (htend.eventually (eventually_lt_of_heightDeriv hx hh hc h2))
  set θ := min ρ r / 2
  have hθ : 0 < θ := half_pos (lt_min hρ hr)
  have hθr : θ < r := (half_lt_self (lt_min hρ hr)).trans_le (min_le_right _ _)
  have hθρ : θ < ρ := (half_lt_self (lt_min hρ hr)).trans_le (min_le_left _ _)
  have hmem : ∀ {a : ℝ} {p : Fin (l + 1) → ℝ}, |a - a₀| ≤ θ → dist p s.1 < r →
      (a, p) ∈ g.dom := fun ha hp ↦ hball (by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (lt_of_le_of_lt (by rwa [Real.dist_eq]) hθr) hp)
  have hz0 : g.curve (a₀, s.1) = z := hg.curve_param
  have hend : ∀ a, |a - a₀| = θ → ∀ᶠ s' : ExtSimplex l in 𝓝 s,
      ε * g.curve (a₀, s'.1) (Fin.last k) < ε * g.curve (a, s'.1) (Fin.last k) := by
    intro a ha
    have had : (a, s.1) ∈ g.dom := hmem ha.le (by simpa using hr)
    have hl : ε * g.curve (a₀, s.1) (Fin.last k) < ε * g.curve (a, s.1) (Fin.last k) := by
      rw [hz0]
      refine hlt (by rw [Real.dist_eq, ha]; exact hθρ) fun e ↦ ?_
      have h1 := congrArg (fun p : Fin (k + 1) → ℝ ↦ (g.param (p, s.1)).1) e
      simp only [g.param_curve had] at h1
      rw [h1, sub_self, abs_zero] at ha
      exact hθ.ne ha
    have hsc : ∀ b : ℝ, Continuous fun s' : ExtSimplex l ↦ (b, s'.1) := fun b ↦ by fun_prop
    exact ((hcont _ hg.param_mem).comp (f := fun s' : ExtSimplex l ↦ (a₀, s'.1)) (x := s)
      (hsc a₀).continuousAt).eventually_lt
        ((hcont _ had).comp (f := fun s' : ExtSimplex l ↦ (a, s'.1)) (x := s)
          (hsc a).continuousAt) hl
  filter_upwards [(continuous_subtype_val.tendsto s).eventually (Metric.ball_mem_nhds _ hr),
    hend (a₀ + θ) (by simp [abs_of_pos hθ]), hend (a₀ - θ) (by simp [abs_of_pos hθ])]
    with s' hs' hup hdown
  have hdom : ∀ a ∈ Icc (a₀ - θ) (a₀ + θ), (a, s'.1) ∈ g.dom := fun a ha ↦
    hmem (abs_le.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩) hs'
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn
    (f := fun a ↦ ε * g.curve (a, s'.1) (Fin.last k))
    (nonempty_Icc.2 (by linarith : a₀ - θ ≤ a₀ + θ)) fun b hb ↦
      ((hcont _ (hdom b hb)).comp (f := fun a : ℝ ↦ (a, s'.1))
        (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have h0 := hmin (show a₀ ∈ Icc (a₀ - θ) (a₀ + θ) from ⟨by linarith, by linarith⟩)
  have hI : a ∈ Ioo (a₀ - θ) (a₀ + θ) := by
    refine ⟨ha.1.lt_of_ne fun e ↦ ?_, ha.2.lt_of_ne fun e ↦ ?_⟩ <;>
      subst e <;> simp only [mem_ofPred_eq] at h0 <;> linarith
  refine ⟨g.curve (a, s'.1), (isNewPoint_iff_isLocalMinOn hd hnew hε0).2
    ⟨hg.curve_mem (hdom a ha), ?_⟩⟩
  have hdist := hg.dist_curve _ (hdom a ha)
  have hδ : 0 < δ := hg.pos.trans_le hg.le
  have hpar : Tendsto (fun p ↦ g.param (p, s'.1)) (𝓝 (g.curve (a, s'.1))) (𝓝 (a, s'.1)) := by
    have := ((g.contDiff_param.continuous.comp
      (continuous_id.prodMk (continuous_const (y := s'.1)))).tendsto (g.curve (a, s'.1)))
    simpa [Function.comp_def, g.param_curve (hdom a ha)] using this
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds
      (show g.curve (a, s'.1) ∈ Metric.ball z δ from hdist.trans (half_lt_self hδ))),
    mem_nhdsWithin_of_mem_nhds (hpar.eventually (g.isOpen_dom.mem_nhds (hdom a ha))),
    mem_nhdsWithin_of_mem_nhds ((continuous_fst.tendsto _).comp hpar (Ioo_mem_nhds hI.1 hI.2)),
    self_mem_nhdsWithin] with p hpd hpdom hpI hp
  have hp' : p = g.curve (g.param (p, s'.1)) :=
    ((hg.mem_iff ((0 : Fin 0 → ℝ), p, s') hpdom hpd).1 hp).2
  rw [hp', show g.param (p, s'.1) = ((g.param (p, s'.1)).1, s'.1) from rfl]
  exact hmin (Ioo_subset_Icc_self hpI)

/-- Members without a new point are nearby members without a new point. -/
theorem eventually_forall_not_isNewPoint (hopen : IsOpenCondition P₀)
    (h : ∀ y, ¬ IsNewPoint P₀ σ ((0 : Fin 0 → ℝ), y, s)) :
    ∀ᶠ s' in 𝓝 s, ∀ y, ¬ IsNewPoint P₀ σ ((0 : Fin 0 → ℝ), y, s') := by
  have := ExtSimplex.isLocallyCompactSpace l
  obtain ⟨F, hF, hFeq⟩ := isClosed_induced_iff.1 (isClosed_newPoints hopen σ)
  let ι : Canon.Bordism.Ambient (k + 1) × ExtSimplex l → Total 0 (k + 1) l :=
    fun p ↦ ((0 : Fin 0 → ℝ), p.1.2, p.2)
  have hev := eventually_horizontal_mem
    (v := (stableTuple σ.toPBordSimplex).toFamily.member) ⟨_, rfl⟩
    (hF.isOpen_compl.preimage (by fun_prop : Continuous ι)) (s := s) fun e he hm ↦
      h e.2 ((Set.ext_iff.1 hFeq ⟨_, ((isHorizontalIn_member_iff σ s).1 he).2.1⟩).1 hm)
  filter_upwards [hev] with s' hs' y hy
  have hh := (isHorizontalIn_member_iff σ s' (e := ((0 : ℕ → ℝ), y))).2 ⟨rfl, hy.1, hy.2.1⟩
  exact hs' _ hh ((Set.ext_iff.1 hFeq ⟨_, hy.1⟩).2 hy)

include hd hnew in
/-- **One arc through a new point in each member is one extremum of the sign in each member.** -/
theorem hasPoints_or_hasCentre_iff (hopen : IsOpenCondition P₀) (hε : ε = 1 ∨ ε = -1) :
    σ.HasPoints P₀ ∨ HasCentre P₀ σ ∧ IsArcMember P₀ σ ↔
      ∀ s, HasOneExtremum ε ((stableTuple σ.toPBordSimplex).toFamily.member s) := by
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  simp only [hasOneExtremum_member_iff hd hnew hε0]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro (hold | ⟨⟨c, -, hiff⟩, ha⟩) s z hz y hy
    · exact absurd hz ((hasPoints_iff σ).1 hold _)
    · exact ⟨fun hh ↦ ((hiff _).1 (ha.isNewPoint_of_isHorizontal _ hy hh)).trans
        ((hiff _).1 hz).symm, ha.le_height hnew hε hz hy⟩
  refine or_iff_not_imp_left.2 fun hold ↦ ?_
  obtain ⟨⟨x₀, x₁, x₂⟩, hx⟩ := not_forall_not.1 fun hn ↦ hold ((hasPoints_iff σ).2 hn)
  obtain rfl : x₀ = 0 := Subsingleton.elim _ _
  have hcl : IsClopen {s : ExtSimplex l | ∃ y, IsNewPoint P₀ σ ((0 : Fin 0 → ℝ), y, s)} := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun s hs ↦ ?_⟩, isOpen_iff_mem_nhds.2 fun s hs ↦ ?_⟩
    · filter_upwards [eventually_forall_not_isNewPoint hopen fun y hy ↦ hs ⟨y, hy⟩] with s' hs'
      exact fun ⟨y, hy⟩ ↦ hs' y hy
    · obtain ⟨z, hz⟩ := hs
      exact eventually_exists_isNewPoint hd hnew hε hz
  have := ExtSimplex.preconnectedSpace l
  have hall := hcl.eq_univ ⟨x₂, x₁, hx⟩
  have hex : ∀ s, ∃! y, IsNewPoint P₀ σ ((0 : Fin 0 → ℝ), y, s) := fun s ↦ by
    obtain ⟨y, hy⟩ := eq_univ_iff_forall.1 hall s
    exact ⟨y, hy, fun y' hy' ↦ (h s y hy y' hy'.1).1 hy'.2.1⟩
  refine ⟨exists_centre_of_existsUnique hopen σ hex, ⟨fun x hxM hh ↦ ?_, ?_⟩⟩
  · obtain ⟨p₀, p₁, s⟩ := x
    obtain rfl : p₀ = 0 := Subsingleton.elim _ _
    obtain ⟨y, hy, -⟩ := hex s
    exact ((h s y hy p₁ hxM).1 hh).symm ▸ hy
  · rintro s J hJ ⟨z, hz, hzJ⟩
    exact isPreconnected_of_isMinOn hε hz.1 (h s z hz) hJ hzJ

end Comparison

variable {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  (τ : MarkedSimplex (fun i ↦ (K.unop i).len) L.unop.len)

/-- **The families of the step to the minima**: the horizontal points are minima, and each member
has one minimum, which is then least, or none. -/
theorem mem_oneMinimum_iff :
    (oneMinimum k).Mem (K := K) (l := L) τ ↔ τ.HasPoints minimumPoint ∧
      ∀ s, HasOneExtremum 1 ((stableTuple τ.toPBordSimplex).toFamily.member s) := by
  refine and_congr_right fun (hQ : τ.HasPoints minimumPoint) ↦ hasPoints_or_hasCentre_iff
    (fun x hx hh ↦ (hQ x hx hh).2.imp fun _ hc ↦ ⟨hc.1, hc.2.ne'⟩)
    (fun x hx hh ↦ iff_of_true ⟨hx, hh, fun h ↦ h⟩
      ((hQ x hx hh).2.imp fun _ hc ↦ ⟨hc.1, by simpa using hc.2⟩))
    isOpenCondition_noPoint (Or.inl rfl)

/-- **The families of the step to the maxima**: the horizontal points are minima and marked
maxima, and each member has no maximum, or one which is its only horizontal point and greatest. -/
theorem mem_oneMaximum_iff :
    (oneMaximum k).Mem (K := K) (l := L) τ ↔ τ.HasPoints extremumPoint ∧
      ∀ s, HasOneExtremum (-1) ((stableTuple τ.toPBordSimplex).toFamily.member s) := by
  refine and_congr_right fun (hQ : τ.HasPoints extremumPoint) ↦ hasPoints_or_hasCentre_iff
    (fun x hx hh ↦ (hQ x hx hh).elim (fun h ↦ h.2.imp fun _ hc ↦ ⟨hc.1, hc.2.ne'⟩)
      fun h ↦ h.2.imp fun _ hc ↦ ⟨hc.1, hc.2.1.ne⟩)
    (fun x hx hh ↦ ⟨fun ⟨_, _, hn⟩ ↦ ((hQ x hx hh).resolve_left hn).2.imp
        fun _ hc ↦ ⟨hc.1, by linarith [hc.2.1]⟩,
      fun ⟨c, hc, h2⟩ ↦ ⟨hx, hh, fun hm ↦ by
        linarith [hm.pos τ.toPBordSimplex hx hc]⟩⟩)
    isOpenCondition_minimumPoint (Or.inr rfl)

end TangleGeneral.Generation

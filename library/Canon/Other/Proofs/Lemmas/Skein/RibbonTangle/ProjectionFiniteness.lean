import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.GenericPush
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Stability
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Compactness.Compact

/-!
# Events of an immersed projection

An immersed projection is locally injective, a simple critical point of the height is a strict
extremum, and if all of these points are simple and all double points transversal and interior
there are finitely many of both.
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G : Tangle κ Coupon}

/-- Inside its parameters a strand has its velocity as derivative, seen in the plane. -/
lemma hasDerivAt_planeCurve (G : Tangle κ Coupon) {e : G.Strand} {t : ℝ}
    (ht : t ∈ interior (G.domain e)) :
    HasDerivAt (fun u => planePart (G.curve e u)) (planePart (speed G e t)) t := by
  have h := ((contDiffOn_curve G e).differentiableOn (by simp) t
    (interior_subset ht)).hasDerivWithinAt.hasDerivAt (mem_interior_iff_mem_nhds.1 ht)
  rw [speed_eq_derivWithin]
  exact planePart.hasFDerivAt.comp_hasDerivAt t h

/-- The plane velocity is the projection of the velocity. -/
lemma planeVelocity_eq (G : Tangle κ Coupon) {a : G.Strand × ℝ}
    (ht : a.2 ∈ interior (G.domain a.1)) :
    planeVelocity G.curve a = planePart (speed G a.1 a.2) :=
  (hasDerivAt_planeCurve G ht).deriv

/-- The height part of the plane acceleration is the derivative of that of the velocity. -/
lemma hasDerivAt_speed_one (G : Tangle κ Coupon) {a : G.Strand × ℝ}
    (ht : a.2 ∈ interior (G.domain a.1)) :
    HasDerivAt (fun u => speed G a.1 u 1) (planeAcceleration G.curve a).2 a.2 := by
  set g := fun u => planePart (G.curve a.1 u)
  have hf : ContDiffOn ℝ ∞ g (interior (G.domain a.1)) :=
    (planePart.contDiff.comp_contDiffOn (contDiffOn_curve G a.1)).mono interior_subset
  have h2 := (((hf.deriv_of_isOpen (m := ∞) isOpen_interior (by simp)).contDiffAt
    (isOpen_interior.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  refine ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt a.2 h2).congr_of_eventuallyEq
      ?_
  filter_upwards [isOpen_interior.mem_nhds ht] with u hu
  show speed G a.1 u 1 = (deriv g u).2
  rw [(hasDerivAt_planeCurve G hu).deriv]
  rfl

/-- A representative of a parameter is the only one of its point. -/
lemma eq_of_sameParam {a b : G.Strand × ℝ} (ha : a.2 ∈ paramSet G a.1) (hb : b.2 ∈ paramSet G b.1)
    (h : SameParam G a b) : a = b := by
  obtain ⟨he, ht | ⟨i, hi, k, hk⟩⟩ := h
  · exact Prod.ext he ht
  rcases a with ⟨e, s⟩
  rcases b with ⟨e', t⟩
  simp only at he hi hk
  subst he hi
  simp only [paramSet, Sum.elim_inl, mem_Ico] at ha hb
  have h1 : (k : ℝ) < 1 := by linarith
  have h2 : (-1 : ℝ) < k := by linarith
  have : k = 0 := by
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    omega
  subst this
  simp at hk
  rw [hk]

/-- Representatives are parameters. -/
lemma paramSet_subset_unit (G : Tangle κ Coupon) (e : G.Strand) :
    paramSet G e ⊆ Icc (0 : ℝ) 1 := by
  rcases e with i | i
  exacts [Ico_subset_Icc_self, subset_rfl]

/-- An immersed projection is injective on short intervals. -/
lemma exists_plane_local_injective (hreg : IsRegularProjection G) (e : G.Strand) :
    ∃ η > 0, η ≤ 1 ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ window G e, |t - s| < η →
      planePart (G.curve e s) = planePart (G.curve e t) → s = t := by
  have hsp : ContinuousOn (speed G e) (window G e) :=
    (continuousOn_speed G e).mono (window_subset_domain G e)
  obtain ⟨m, hm, hmle⟩ := (isCompact_window G e).exists_forall_le'
    (planePart.continuous.comp_continuousOn hsp).norm (a := 0) fun t ht => norm_pos_iff.2 fun h0 =>
        by
      simp only [comp_apply, planePart_apply, Prod.mk_eq_zero] at h0
      exact (hreg e t (window_subset_domain G e ht)).elim (fun h => h h0.1) fun h => h h0.2
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_window G e).uniformContinuousOn_of_continuous hsp) (m / 2) (by positivity)
  refine ⟨min η 1, lt_min hη one_pos, min_le_right _ _, fun s hs t ht hst he => ?_⟩
  have hsW := unit_subset_window G e hs
  have hsub : uIcc s t ⊆ window G e := (convex_window G e).ordConnected.uIcc_subset hsW ht
  have hb : ∀ u ∈ uIcc s t, ‖derivWithin (G.curve e) (G.domain e) u - speed G e s‖ ≤ m / 2 := by
    intro u hu'
    rw [← speed_eq_derivWithin, ← dist_eq_norm]
    refine (hu _ (hsub hu') _ hsW ?_).le
    rw [Real.dist_eq]
    exact (abs_sub_left_of_mem_uIcc hu').trans_lt (hst.trans_le (min_le_left _ _))
  have h := norm_sub_sub_smul_le_of_derivWithin (convex_uIcc s t)
    (hsub.trans (window_subset_domain G e)) ((contDiffOn_curve G e).differentiableOn (by simp)) hb
    left_mem_uIcc right_mem_uIcc
  have hle : ∀ x : Space, ‖planePart x‖ ≤ ‖x‖ := fun x => by
    rw [planePart_apply, Prod.norm_def]
    exact max_le (PiLp.norm_apply_le x 0) (PiLp.norm_apply_le x 1)
  have h' := (hle _).trans h
  rw [map_sub, map_sub, map_smul, ← he, sub_self, zero_sub, norm_neg, norm_smul,
    Real.norm_eq_abs] at h'
  by_contra hne
  have hpos : 0 < |t - s| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))
  have hms : m ≤ ‖planePart (speed G e s)‖ := hmle s hsW
  nlinarith

/-- Where the derivative of the height of the velocity is not zero, the height has a strict
extremum at a critical point. -/
lemma exists_sign_change {a : G.Strand × ℝ} (ht : a.2 ∈ interior (G.domain a.1))
    (h0 : speed G a.1 a.2 1 = 0) (h2 : (planeAcceleration G.curve a).2 ≠ 0) :
    ∃ ε > 0, ∀ u ∈ Ioo (0 : ℝ) ε,
      speed G a.1 (a.2 - u) 1 * speed G a.1 (a.2 + u) 1 < 0 := by
  set d := (planeAcceleration G.curve a).2
  have hs := (hasDerivAt_speed_one G ht).tendsto_slope
  have hpos : ∀ᶠ u in 𝓝[≠] a.2, 0 < slope (fun u => speed G a.1 u 1) a.2 u * d := by
    refine (hs.mul_const d).eventually (lt_mem_nhds ?_)
    exact mul_self_pos.2 h2
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hpos)
  refine ⟨ε, hε, fun u hu => ?_⟩
  have h1 := hb (y := a.2 + u) (by simp [abs_of_pos hu.1, hu.2]) (by simp [hu.1.ne'])
  have h3 := hb (y := a.2 - u) (by simp [abs_of_pos hu.1, hu.2]) (by simp [hu.1.ne'])
  rw [slope_def_field, h0, sub_zero] at h1 h3
  simp only [add_sub_cancel_left, sub_sub_cancel_left] at h1 h3
  have key : 0 < (speed G a.1 (a.2 + u) 1 / u * d) * (speed G a.1 (a.2 - u) 1 / -u * d) :=
    mul_pos h1 h3
  have e1 : speed G a.1 (a.2 + u) 1 / u * d * (speed G a.1 (a.2 - u) 1 / -u * d) =
      -(speed G a.1 (a.2 - u) 1 * speed G a.1 (a.2 + u) 1) * (d ^ 2 / u ^ 2) := by
    field_simp
  rw [e1] at key
  have : 0 < d ^ 2 / u ^ 2 := div_pos (pow_two_pos_of_ne_zero h2) (pow_pos hu.1 2)
  nlinarith [(pos_iff_pos_of_mul_pos key).2 this]

/-- Simple critical points of the height inside the parameters are finitely many. -/
lemma finite_critical_of_simple
    (h : ∀ (e : G.Strand), ∀ t ∈ Icc (0 : ℝ) 1, speed G e t 1 = 0 →
      t ∈ interior (G.domain e) ∧ (planeAcceleration G.curve (e, t)).2 ≠ 0) :
    {a | IsCriticalPoint G a}.Finite := by
  have hZ : ∀ e : G.Strand, {t ∈ Icc (0 : ℝ) 1 | speed G e t 1 = 0}.Finite := fun e => by
    by_contra hinf
    obtain ⟨z, hz, hacc⟩ := (show {t ∈ Icc (0 : ℝ) 1 | speed G e t 1 = 0}.Infinite from
      hinf).exists_accPt_of_subset_isCompact isCompact_Icc fun t ht => ht.1
    have hclosed : IsClosed {t ∈ Icc (0 : ℝ) 1 | speed G e t 1 = 0} :=
      isClosed_Icc.isClosed_eq ((by fun_prop : Continuous fun x : Space => x 1).comp_continuousOn
        ((continuousOn_speed G e).mono (unit_subset_domain G e))) continuousOn_const
    obtain ⟨hzI, hz0⟩ := hclosed.closure_eq ▸
      (mem_closure_iff_clusterPt.2 hacc.clusterPt)
    obtain ⟨hzi, hd⟩ := h e z hzI hz0
    have hev : ∀ᶠ t in 𝓝[≠] z, speed G e t 1 ≠ 0 :=
      ((hasDerivAt_speed_one G (a := (e, z)) hzi).eventually_ne hd).mono fun t ht => by
        simpa [hz0] using ht
    exact (accPt_iff_frequently_nhdsNE.1 hacc) (hev.mono fun t ht hm => ht hm.2)
  refine (Set.finite_iUnion fun e => (hZ e).image (Prod.mk e)).subset ?_
  rintro ⟨e, t⟩ ⟨ht, h0⟩
  exact mem_iUnion.2 ⟨e, t, ⟨paramSet_subset_unit G e ht, h0⟩, rfl⟩

/-- Transversal double points inside the parameters of an immersed projection are finitely
many. -/
lemma finite_double_of_transversal (hreg : IsRegularProjection G)
    (h : ∀ (e e' : G.Strand) (s t : ℝ), s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      ¬SameParam G (e, s) (e', t) → planePart (G.curve e s) = planePart (G.curve e' t) →
        s ∈ interior (G.domain e) ∧ t ∈ interior (G.domain e') ∧
        speed G e s 0 * speed G e' t 1 - speed G e s 1 * speed G e' t 0 ≠ 0) :
    {p : (G.Strand × ℝ) × (G.Strand × ℝ) | IsDoublePoint G p.1 p.2}.Finite := by
  choose η hη hη1 hloc using exists_plane_local_injective hreg
  let K : G.Strand → G.Strand → Set (ℝ × ℝ) := fun e e' =>
    {q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 |
      planePart (G.curve e q.1) = planePart (G.curve e' q.2)} ∩
      {q | e = e' → ∀ k ∈ shiftSet G e, η e ≤ |q.2 - q.1 - (k : ℝ)|}
  have hK : ∀ e e', (K e e').Finite := fun e e' => by
    have hcl : IsClosed (K e e') := by
      refine IsClosed.inter ((isClosed_Icc.prod isClosed_Icc).isClosed_eq
        (planePart.continuous.comp_continuousOn ((contDiffOn_curve G e).continuousOn.comp
          continuousOn_fst fun q hq => unit_subset_domain G e hq.1))
        (planePart.continuous.comp_continuousOn ((contDiffOn_curve G e').continuousOn.comp
          continuousOn_snd fun q hq => unit_subset_domain G e' hq.2))) ?_
      by_cases he : e = e'
      · simp only [he, forall_true_left, ofPred_forall]
        exact isClosed_iInter fun k => isClosed_iInter fun _ =>
          isClosed_le continuous_const (by fun_prop)
      · simp [he]
    by_contra hinf
    obtain ⟨z, -, hacc⟩ := (show (K e e').Infinite from hinf).exists_accPt_of_subset_isCompact
      (isCompact_Icc.prod isCompact_Icc) fun q hq => hq.1.1
    obtain ⟨⟨hzI, hz⟩, hzsep⟩ := hcl.closure_eq ▸ (mem_closure_iff_clusterPt.2 hacc.clusterPt)
    have hns : ¬SameParam G (e, z.1) (e', z.2) := fun hs => by
      obtain ⟨rfl, k, hk, hk'⟩ := hs.exists_shift
      have := hzsep rfl k hk
      rw [hk', add_sub_cancel_left, sub_self, abs_zero] at this
      linarith [hη e]
    obtain ⟨h1, h2, hdet⟩ := h e e' z.1 z.2 hzI.1 hzI.2 hns hz
    set v := planePart (speed G e z.1)
    set w := planePart (speed G e' z.2)
    let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w
    have hF : HasFDerivAt (fun q : ℝ × ℝ => planePart (G.curve e q.1) - planePart (G.curve e' q.2))
        L z :=
      ((hasDerivAt_planeCurve G h1).hasFDerivAt.comp z hasFDerivAt_fst).fun_sub
        ((hasDerivAt_planeCurve G h2).hasFDerivAt.comp z hasFDerivAt_snd)
    have hL : Injective L := by
      refine (injective_iff_map_eq_zero L).2 fun q hq => ?_
      simp only [L, _root_.sub_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', sub_eq_zero, v, w,
        planePart_apply, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hq
      obtain ⟨e1, e2⟩ := hq
      refine Prod.ext ((mul_eq_zero_iff_right hdet).1 ?_) ((mul_eq_zero_iff_right hdet).1 ?_)
      · linear_combination (speed G e' z.2 1) * e1 - (speed G e' z.2 0) * e2
      · linear_combination (speed G e z.1 1) * e1 - (speed G e z.1 0) * e2
    obtain ⟨C, -, hC⟩ := (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ).exists_antilipschitzWith
        (LinearMap.ker_eq_bot.2 hL)
    have hev := hF.hasFDerivWithinAt (s := univ).eventually_ne (c := (0 : ℝ × ℝ)) ⟨C, hC⟩
    rw [← compl_eq_univ_sdiff] at hev
    refine (accPt_iff_frequently_nhdsNE.1 hacc) (hev.mono fun q hq hm => ?_)
    exact hq (by rw [hm.1.2, sub_self])
  refine (Set.finite_iUnion fun e => Set.finite_iUnion fun e' =>
    (hK e e').image fun q => ((e, q.1), (e', q.2))).subset ?_
  rintro ⟨⟨e, s⟩, ⟨e', t⟩⟩ ⟨hs, ht, hne, h0, h1⟩
  refine mem_iUnion.2 ⟨e, mem_iUnion.2 ⟨e', (s, t), ⟨⟨⟨paramSet_subset_unit G e hs,
    paramSet_subset_unit G e' ht⟩, by simp [h0, h1]⟩, fun he k hk => ?_⟩, rfl⟩⟩
  subst he
  by_contra hlt
  rw [not_le] at hlt
  have hlt' : |t - (k : ℝ) - s| < η e := by rwa [sub_right_comm] at hlt
  have hW : t - (k : ℝ) ∈ window G e := by
    have hs' := paramSet_subset_unit G e hs
    rcases e with i | i
    · have := abs_lt.1 hlt'
      constructor <;> linarith [hη1 (Sum.inl i), hs'.1, hs'.2]
    · obtain rfl : k = 0 := hk
      simpa [window] using paramSet_subset_unit G _ ht
  have := hloc e s (paramSet_subset_unit G e hs) _ hW hlt' (by
    rw [apply_sub_shift (periodic_curve G) hk]
    simp [h0, h1])
  exact hne (eq_of_sameParam hs ht (sameParam_of_shift hk (by linarith)))

end Canon.Skein.RibbonTangle

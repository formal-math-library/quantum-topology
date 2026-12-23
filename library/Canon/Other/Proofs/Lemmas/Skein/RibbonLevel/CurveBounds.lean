import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Curves
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Uniform bounds for a family of ribbon graphs

A family that is a ribbon graph at every time of the unit interval is one uniformly: its curves
are uniformly close to their tangents, the open conditions on a ribbon graph hold with margins,
and points are close only on short pieces of one curve or near the ends of strands at one coupon.

## Main definitions

* `Canon.Skein.RibbonLevel.Strands.window`: the parameters followed on a curve.
* `Canon.Skein.RibbonLevel.Strands.Meets`: pairs of parameters of curves that may be close.
-/

noncomputable section

open Set Filter Topology

namespace Canon.Skein.RibbonLevel

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- An open condition that holds on a compact set holds with a uniform margin. -/
lemma eventually_mem_of_isCompact {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {S : Set X} {f : X → Y} {U : Set Y} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hU : IsOpen U) (h : ∀ x ∈ S, f x ∈ U) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ S, ∀ y, dist y (f x) ≤ ε → y ∈ U := by
  obtain ⟨r, hr, hrU⟩ :=
    (hS.image_of_continuousOn hf).exists_cthickening_subset_open hU (image_subset_iff.2 h)
  filter_upwards [Ioc_mem_nhdsGT hr] with ε hε x hx y hy
  exact hrU (Metric.mem_cthickening_of_dist_le y (f x) r _ ⟨x, hx, rfl⟩ (hy.trans hε.2))

namespace Strands

variable (K : Strands κ Coupon)

/-- The parameters followed on a curve: a circle is followed a period beyond either side. -/
def window : Fin K.numLoops ⊕ Fin K.numEdges → Set ℝ :=
  Sum.elim (fun _ => Icc (-1) 2) fun _ => Icc 0 1

/-- The stop at an end of an arc, the finishing one for `true`. -/
def arcStop (i : Fin K.numEdges) (b : Bool) : Stop K.label K.numBottom K.numTop :=
  bif b then (K.head i).1 else (K.tail i).1

/-- The parameter of an end of an arc. -/
def endParam (b : Bool) : ℝ := bif b then 1 else 0

/-- The parameter is within `δ` of an end of an arc at a stop with the property `P`. -/
def NearStop (P : Stop K.label K.numBottom K.numTop → Prop) (δ : ℝ)
    (e : Fin K.numLoops ⊕ Fin K.numEdges) (t : ℝ) : Prop :=
  ∃ i b, e = .inr i ∧ P (K.arcStop i b) ∧ |t - endParam b| < δ

/-- The parameters are within `δ` along one curve, or both are within `δ` of ends at one
coupon. -/
def Meets (δ : ℝ) (e e' : Fin K.numLoops ⊕ Fin K.numEdges) (t t' : ℝ) : Prop :=
  (e = e' ∧ ∃ m : ℤ, (e.isRight → m = 0) ∧ |t - (t' + m)| < δ) ∨
    ∃ c, K.NearStop (fun a => ∃ p, a = .inl ⟨c, p⟩) δ e t ∧
      K.NearStop (fun a => ∃ p, a = .inl ⟨c, p⟩) δ e' t'

/-- Being near a stop is an open condition. -/
lemma isOpen_nearStop (P : Stop K.label K.numBottom K.numTop → Prop) (δ : ℝ)
    (e : Fin K.numLoops ⊕ Fin K.numEdges) : IsOpen {t | K.NearStop P δ e t} := by
  simp only [NearStop, ofPred_exists]
  refine isOpen_iUnion fun i => isOpen_iUnion fun b => ?_
  by_cases h : e = .inr i ∧ P (K.arcStop i b)
  · simpa [h.1, h.2] using isOpen_lt (by fun_prop : Continuous fun t : ℝ => |t - endParam b|)
      continuous_const
  · convert isOpen_empty using 1
    ext t
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact fun h' => h ⟨h'.1, h'.2.1⟩

/-- Meeting is an open condition. -/
lemma isOpen_meets (δ : ℝ) (e e' : Fin K.numLoops ⊕ Fin K.numEdges) :
    IsOpen {x : ℝ × ℝ | K.Meets δ e e' x.1 x.2} := by
  simp only [Meets, ofPred_or, ofPred_exists]
  refine IsOpen.union ?_ (isOpen_iUnion fun c => ?_)
  · by_cases h : e = e'
    · simp only [h, true_and, ofPred_exists]
      refine isOpen_iUnion fun m => ?_
      by_cases hm : e'.isRight → m = 0
      · convert isOpen_lt (by fun_prop : Continuous fun x : ℝ × ℝ => |x.1 - (x.2 + (m : ℝ))|)
          (continuous_const (y := δ)) using 1
        exact Set.ext fun x => ⟨fun h => h.2, fun h => ⟨hm, h⟩⟩
      · simp [hm]
    · simp [h]
  · exact ((K.isOpen_nearStop (fun a => ∃ p, a = .inl ⟨c, p⟩) δ e).preimage continuous_fst).inter
      ((K.isOpen_nearStop (fun a => ∃ p, a = .inl ⟨c, p⟩) δ e').preimage continuous_snd)

variable {K}

/-- Different ends of arcs are at different stops. -/
lemma arcStop_inj {i i' : Fin K.numEdges} {b b' : Bool}
    (h : K.arcStop i b = K.arcStop i' b') : i = i' ∧ b = b' := by
  cases b <;> cases b' <;> simp only [arcStop, cond_false, cond_true] at h
  · exact ⟨K.tail.injective (Subtype.ext h), rfl⟩
  · exact absurd ((K.tail i).2.symm.trans (h ▸ (K.head i').2)) Bool.false_ne_true
  · exact absurd ((K.tail i').2.symm.trans (h ▸ (K.head i).2)) Bool.false_ne_true
  · exact ⟨K.head.injective (Subtype.ext h), rfl⟩

/-- Every stop is at an end of an arc. -/
lemma exists_arcStop_eq (a : Stop K.label K.numBottom K.numTop) :
    ∃ i b, K.arcStop i b = a := by
  by_cases h : stopArrives K.bottom K.top a = true
  · exact ⟨K.head.symm ⟨a, h⟩, true, by simp [arcStop]⟩
  · exact ⟨K.tail.symm ⟨a, by simpa using h⟩, false, by simp [arcStop]⟩

namespace Family

variable (F : K.Family)

/-- A curve is the same after a whole number of periods, none being allowed on an arc. -/
lemma curve_add_intCast {e : Fin K.numLoops ⊕ Fin K.numEdges} {m : ℤ}
    (h : e.isRight → m = 0) (s t : ℝ) : F.curve e s (t + m) = F.curve e s t := by
  rcases e with i | i
  · have hp : Function.Periodic (fun u => F.loop i (s, u)) 1 := fun u => F.periodic i s u
    simpa [curve] using hp.int_mul m t
  · simp [h rfl]

/-- The velocity is the same after a whole number of periods, none being allowed on an arc. -/
lemma velocity_add_intCast {e : Fin K.numLoops ⊕ Fin K.numEdges} {m : ℤ}
    (h : e.isRight → m = 0) (s t : ℝ) : F.velocity e s (t + m) = F.velocity e s t := by
  rcases e with i | i
  · have hf : (fun u => (F.loop i (s, u + m)).1) = fun u => (F.loop i (s, u)).1 :=
      funext fun u => congrArg Prod.fst (F.curve_add_intCast (e := .inl i) (m := m) (by simp) s u)
    simp only [velocity]
    rw [← deriv_comp_add_const (fun u => (F.loop i (s, u)).1) (m : ℝ) t, hf]
  · simp [h rfl]

/-- Every parameter followed on a curve is, up to periods, one of the curve run through once. -/
lemma exists_mem_paramSet {e : Fin K.numLoops ⊕ Fin K.numEdges} {t : ℝ}
    (ht : t ∈ K.window e) : ∃ m : ℤ, (e.isRight → m = 0) ∧ t + m ∈ paramSet e := by
  rcases e with i | i
  · exact ⟨-⌊t⌋, by simp, by
      simpa [paramSet, ← sub_eq_add_neg] using Int.fract_lt_one t⟩
  · exact ⟨0, fun _ => rfl, by simpa [paramSet, window] using ht⟩

/-- Curves with their framings depend continuously on time and parameter. -/
lemma continuousOn_curve (e : Fin K.numLoops ⊕ Fin K.numEdges) :
    ContinuousOn (fun x : ℝ × ℝ => F.curve e x.1 x.2) (univ ×ˢ K.window e) := by
  rcases e with i | i
  · exact (F.continuous_loop i).continuousOn
  · exact F.continuous_edge i

/-- Velocities depend continuously on time and parameter. -/
lemma continuousOn_velocity (e : Fin K.numLoops ⊕ Fin K.numEdges) :
    ContinuousOn (fun x : ℝ × ℝ => F.velocity e x.1 x.2) (univ ×ˢ K.window e) := by
  rcases e with i | i
  · exact (F.continuous_deriv_loop i).continuousOn
  · exact F.continuous_deriv_edge i

/-- The velocity is the derivative of a curve within the parameters followed. -/
lemma hasDerivWithinAt_curve (e : Fin K.numLoops ⊕ Fin K.numEdges) (s : ℝ) {t : ℝ}
    (ht : t ∈ K.window e) :
    HasDerivWithinAt (fun u => (F.curve e s u).1) (F.velocity e s t) (K.window e) t := by
  rcases e with i | i
  · exact (F.differentiable_loop i s t).hasDerivAt.hasDerivWithinAt
  · exact (F.differentiable_edge i s t ht).hasDerivWithinAt

/-- The parameters followed form a compact interval. -/
lemma isCompact_window (e : Fin K.numLoops ⊕ Fin K.numEdges) :
    IsCompact (K.window e) ∧ Convex ℝ (K.window e) := by
  rcases e with i | i <;> exact ⟨isCompact_Icc, convex_Icc _ _⟩

/-- Uniformly in time, short pieces of the curves are close to their tangents, and velocities
and framings change little on them. -/
lemma eventually_taylor {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ e, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ K.window e, ∀ t' ∈ K.window e,
      |t' - t| ≤ δ →
        ‖(F.curve e s t').1 - (F.curve e s t).1 - (t' - t) • F.velocity e s t‖ ≤ ε * |t' - t| ∧
        dist (F.velocity e s t') (F.velocity e s t) ≤ ε ∧
        dist (F.curve e s t').2 (F.curve e s t).2 ≤ ε := by
  refine eventually_all.2 fun e => ?_
  have hc := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_window (K := K) e).1
  have hsub : Icc (0 : ℝ) 1 ×ˢ K.window e ⊆ univ ×ˢ K.window e :=
    prod_mono (subset_univ _) Subset.rfl
  have hu := hc.uniformContinuousOn_of_continuous
    (((F.continuousOn_velocity e).mono hsub).prodMk
      ((F.continuousOn_curve e).mono hsub).snd)
  obtain ⟨r, hr, hru⟩ := Metric.uniformContinuousOn_iff_le.1 hu ε hε
  filter_upwards [Ioc_mem_nhdsGT hr] with δ hδ s hs t ht t' ht' htt
  have near : ∀ u ∈ K.window e, |u - t| ≤ δ →
      dist (F.velocity e s u) (F.velocity e s t) ≤ ε ∧
        dist (F.curve e s u).2 (F.curve e s t).2 ≤ ε := by
    intro u hu' hut
    have h := hru (s, u) ⟨hs, hu'⟩ (s, t) ⟨hs, ht⟩
      (by simpa [Prod.dist_eq, Real.dist_eq, hr.le] using hut.trans hδ.2)
    rwa [Prod.dist_eq, max_le_iff] at h
  refine ⟨?_, near t' ht' htt⟩
  have hsegW : uIcc t t' ⊆ K.window e :=
    (isCompact_window (K := K) e).2.ordConnected.uIcc_subset ht ht'
  have hd : ∀ u ∈ uIcc t t', HasDerivWithinAt
      (fun u => (F.curve e s u).1 - (u - t) • F.velocity e s t)
      (F.velocity e s u - F.velocity e s t) (uIcc t t') u := fun u hu' => by
    have h1 := (F.hasDerivWithinAt_curve e s (hsegW hu')).mono hsegW
    simpa using h1.fun_sub
      (((hasDerivWithinAt_id u (uIcc t t')).sub_const t).smul_const (F.velocity e s t))
  have hb : ∀ u ∈ uIcc t t', ‖F.velocity e s u - F.velocity e s t‖ ≤ ε := fun u hu' => by
    rw [← dist_eq_norm]
    exact (near u (hsegW hu') ((abs_sub_left_of_mem_uIcc hu').trans htt)).1
  have h := (convex_uIcc t t').norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs, sub_right_comm] using h

variable {F} (hR : ∀ s ∈ Icc (0 : ℝ) 1, F.IsRibbon s)
include hR

/-- Velocities and framings are independent with a uniform margin. -/
lemma eventually_independent : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ e, ∀ s ∈ Icc (0 : ℝ) 1,
    ∀ t ∈ K.window e, ∀ a b, dist a (F.velocity e s t) ≤ ε →
      dist b (F.curve e s t).2 ≤ ε → LinearIndependent ℝ ![a, b] := by
  refine eventually_all.2 fun e => ?_
  have hc := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_window (K := K) e).1
  have hsub : Icc (0 : ℝ) 1 ×ˢ K.window e ⊆ univ ×ˢ K.window e :=
    prod_mono (subset_univ _) Subset.rfl
  have hU : IsOpen {x : Point × Point | LinearIndependent ℝ ![x.1, x.2]} :=
    isOpen_setOfPred_linearIndependent.preimage
      (continuous_pi fun j => by fin_cases j <;> simp <;> fun_prop :
        Continuous fun x : Point × Point => (![x.1, x.2] : Fin 2 → Point))
  refine (eventually_mem_of_isCompact hc
    (((F.continuousOn_velocity e).mono hsub).prodMk ((F.continuousOn_curve e).mono hsub).snd)
    hU ?_).mono
    fun ε hε s hs t ht a b ha hb => ?_
  · rintro ⟨s, t⟩ ⟨hs, ht⟩
    obtain ⟨m, hm, hmt⟩ := exists_mem_paramSet ht
    have h1 : t + m ∈ Icc (0 : ℝ) 1 := by
      rcases e with i | i
      · exact Ico_subset_Icc_self hmt
      · exact hmt
    have := (hR s hs).independent e (t + m) h1
    rwa [F.velocity_add_intCast hm, F.curve_add_intCast hm] at this
  · exact hε (s, t) ⟨hs, ht⟩ (a, b) (max_le ha hb)

/-- Vectors near one velocity are narrow, with a uniform margin. -/
lemma eventually_isNarrow : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ e, ∀ s ∈ Icc (0 : ℝ) 1,
    ∀ t ∈ K.window e, ∀ a b, dist a (F.velocity e s t) ≤ ε →
      dist b (F.velocity e s t) ≤ ε → Layout.IsNarrow a b := by
  refine eventually_all.2 fun e => ?_
  have hc := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_window (K := K) e).1
  have hsub : Icc (0 : ℝ) 1 ×ˢ K.window e ⊆ univ ×ˢ K.window e :=
    prod_mono (subset_univ _) Subset.rfl
  have hv := (F.continuousOn_velocity e).mono hsub
  have hU : IsOpen {x : Point × Point | Layout.IsNarrow x.1 x.2} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  refine (eventually_mem_of_isCompact hc (hv.prodMk hv) hU ?_).mono
    fun ε hε s hs t ht a b ha hb => ?_
  · rintro ⟨s, t⟩ ⟨hs, ht⟩
    obtain ⟨m, hm, hmt⟩ := exists_mem_paramSet ht
    have h1 : t + m ∈ Icc (0 : ℝ) 1 := by
      rcases e with i | i
      · exact Ico_subset_Icc_self hmt
      · exact hmt
    have h2 := ((hR s hs).independent e (t + m) h1).ne_zero 0
    simp only [Matrix.cons_val_zero, F.velocity_add_intCast hm] at h2
    have h3 : 0 < ‖F.velocity e s t‖ * ‖F.velocity e s t‖ :=
      mul_pos (norm_pos_iff.2 h2) (norm_pos_iff.2 h2)
    simp only [mem_ofPred_eq, Layout.IsNarrow, real_inner_self_eq_norm_mul_norm]
    linarith
  · exact hε (s, t) ⟨hs, ht⟩ (a, b) (max_le ha hb)

/-- A stop lying at the point of a coupon is one of its places. -/
lemma exists_port_of_stopData {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {c : Fin K.numCoupons}
    {a : Stop K.label K.numBottom K.numTop} (h : (F.stopData s a).1 = F.coupon c s) :
    ∃ p, a = .inl ⟨c, p⟩ := by
  have hm := (hR s hs).coupon_mem c
  rw [← h] at hm
  rcases a with ⟨c', p⟩ | i | j
  · obtain rfl : c' = c := (hR s hs).coupon_injective h
    exact ⟨p, rfl⟩
  · simp [stopData] at hm
  · simp [stopData] at hm

/-- The ends of an arc are at its stops. -/
lemma curve_endParam {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (i : Fin K.numEdges) (b : Bool) :
    F.curve (.inr i) s (endParam b) = F.stopData s (K.arcStop i b) := by
  cases b
  · exact (hR s hs).edge_zero i
  · exact (hR s hs).edge_one i

/-- An arc passes a coupon only at an end at that coupon. -/
lemma nearStop_of_eq_coupon {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ)
    {e : Fin K.numLoops ⊕ Fin K.numEdges} {t : ℝ} (ht : t ∈ K.window e)
    {c : Fin K.numCoupons} (h : (F.curve e s t).1 = F.coupon c s) :
    K.NearStop (fun a => ∃ p, a = .inl ⟨c, p⟩) δ e t := by
  rcases e with i | i
  · exact absurd h ((hR s hs).loop_ne_coupon i t c)
  simp only [window, Sum.elim_inr, mem_Icc] at ht
  obtain ⟨b, rfl⟩ : ∃ b, endParam b = t := by
    rcases ht.1.eq_or_lt with h0 | h0
    · exact ⟨false, h0⟩
    rcases ht.2.eq_or_lt with h1 | h1
    · exact ⟨true, h1.symm⟩
    exact absurd h ((hR s hs).edge_ne_coupon i t ⟨h0, h1⟩ c)
  refine ⟨i, b, rfl, exists_port_of_stopData hR hs ?_, by simpa using hδ⟩
  rw [← curve_endParam hR hs]
  exact h

/-- Away from the places where they may meet, curves keep a uniform distance. -/
lemma eventually_meets {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ e e',
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ K.window e, ∀ t' ∈ K.window e',
      dist (F.curve e s t).1 (F.curve e' s t').1 ≤ d → K.Meets δ e e' t t' := by
  refine eventually_all.2 fun e => eventually_all.2 fun e' => ?_
  let S : Set (ℝ × ℝ × ℝ) := (Icc 0 1 ×ˢ (K.window e ×ˢ K.window e')) \
    {x | K.Meets δ e e' x.2.1 x.2.2}
  have hS : IsCompact S := (isCompact_Icc.prod ((isCompact_window (K := K) e).1.prod
    (isCompact_window (K := K) e').1)).diff ((K.isOpen_meets δ e e').preimage continuous_snd)
  have hf : ContinuousOn (fun x : ℝ × ℝ × ℝ =>
      (F.curve e x.1 x.2.1).1 - (F.curve e' x.1 x.2.2).1) S :=
    ((F.continuousOn_curve e).fst.comp (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ =>
        (x.1, x.2.1)).continuousOn fun x hx => ⟨trivial, hx.1.2.1⟩).sub
      ((F.continuousOn_curve e').fst.comp (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ =>
        (x.1, x.2.2)).continuousOn fun x hx => ⟨trivial, hx.1.2.2⟩)
  refine (eventually_mem_of_isCompact hS hf (isOpen_compl_singleton (x := (0 : Point))) ?_).mono
    fun d hd s hs t ht t' ht' h => ?_
  · rintro ⟨s, t, t'⟩ ⟨⟨hs, ht, ht'⟩, hn⟩ h0
    refine hn ?_
    obtain ⟨m, hm, hmt⟩ := exists_mem_paramSet ht
    obtain ⟨m', hm', hmt'⟩ := exists_mem_paramSet ht'
    have heq : (F.curve e s t).1 = (F.curve e' s t').1 := sub_eq_zero.1 h0
    rcases (hR s hs).embedded e e' _ hmt _ hmt'
        (by rwa [F.curve_add_intCast hm, F.curve_add_intCast hm']) with
      ⟨rfl, he⟩ | ⟨-, -, c, hc, -⟩
    · refine .inl ⟨rfl, m' - m, fun h => by simp [hm h, hm' h], ?_⟩
      rwa [show t - (t' + ((m' - m : ℤ) : ℝ)) = 0 by push_cast; linarith, abs_zero]
    · rw [F.curve_add_intCast hm] at hc
      exact .inr ⟨c, nearStop_of_eq_coupon hR hs hδ ht hc,
        nearStop_of_eq_coupon hR hs hδ ht' (heq.symm.trans hc)⟩
  · by_contra hn
    refine hd (s, t, t') ⟨⟨hs, ht, ht'⟩, hn⟩ 0 ?_ rfl
    rwa [dist_zero_left, ← dist_eq_norm]

/-- Away from their ends there, curves keep a uniform distance from the coupons. -/
lemma eventually_nearStop {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ e c,
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ K.window e, dist (F.curve e s t).1 (F.coupon c s) ≤ d →
      K.NearStop (fun a => ∃ p, a = .inl ⟨c, p⟩) δ e t := by
  refine eventually_all.2 fun e => eventually_all.2 fun c => ?_
  have hS := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_window (K := K) e).1).diff
    ((K.isOpen_nearStop (fun a => ∃ p, a = .inl ⟨c, p⟩) δ e).preimage continuous_snd)
  have hf : ContinuousOn (fun x : ℝ × ℝ => (F.curve e x.1 x.2).1 - F.coupon c x.1)
      ((Icc 0 1 ×ˢ K.window e) \
        Prod.snd ⁻¹' {t | K.NearStop (fun a => ∃ p, a = .inl ⟨c, p⟩) δ e t}) :=
    ((F.continuousOn_curve e).fst.mono fun x hx => ⟨trivial, hx.1.2⟩).sub
      ((F.continuous_coupon c).comp continuous_fst).continuousOn
  refine (eventually_mem_of_isCompact hS hf (isOpen_compl_singleton (x := (0 : Point))) ?_).mono
    fun d hd s hs t ht h => ?_
  · rintro ⟨s, t⟩ ⟨⟨hs, ht⟩, hn⟩ h0
    exact hn (nearStop_of_eq_coupon hR hs hδ ht (sub_eq_zero.1 h0))
  · by_contra hn
    refine hd (s, t) ⟨⟨hs, ht⟩, hn⟩ 0 ?_ rfl
    rwa [dist_zero_left, ← dist_eq_norm]

/-- Coupons keep a uniform distance from one another and from the two faces. -/
lemma eventually_coupon : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ c, ∀ s ∈ Icc (0 : ℝ) 1,
    (∀ c', c' ≠ c → d < dist (F.coupon c' s) (F.coupon c s)) ∧
      ∀ z, dist z (F.coupon c s) ≤ d → z 1 ∈ Ioo (-1 : ℝ) 1 := by
  refine eventually_all.2 fun c => ?_
  have hm := eventually_mem_of_isCompact isCompact_Icc (F.continuous_coupon c).continuousOn
    ((isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).preimage
      (by fun_prop : Continuous fun z : Point => z 1))
    fun s hs => (hR s hs).coupon_mem c
  have hd : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ c', c' ≠ c → ∀ s ∈ Icc (0 : ℝ) 1, ∀ y,
      dist y (F.coupon c' s - F.coupon c s) ≤ d → y ∈ ({0}ᶜ : Set Point) :=
    eventually_all.2 fun c' => eventually_imp_distrib_left.2 fun hc =>
      eventually_mem_of_isCompact isCompact_Icc
        ((F.continuous_coupon c').sub (F.continuous_coupon c)).continuousOn
        isOpen_compl_singleton fun s hs h0 =>
          hc ((hR s hs).coupon_injective (sub_eq_zero.1 h0))
  filter_upwards [hd, hm] with d hd hm s hs
  refine ⟨fun c' hc => ?_, hm s hs⟩
  by_contra! h
  refine hd c' hc s hs 0 ?_ rfl
  rwa [dist_zero_left, ← dist_eq_norm]

/-- Curves keep a uniform margin from the face at the bottom away from their ends there. -/
lemma eventually_neg_one_lt {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ e,
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ K.window e,
      ¬K.NearStop (fun a => ∃ i, a = .inr (.inl i)) δ e t →
      ∀ z, dist z (F.curve e s t).1 ≤ d → -1 < z 1 := by
  refine eventually_all.2 fun e => ?_
  have hS := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_window (K := K) e).1).diff
    ((K.isOpen_nearStop (fun a => ∃ i, a = .inr (.inl i)) δ e).preimage continuous_snd)
  have hU := (isOpen_Ioi (a := (-1 : ℝ))).preimage (by fun_prop : Continuous fun z : Point => z 1)
  refine (eventually_mem_of_isCompact hS
    ((F.continuousOn_curve e).fst.mono fun x hx => ⟨trivial, hx.1.2⟩) hU ?_).mono
    fun d hd s hs t ht hn z hz => ?_
  · rintro ⟨s, t⟩ ⟨⟨hs, ht⟩, hn⟩
    rcases e with i | i
    · exact ((hR s hs).loop_mem i t).1
    have ht' : t ∈ Icc (0 : ℝ) 1 := ht
    have key : ∀ b, endParam b = t → -1 < (F.curve (.inr i) s t).1 1 := by
      rintro b rfl
      rw [curve_endParam hR hs]
      rcases hstop : K.arcStop i b with ⟨c, p⟩ | a | a
      · exact ((hR s hs).coupon_mem c).1
      · exact absurd ⟨i, b, rfl, ⟨a, hstop⟩, by simpa using hδ⟩ hn
      · simp [stopData]
    rcases ht'.1.eq_or_lt with h0 | h0
    · exact key false h0
    rcases ht'.2.eq_or_lt with h1 | h1
    · exact key true h1.symm
    exact ((hR s hs).edge_mem i t ⟨h0, h1⟩).1
  · exact hd (s, t) ⟨⟨hs, ht⟩, hn⟩ z hz

/-- Curves keep a uniform margin from the face at the top away from their ends there. -/
lemma eventually_lt_one {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ e,
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ K.window e,
      ¬K.NearStop (fun a => ∃ j, a = .inr (.inr j)) δ e t →
      ∀ z, dist z (F.curve e s t).1 ≤ d → z 1 < 1 := by
  refine eventually_all.2 fun e => ?_
  have hS := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_window (K := K) e).1).diff
    ((K.isOpen_nearStop (fun a => ∃ j, a = .inr (.inr j)) δ e).preimage continuous_snd)
  have hU := (isOpen_Iio (a := (1 : ℝ))).preimage (by fun_prop : Continuous fun z : Point => z 1)
  refine (eventually_mem_of_isCompact hS
    ((F.continuousOn_curve e).fst.mono fun x hx => ⟨trivial, hx.1.2⟩) hU ?_).mono
    fun d hd s hs t ht hn z hz => ?_
  · rintro ⟨s, t⟩ ⟨⟨hs, ht⟩, hn⟩
    rcases e with i | i
    · exact ((hR s hs).loop_mem i t).2
    have ht' : t ∈ Icc (0 : ℝ) 1 := ht
    have key : ∀ b, endParam b = t → (F.curve (.inr i) s t).1 1 < 1 := by
      rintro b rfl
      rw [curve_endParam hR hs]
      rcases hstop : K.arcStop i b with ⟨c, p⟩ | a | a
      · exact ((hR s hs).coupon_mem c).2
      · simp [stopData]
      · exact absurd ⟨i, b, rfl, ⟨a, hstop⟩, by simpa using hδ⟩ hn
    rcases ht'.1.eq_or_lt with h0 | h0
    · exact key false h0
    rcases ht'.2.eq_or_lt with h1 | h1
    · exact key true h1.symm
    exact ((hR s hs).edge_mem i t ⟨h0, h1⟩).2
  · exact hd (s, t) ⟨⟨hs, ht⟩, hn⟩ z hz

omit hR in
/-- The velocity leaving a stop is, up to sign, the velocity of its arc at that end. -/
lemma outward_arcStop (i : Fin K.numEdges) (b : Bool) (s : ℝ) :
    F.outward s (K.arcStop i b) =
      (bif b then -1 else 1 : ℝ) • F.velocity (.inr i) s (endParam b) := by
  cases b <;> unfold outward
  · split_ifs with h
    · exact absurd ((K.tail i).2.symm.trans h) Bool.false_ne_true
    · simp [arcStop, endParam]
  · split_ifs with h
    · simp [arcStop, endParam]
    · exact absurd (K.head i).2 h

omit hR in
/-- The velocities leaving the stops depend continuously on time. -/
lemma continuous_outward (a : Stop K.label K.numBottom K.numTop) :
    Continuous fun s => F.outward s a := by
  obtain ⟨i, b, rfl⟩ := exists_arcStop_eq a
  simp only [outward_arcStop]
  refine Continuous.fun_const_smul ((F.continuous_deriv_edge i).comp_continuous
    (continuous_id.prodMk continuous_const) fun s => ⟨trivial, ?_⟩) (bif b then -1 else 1 : ℝ)
  cases b <;> simp

/-- Strands leave the coupons and the faces upwards or downwards, with a uniform margin. -/
lemma eventually_outward_sign : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a, ∀ s ∈ Icc (0 : ℝ) 1,
    ∀ w, dist w (F.outward s a) ≤ ε →
      Sum.elim (fun p => Sum.elim (fun _ => w 1 < 0) (fun _ => 0 < w 1) p.2)
        (Sum.elim (fun _ => 0 < w 1) fun _ => w 1 < 0) a := by
  have hlo := (isOpen_Iio (a := (0 : ℝ))).preimage (by fun_prop : Continuous fun z : Point => z 1)
  have hhi := (isOpen_Ioi (a := (0 : ℝ))).preimage (by fun_prop : Continuous fun z : Point => z 1)
  refine eventually_all.2 fun a => ?_
  have h := fun {U : Set Point} (hU : IsOpen U) (hm : ∀ s ∈ Icc (0 : ℝ) 1, F.outward s a ∈ U) =>
    eventually_mem_of_isCompact isCompact_Icc (F.continuous_outward a).continuousOn hU hm
  rcases a with ⟨c, i | j⟩ | i | j
  · exact h hlo fun s hs => (hR s hs).outward_bottom c i
  · exact h hhi fun s hs => (hR s hs).outward_top c j
  · exact h hhi fun s hs => (hR s hs).outward_start i
  · exact h hlo fun s hs => (hR s hs).outward_finish j

/-- Strands leave the coupons in their order, with a uniform margin. -/
lemma eventually_outward_order : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c, ∀ s ∈ Icc (0 : ℝ) 1,
    (∀ i i', i < i' → ∀ w w' : Point, dist w (F.outward s (.inl ⟨c, .inl i⟩)) ≤ ε →
      dist w' (F.outward s (.inl ⟨c, .inl i'⟩)) ≤ ε → w 0 / -w 1 < w' 0 / -w' 1) ∧
    (∀ j j', j < j' → ∀ w w' : Point, dist w (F.outward s (.inl ⟨c, .inr j⟩)) ≤ ε →
      dist w' (F.outward s (.inl ⟨c, .inr j'⟩)) ≤ ε → w 0 / w 1 < w' 0 / w' 1) := by
  have hU : ∀ σ : ℝ, IsOpen {x : Point × Point | 0 < σ * x.1 1 ∧ 0 < σ * x.2 1 ∧
      σ * x.1 0 * x.2 1 < σ * x.2 0 * x.1 1} := fun σ =>
    by
      simp only [ofPred_and]
      exact (isOpen_lt (by fun_prop) (by fun_prop)).inter
        ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop)))
  refine eventually_all.2 fun c => ?_
  have hb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i i', i < i' → ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : Point × Point,
      dist x (F.outward s (.inl ⟨c, .inl i⟩), F.outward s (.inl ⟨c, .inl i'⟩)) ≤ ε →
      0 < (-1 : ℝ) * x.1 1 ∧ 0 < (-1 : ℝ) * x.2 1 ∧
        (-1 : ℝ) * x.1 0 * x.2 1 < (-1 : ℝ) * x.2 0 * x.1 1 :=
    eventually_all.2 fun i => eventually_all.2 fun i' => eventually_imp_distrib_left.2 fun hii =>
      eventually_mem_of_isCompact isCompact_Icc
        ((F.continuous_outward _).prodMk (F.continuous_outward _)).continuousOn (hU (-1))
        fun s hs => by
          have h1 := (hR s hs).outward_bottom c i
          have h2 := (hR s hs).outward_bottom c i'
          refine ⟨by linarith, by linarith, ?_⟩
          have := (div_lt_div_iff₀ (neg_pos.2 h1) (neg_pos.2 h2)).1
            ((hR s hs).order_bottom c hii)
          linarith
  have ht : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j j', j < j' → ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : Point × Point,
      dist x (F.outward s (.inl ⟨c, .inr j⟩), F.outward s (.inl ⟨c, .inr j'⟩)) ≤ ε →
      0 < (1 : ℝ) * x.1 1 ∧ 0 < (1 : ℝ) * x.2 1 ∧
        (1 : ℝ) * x.1 0 * x.2 1 < (1 : ℝ) * x.2 0 * x.1 1 :=
    eventually_all.2 fun j => eventually_all.2 fun j' => eventually_imp_distrib_left.2 fun hjj =>
      eventually_mem_of_isCompact isCompact_Icc
        ((F.continuous_outward _).prodMk (F.continuous_outward _)).continuousOn (hU 1)
        fun s hs => by
          have h1 := (hR s hs).outward_top c j
          have h2 := (hR s hs).outward_top c j'
          refine ⟨by linarith, by linarith, ?_⟩
          have := (div_lt_div_iff₀ h1 h2).1 ((hR s hs).order_top c hjj)
          linarith
  filter_upwards [hb, ht] with ε hb ht s hs
  refine ⟨fun i i' h w w' hw hw' => ?_, fun j j' h w w' hw hw' => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hb i i' h s hs (w, w') (max_le hw hw')
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith
  · obtain ⟨h1, h2, h3⟩ := ht j j' h s hs (w, w') (max_le hw hw')
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith

/-- Strands leaving one coupon at two places diverge at a uniform rate. -/
lemma eventually_diverge : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p p',
    p ≠ p' → ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 < x + y →
      ε * (x + y) < ‖x • F.outward s (.inl ⟨c, p⟩) - y • F.outward s (.inl ⟨c, p'⟩)‖ := by
  have key : ∀ c p p', p ≠ p' → ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1,
      x • F.outward s (.inl ⟨c, p⟩) - (1 - x) • F.outward s (.inl ⟨c, p'⟩) ≠ 0 := by
    intro c p p' hpp s hs x hx h0
    rcases hx.1.eq_or_lt with rfl | hx0
    · simp only [zero_smul, sub_zero, one_smul, zero_sub, neg_eq_zero] at h0
      rcases p' with i | j
      · simpa [h0] using (hR s hs).outward_bottom c i
      · simpa [h0] using (hR s hs).outward_top c j
    rcases hx.2.eq_or_lt with rfl | hx1
    · simp only [one_smul, sub_self, zero_smul, sub_zero] at h0
      rcases p with i | j
      · simpa [h0] using (hR s hs).outward_bottom c i
      · simpa [h0] using (hR s hs).outward_top c j
    have h' := sub_eq_zero.1 h0
    have he : ∀ r, x * F.outward s (.inl ⟨c, p⟩) r = (1 - x) * F.outward s (.inl ⟨c, p'⟩) r :=
      fun r => by simpa using congrArg (fun z : Point => z r) h'
    have e1 := he 1
    have e0 := he 0
    have hy : (0 : ℝ) < 1 - x := by linarith
    rcases p with i | j <;> rcases p' with i' | j'
    · refine hpp (congrArg Sum.inl (((hR s hs).order_bottom c).injective ?_))
      rw [← mul_div_mul_left _ _ hx0.ne', mul_neg, e0, e1, ← mul_neg, mul_div_mul_left _ _ hy.ne']
    · nlinarith [(hR s hs).outward_bottom c i, (hR s hs).outward_top c j']
    · nlinarith [(hR s hs).outward_top c j, (hR s hs).outward_bottom c i']
    · refine hpp (congrArg Sum.inr (((hR s hs).order_top c).injective ?_))
      rw [← mul_div_mul_left _ _ hx0.ne', e0, e1, mul_div_mul_left _ _ hy.ne']
  refine eventually_all.2 fun c => ?_
  have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p p', p ≠ p' → ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ y,
      dist y (z.2 • F.outward z.1 (.inl ⟨c, p⟩) - (1 - z.2) • F.outward z.1 (.inl ⟨c, p'⟩)) ≤ ε →
        y ∈ ({0}ᶜ : Set Point) :=
    eventually_all.2 fun p => eventually_all.2 fun p' => eventually_imp_distrib_left.2 fun hpp =>
      eventually_mem_of_isCompact (isCompact_Icc.prod isCompact_Icc)
        ((continuous_snd.smul ((F.continuous_outward _).comp continuous_fst)).sub
          ((continuous_const.sub continuous_snd).smul
            ((F.continuous_outward _).comp continuous_fst))).continuousOn
        isOpen_compl_singleton fun z hz => key c p p' hpp z.1 hz.1 z.2 hz.2
  filter_upwards [h] with ε hε s hs p p' hpp x y hx hy hxy
  by_contra! hle
  refine hε p p' hpp (s, x / (x + y)) ⟨hs, by positivity, ?_⟩ 0 ?_ rfl
  · rw [div_le_one hxy]; linarith
  · have e1 : (1 : ℝ) - x / (x + y) = y / (x + y) := by field_simp; ring
    simp only [dist_zero_left, e1]
    rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_sub, norm_smul, norm_inv,
      Real.norm_of_nonneg hxy.le, inv_mul_le_iff₀ hxy, mul_comm]
    exact hle

end Family

end Strands

end Canon.Skein.RibbonLevel

end

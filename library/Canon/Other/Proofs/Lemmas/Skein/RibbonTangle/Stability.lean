import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.CouponSquare
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Replace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Small changes of tangles in the cube

Replacing the strands of a tangle with flat coupons in the cube by curves and fields that are
close to them with their first derivatives, and that are unchanged at the ends and near the free
ones, gives a tangle in the cube, reached by the straight segment of such replacements.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G : Tangle κ Coupon} {δ : ℝ}

/-- The integers that shift the parameters of a strand without changing its points. -/
def shiftSet (G : Tangle κ Coupon) : G.Strand → Set ℤ :=
  Sum.elim (fun _ => univ) fun _ => {0}

/-- A compact interval of parameters around a period. -/
def window (G : Tangle κ Coupon) : G.Strand → Set ℝ :=
  Sum.elim (fun _ => Icc (-1) 2) fun _ => Icc 0 1

/-- The window consists of parameters. -/
lemma window_subset_domain (G : Tangle κ Coupon) (e : G.Strand) : window G e ⊆ G.domain e := by
  rcases e with i | i
  exacts [subset_univ _, subset_rfl]

/-- The unit interval consists of parameters. -/
lemma unit_subset_window (G : Tangle κ Coupon) (e : G.Strand) :
    Icc (0 : ℝ) 1 ⊆ window G e := by
  rcases e with i | i
  exacts [Icc_subset_Icc (by norm_num) (by norm_num), subset_rfl]

/-- The unit interval consists of parameters. -/
lemma unit_subset_domain (G : Tangle κ Coupon) (e : G.Strand) :
    Icc (0 : ℝ) 1 ⊆ G.domain e :=
  (unit_subset_window G e).trans (window_subset_domain G e)

/-- The window is compact. -/
lemma isCompact_window (G : Tangle κ Coupon) (e : G.Strand) : IsCompact (window G e) := by
  rcases e with i | i <;> exact isCompact_Icc

/-- The window is convex. -/
lemma convex_window (G : Tangle κ Coupon) (e : G.Strand) : Convex ℝ (window G e) := by
  rcases e with i | i <;> exact convex_Icc _ _

/-- Every parameter differs by a shift from one in the unit interval. -/
lemma exists_shift_mem_unit (G : Tangle κ Coupon) (e : G.Strand) {t : ℝ} (ht : t ∈ G.domain e) :
    ∃ k ∈ shiftSet G e, t - (k : ℝ) ∈ Icc (0 : ℝ) 1 := by
  rcases e with i | i
  · exact ⟨⌊t⌋, mem_univ _, sub_nonneg.2 (Int.floor_le t),
      by linarith [Int.lt_floor_add_one t]⟩
  · exact ⟨0, rfl, by simpa [EmbeddedRibbonGraph.domain] using ht⟩

/-- What is periodic on the loops does not see a shift. -/
lemma apply_sub_shift {X : Type*} {g : G.Strand → ℝ → X}
    (hg : ∀ i, Periodic (g (Sum.inl i)) 1) {e : G.Strand} {k : ℤ} (hk : k ∈ shiftSet G e)
    (t : ℝ) : g e (t - k) = g e t := by
  rcases e with i | i
  · simpa using (hg i).sub_int_mul_eq k (x := t)
  · obtain rfl : k = 0 := hk
    simp

/-- Shifts of the parameters of one strand form a group. -/
lemma shiftSet_sub_add {e : G.Strand} {a b c : ℤ} (ha : a ∈ shiftSet G e) (hb : b ∈ shiftSet G e)
    (hc : c ∈ shiftSet G e) : a - b + c ∈ shiftSet G e := by
  rcases e with i | i
  · trivial
  · obtain rfl : a = 0 := ha
    obtain rfl : b = 0 := hb
    obtain rfl : c = 0 := hc
    rfl

/-- Parameters that differ by a shift stand for the same point. -/
lemma sameParam_of_shift {e : G.Strand} {s t : ℝ} {k : ℤ} (hk : k ∈ shiftSet G e)
    (h : t = s + k) : SameParam G (e, s) (e, t) := by
  refine ⟨rfl, ?_⟩
  rcases e with i | i
  · exact Or.inr ⟨i, rfl, k, h⟩
  · obtain rfl : k = 0 := hk
    exact Or.inl (by simpa using h.symm)

/-- Parameters of the same point differ by a shift. -/
lemma SameParam.exists_shift {e e' : G.Strand} {s t : ℝ} (h : SameParam G (e, s) (e', t)) :
    e = e' ∧ ∃ k ∈ shiftSet G e, t = s + k := by
  obtain ⟨rfl, h'⟩ := h
  refine ⟨rfl, ?_⟩
  rcases h' with h' | ⟨i, hi, k, hk⟩
  · refine ⟨0, ?_, by simpa using h'.symm⟩
    rcases e with i | i
    exacts [mem_univ _, rfl]
  · obtain rfl : e = Sum.inl i := hi
    exact ⟨k, mem_univ _, hk⟩

/-- New strands with the ends of the old ones and unchanged near the free ends. -/
structure IsPerturbation (G : Tangle κ Coupon) (p f : G.Strand → ℝ → Space) : Prop where
  smooth : ∀ e, ContDiffOn ℝ ∞ (p e) (G.domain e)
  smooth_field : ∀ e, ContDiffOn ℝ ∞ (f e) (G.domain e)
  periodic : ∀ i, Periodic (p (Sum.inl i)) 1
  periodic_field : ∀ i, Periodic (f (Sum.inl i)) 1
  end_eq : ∀ i (b : Fin 2),
    p (Sum.inr i) ((b : ℕ) : ℝ) = G.curve (Sum.inr i) ((b : ℕ) : ℝ)
  attached : ∀ i (b : Fin 2), ¬IsFreeEnd G i b →
    derivWithin (p (Sum.inr i)) (Icc 0 1) ((b : ℕ) : ℝ) = speed G (Sum.inr i) ((b : ℕ) : ℝ) ∧
      f (Sum.inr i) ((b : ℕ) : ℝ) = framing G (Sum.inr i) ((b : ℕ) : ℝ)
  free_eq : ∃ η > 0, ∀ i (b : Fin 2), IsFreeEnd G i b → ∀ t ∈ Icc (0 : ℝ) 1,
    |t - ((b : ℕ) : ℝ)| < η →
      p (Sum.inr i) t = G.curve (Sum.inr i) t ∧ f (Sum.inr i) t = framing G (Sum.inr i) t

/-- The new strands are within `ε` of the old ones, with velocities and framings. -/
def IsClose (G : Tangle κ Coupon) (ε : ℝ) (p f : G.Strand → ℝ → Space) : Prop :=
  ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, ‖p e t - G.curve e t‖ ≤ ε ∧
    ‖derivWithin (p e) (G.domain e) t - speed G e t‖ ≤ ε ∧ ‖f e t - framing G e t‖ ≤ ε

/-- The velocity of a periodic new loop is periodic. -/
lemma IsPerturbation.periodic_derivWithin {p f : G.Strand → ℝ → Space}
    (h : IsPerturbation G p f) (i : Fin G.numLoops) :
    Periodic (derivWithin (p (Sum.inl i)) (G.domain (Sum.inl i))) 1 := fun t => by
  show derivWithin (p (Sum.inl i)) univ (t + 1) = derivWithin (p (Sum.inl i)) univ t
  rw [derivWithin_univ, ← deriv_comp_add_const, funext (h.periodic i)]

/-- Closeness on one period is closeness at every parameter. -/
lemma IsClose.of_mem_domain {ε : ℝ} {p f : G.Strand → ℝ → Space} (hc : IsClose G ε p f)
    (h : IsPerturbation G p f) (e : G.Strand) {t : ℝ} (ht : t ∈ G.domain e) :
    ‖p e t - G.curve e t‖ ≤ ε ∧
      ‖derivWithin (p e) (G.domain e) t - speed G e t‖ ≤ ε ∧ ‖f e t - framing G e t‖ ≤ ε := by
  obtain ⟨k, hk, hk'⟩ := exists_shift_mem_unit G e ht
  have := hc e _ hk'
  rwa [apply_sub_shift h.periodic hk, apply_sub_shift (periodic_curve G) hk,
    apply_sub_shift (g := fun e => derivWithin (p e) (G.domain e)) h.periodic_derivWithin hk,
    apply_sub_shift (periodic_speed G) hk, apply_sub_shift h.periodic_field hk,
    apply_sub_shift (periodic_framing G) hk] at this

/-- A property of all perturbations that are close enough. -/
def EventuallyClose (G : Tangle κ Coupon)
    (P : (G.Strand → ℝ → Space) → (G.Strand → ℝ → Space) → Prop) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p f, IsPerturbation G p f → IsClose G ε p f → P p f

/-- Close perturbations keep velocity and framing independent. -/
lemma eventuallyClose_independent (G : Tangle κ Coupon) :
    EventuallyClose G fun p f => ∀ e, ∀ t ∈ G.domain e,
      LinearIndependent ℝ ![derivWithin (p e) (G.domain e) t, f e t] := by
  let O : Set (Space × Space) := {q | LinearIndependent ℝ ![q.1, q.2]}
  have hO : IsOpen O := isOpen_setOfPred_linearIndependent.preimage
    (f := fun q : Space × Space => ![q.1, q.2]) (continuous_pi fun j => by fin_cases j <;> fun_prop)
  have key : ∀ e : G.Strand, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p f, IsPerturbation G p f →
      IsClose G ε p f → ∀ t ∈ G.domain e, (derivWithin (p e) (G.domain e) t, f e t) ∈ O := by
    intro e
    obtain ⟨r, hr, hrO⟩ := ((isCompact_window G e).image_of_continuousOn
      (((continuousOn_speed G e).prodMk (contDiffOn_framing G e).continuousOn).mono
        (window_subset_domain G e))).exists_thickening_subset_open hO
      (by rintro _ ⟨t, ht, rfl⟩; exact independent G e (window_subset_domain G e ht))
    filter_upwards [Ioo_mem_nhdsGT hr] with ε hε p f hp hc t ht
    obtain ⟨k, hk, hk'⟩ := exists_shift_mem_unit G e ht
    obtain ⟨-, hd, hf⟩ := hc e _ hk'
    rw [← apply_sub_shift (g := fun e => derivWithin (p e) (G.domain e)) hp.periodic_derivWithin hk,
      ← apply_sub_shift hp.periodic_field hk]
    refine hrO (mem_thickening_iff.2 ⟨_, mem_image_of_mem _ (unit_subset_window G e hk'), ?_⟩)
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    exact ⟨hd.trans_lt hε.2, hf.trans_lt hε.2⟩
  filter_upwards [eventually_all.2 key] with ε hε p f hp hc e t ht
  exact hε e p f hp hc t ht

/-- An estimate of a curve by its tangent line. -/
lemma norm_sub_sub_smul_le_of_derivWithin {D J : Set ℝ} (hJ : Convex ℝ J) (hJD : J ⊆ D)
    {h : ℝ → Space} (hh : DifferentiableOn ℝ h D) {v : Space} {b : ℝ}
    (hb : ∀ u ∈ J, ‖derivWithin h D u - v‖ ≤ b) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    ‖h t - h s - (t - s) • v‖ ≤ b * |t - s| := by
  have h1 := hJ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => h u - u • v) (f' := fun u => derivWithin h D u - v)
    (fun u hu => (((hh u (hJD hu)).hasDerivWithinAt.mono hJD).sub
      ((hasDerivWithinAt_id u J).smul_const v)).congr_deriv (by simp)) hb hs ht
  rw [show h t - h s - (t - s) • v = h t - t • v - (h s - s • v) by module, ← Real.norm_eq_abs]
  exact h1

/-- Close perturbations of one strand are injective on short intervals of parameters. -/
lemma exists_eventuallyClose_local (G : Tangle κ Coupon) (e : G.Strand) :
    ∃ η > 0, η ≤ 1 ∧ EventuallyClose G fun p _ => ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ window G e,
      |t - s| < η → p e s = p e t → s = t := by
  have hsp : ContinuousOn (speed G e) (window G e) :=
    (continuousOn_speed G e).mono (window_subset_domain G e)
  obtain ⟨m, hm, hmle⟩ := (isCompact_window G e).exists_forall_le' hsp.norm (a := 0)
    fun t ht => norm_pos_iff.2 fun h0 => by
      have := (independent G e (window_subset_domain G e ht)).ne_zero 0
      exact this h0
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_window G e).uniformContinuousOn_of_continuous hsp) (m / 4) (by positivity)
  refine ⟨min η 1, lt_min hη one_pos, min_le_right _ _, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show 0 < m / 4 by positivity)]
    with ε hε p f hp hc s hs t ht hst he
  have hsW := unit_subset_window G e hs
  have hsub : uIcc s t ⊆ window G e := (convex_window G e).ordConnected.uIcc_subset hsW ht
  have hb : ∀ u ∈ uIcc s t, ‖derivWithin (p e) (G.domain e) u - speed G e s‖ ≤ m / 2 := by
    intro u hu'
    have h1 := (hc.of_mem_domain hp e (window_subset_domain G e (hsub hu'))).2.1
    have h2 : ‖speed G e u - speed G e s‖ < m / 4 := by
      rw [← dist_eq_norm]
      refine hu _ (hsub hu') _ hsW ?_
      rw [Real.dist_eq]
      exact (abs_sub_left_of_mem_uIcc hu').trans_lt (hst.trans_le (min_le_left _ _))
    calc _ ≤ ‖derivWithin (p e) (G.domain e) u - speed G e u‖ + ‖speed G e u - speed G e s‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ m / 2 := by linarith [hε.2]
  have h := norm_sub_sub_smul_le_of_derivWithin (convex_uIcc s t)
    (hsub.trans (window_subset_domain G e)) ((hp.smooth e).differentiableOn (by simp)) hb
    left_mem_uIcc right_mem_uIcc
  rw [he, sub_self, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs] at h
  by_contra hne
  have hpos : 0 < |t - s| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))
  nlinarith [hmle s hsW]

/-- Close perturbations keep the strands embedded and disjoint. -/
lemma eventuallyClose_injective (G : Tangle κ Coupon) :
    EventuallyClose G fun p _ => ∀ a b : G.Strand × ℝ, a.2 ∈ G.domain a.1 → b.2 ∈ G.domain b.1 →
      p a.1 a.2 = p b.1 b.2 → SameParam G a b := by
  choose η hη hη1 hloc using exists_eventuallyClose_local G
  let K : G.Strand → G.Strand → Set (ℝ × ℝ) := fun e e' => Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∩
    {q | e = e' → ∀ k ∈ shiftSet G e, η e ≤ |q.2 - q.1 - (k : ℝ)|}
  have key : ∀ q : G.Strand × G.Strand, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p f, IsPerturbation G p f →
      IsClose G ε p f → ∀ r ∈ K q.1 q.2, p q.1 r.1 ≠ p q.2 r.2 := by
    rintro ⟨e, e'⟩
    have hK : IsCompact (K e e') := by
      refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
      by_cases he : e = e'
      · simp only [he, forall_true_left, ofPred_forall]
        exact isClosed_iInter fun k => isClosed_iInter fun _ =>
          isClosed_le continuous_const (by fun_prop)
      · simp [he]
    have hcont : ContinuousOn (fun q : ℝ × ℝ => G.curve e q.1 - G.curve e' q.2) (K e e') :=
      ((contDiffOn_curve G e).continuousOn.comp continuousOn_fst fun q hq =>
          unit_subset_domain G e hq.1.1).sub
        ((contDiffOn_curve G e').continuousOn.comp continuousOn_snd fun q hq =>
          unit_subset_domain G e' hq.1.2)
    obtain ⟨ρ, hρ, hρle⟩ := hK.exists_forall_le' hcont.norm (a := 0) fun q hq => by
      refine norm_pos_iff.2 (sub_ne_zero.2 fun he => ?_)
      obtain ⟨rfl, k, hk, hk'⟩ := (sameParam_of_curve_eq G (a := (e, q.1)) (b := (e', q.2))
        (unit_subset_domain G e hq.1.1) (unit_subset_domain G e' hq.1.2) he).exists_shift
      have := hq.2 rfl k hk
      rw [hk', add_sub_cancel_left, sub_self, abs_zero] at this
      linarith [hη e]
    filter_upwards [Ioo_mem_nhdsGT (show 0 < ρ / 3 by positivity)] with ε hε p f hp hc r hr he
    have h1 := (hc e r.1 hr.1.1).1
    have h2 := (hc e' r.2 hr.1.2).1
    have h3 : ‖G.curve e r.1 - G.curve e' r.2‖ ≤
        ‖p e r.1 - G.curve e r.1‖ + ‖p e' r.2 - G.curve e' r.2‖ := by
      rw [show G.curve e r.1 - G.curve e' r.2 =
        (p e' r.2 - G.curve e' r.2) - (p e r.1 - G.curve e r.1) by rw [he]; abel, add_comm]
      exact norm_sub_le _ _
    linarith [hρle r hr, hε.2]
  filter_upwards [eventually_all.2 key, eventually_all.2 hloc] with ε hK hL p f hp hc
  rintro ⟨e, s⟩ ⟨e', t⟩ hs ht he
  obtain ⟨a, ha, ha'⟩ := exists_shift_mem_unit G e hs
  obtain ⟨b, hb, hb'⟩ := exists_shift_mem_unit G e' ht
  have he' : p e (s - a) = p e' (t - b) := by
    rwa [apply_sub_shift hp.periodic ha, apply_sub_shift hp.periodic hb]
  by_cases hk : (s - a, t - b) ∈ K e e'
  · exact absurd he' (hK (e, e') p f hp hc _ hk)
  obtain ⟨rfl, k, hk, hlt⟩ : e = e' ∧ ∃ k ∈ shiftSet G e, |t - b - (s - a) - (k : ℝ)| < η e := by
    by_contra hc'
    refine hk ⟨⟨ha', hb'⟩, fun h k hk => not_lt.1 fun hlt => hc' ⟨h, k, hk, hlt⟩⟩
  have hlt' : |t - b - (k : ℝ) - (s - a)| < η e := by
    rwa [show t - b - (k : ℝ) - (s - a) = t - b - (s - a) - (k : ℝ) by ring]
  have hW : t - b - (k : ℝ) ∈ window G e := by
    rcases e with i | i
    · have := abs_lt.1 hlt'
      constructor <;> linarith [hη1 (Sum.inl i), ha'.1, ha'.2]
    · obtain rfl : k = 0 := hk
      simpa [window] using hb'
  have := hL e p f hp hc _ ha' _ hW hlt' (by rw [apply_sub_shift hp.periodic hk]; exact he')
  exact sameParam_of_shift (shiftSet_sub_add hb ha hk) (by push_cast; linarith)

/-- Near an end at which the height is not stationary, close perturbations stay near the end and
move away from its height in the direction of the velocity. -/
lemma exists_eventuallyClose_end (G : Tangle κ Coupon) (i : Fin G.numEdges) (b : Fin 2)
    (hv : speed G (Sum.inr i) ((b : ℕ) : ℝ) 1 ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ η > 0, EventuallyClose G fun p _ => ∀ t ∈ Icc (0 : ℝ) 1, |t - ((b : ℕ) : ℝ)| < η →
      dist (p (Sum.inr i) t) (G.curve (Sum.inr i) ((b : ℕ) : ℝ)) < r ∧
      (t ≠ ((b : ℕ) : ℝ) → 0 < (p (Sum.inr i) t 1 - G.curve (Sum.inr i) ((b : ℕ) : ℝ) 1) *
        ((t - ((b : ℕ) : ℝ)) * speed G (Sum.inr i) ((b : ℕ) : ℝ) 1)) := by
  set e : G.Strand := Sum.inr i
  set β : ℝ := ((b : ℕ) : ℝ) with hβ
  have hβI : β ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp [hβ]
  set v := speed G e β with hvdef
  obtain ⟨η, hη, hu⟩ := Metric.continuousWithinAt_iff.1
    ((continuousOn_speed G e) β hβI) (|v 1| / 4) (by positivity)
  refine ⟨min η (r / (2 * (‖v‖ + |v 1| + 1))), lt_min hη (by positivity), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show 0 < |v 1| / 4 by positivity)] with ε hε p f hp hc t ht htb
  have hJ : Icc (0 : ℝ) 1 ∩ Metric.ball β η ⊆ G.domain e := inter_subset_left
  have hb' : ∀ u ∈ Icc (0 : ℝ) 1 ∩ Metric.ball β η,
      ‖derivWithin (p e) (G.domain e) u - v‖ ≤ |v 1| / 2 := fun u hu' => by
    have h2 := hu (x := u) hu'.1 hu'.2
    rw [dist_eq_norm] at h2
    calc _ ≤ ‖derivWithin (p e) (G.domain e) u - speed G e u‖ + ‖speed G e u - v‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ |v 1| / 2 := by linarith [(hc e u hu'.1).2.1, hε.2]
  have h := norm_sub_sub_smul_le_of_derivWithin ((convex_Icc _ _).inter (convex_ball β η)) hJ
    ((hp.smooth e).differentiableOn (by simp)) hb' ⟨hβI, mem_ball_self hη⟩
    ⟨ht, by rw [mem_ball, Real.dist_eq]; exact htb.trans_le (min_le_left _ _)⟩
  rw [hp.end_eq i b] at h
  refine ⟨?_, fun hne => ?_⟩
  · rw [dist_eq_norm]
    have h1 : ‖p e t - G.curve e β‖ ≤ (‖v‖ + |v 1| + 1) * |t - β| := by
      calc ‖p e t - G.curve e β‖
          = ‖(p e t - G.curve e β - (t - β) • v) + (t - β) • v‖ := by rw [sub_add_cancel]
        _ ≤ |v 1| / 2 * |t - β| + |t - β| * ‖v‖ := by
            refine (norm_add_le _ _).trans (add_le_add h ?_)
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ _ := by nlinarith [abs_nonneg (t - β), abs_nonneg (v 1), norm_nonneg v]
    refine h1.trans_lt ?_
    have h2 := htb.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h2
    nlinarith [abs_nonneg (t - β), abs_nonneg (v 1), norm_nonneg v]
  · have h1 : |p e t 1 - G.curve e β 1 - (t - β) * v 1| ≤ |v 1| / 2 * |t - β| :=
      le_trans (by simpa using PiLp.norm_apply_le (p e t - G.curve e β - (t - β) • v) 1) h
    have hpos : 0 < |t - β| * |v 1| := mul_pos (abs_pos.2 (sub_ne_zero.2 hne)) (abs_pos.2 hv)
    have h3 : |(p e t 1 - G.curve e β 1 - (t - β) * v 1) * ((t - β) * v 1)| ≤
        (|t - β| * |v 1|) ^ 2 / 2 := by
      rw [abs_mul, abs_mul]
      calc _ ≤ |v 1| / 2 * |t - β| * (|t - β| * |v 1|) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = _ := by ring
    have h4 : ((t - β) * v 1) ^ 2 = (|t - β| * |v 1|) ^ 2 := by
      rw [← abs_mul, sq_abs]
    nlinarith [(abs_le.1 h3).1]

/-- The points covered by the coupons. -/
def couponSet (G : Tangle κ Coupon) : Set Space := ⋃ c, G.coupon c '' Icc (0 : ℝ × ℝ) 1

/-- The coupons cover a closed set. -/
lemma isClosed_couponSet (G : Tangle κ Coupon) : IsClosed (couponSet G) :=
  isClosed_iUnion_of_finite fun c =>
    (isCompact_Icc.image (G.smooth_coupon c).continuous).isClosed

/-- The open cube is open. -/
lemma isOpen_modelBox : IsOpen modelBox := by
  simp only [modelBox, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

/-- The height of a point of a flat coupon lies between those of its two sides. -/
lemma height_mem_of_flat {q : Space} {r h : ℝ} (hh : 0 ≤ h) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1) : flatCoupon q r h p 1 ∈ Icc (q 1) (q 1 + h) := by
  have h0 : (0 : ℝ) ≤ p.2 := hp.1.2
  have h1 : p.2 ≤ (1 : ℝ) := hp.2.2
  have e : flatCoupon q r h p 1 = q 1 + h * p.2 := by
    simp [RibbonExamples.flatCoupon_apply]
  rw [e]
  constructor <;> nlinarith

/-- The middle coordinate is continuous. -/
lemma continuous_apply_one : Continuous fun x : Space => x 1 := by fun_prop

/-- At an attached end an arc leaves the band of its flat coupon: the side and the velocity
determine the sign. -/
lemma exists_attached_data (hflat : HasFlatCoupons G) {i : Fin G.numEdges} {b : Fin 2}
    (hb : ¬IsFreeEnd G i b) :
    ∃ (c : Fin G.numCoupons) (lo hi : ℝ),
      G.curve (Sum.inr i) ((b : ℕ) : ℝ) ∈ G.coupon c '' Icc (0 : ℝ × ℝ) 1 ∧
      (∀ x ∈ G.coupon c '' Icc (0 : ℝ × ℝ) 1, x 1 ∈ Icc lo hi) ∧
      speed G (Sum.inr i) ((b : ℕ) : ℝ) 1 ≠ 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ y : ℝ,
        0 < (y - G.curve (Sum.inr i) ((b : ℕ) : ℝ) 1) *
          ((t - ((b : ℕ) : ℝ)) * speed G (Sum.inr i) ((b : ℕ) : ℝ) 1) → y ∉ Icc lo hi := by
  obtain ⟨⟨c, p⟩, hcp⟩ : ∃ q, G.endpoint (i, b) = Sum.inl q := by
    rcases h : G.endpoint (i, b) with q | k
    exacts [⟨q, rfl⟩, absurd ⟨k, h⟩ hb]
  obtain ⟨-, hdir, hpt, a, e, ha, -, hvel, -⟩ := G.attached i b c p hcp
  obtain ⟨q, r, h, hr, hh, hq⟩ := hflat c
  have hP : (G.label c).portPoint p ∈ Icc (0 : ℝ × ℝ) 1 := CouponLabel.portPoint_mem _ p
  have hv1 : speed G (Sum.inr i) ((b : ℕ) : ℝ) 1 = a * h := by
    have : speed G (Sum.inr i) ((b : ℕ) : ℝ) =
        a • ((r * (0 : ℝ)) • EuclideanSpace.single 0 1 +
          (h * (1 : ℝ)) • (EuclideanSpace.single 1 1 : Space)) := by
      rw [← differential_coupon_of_flat hq hP ((0 : ℝ), (1 : ℝ))]
      exact hvel
    rw [this]
    simp
  have hpos : G.curve (Sum.inr i) ((b : ℕ) : ℝ) 1 = q 1 + h * ((G.label c).portPoint p).2 := by
    show (G.edge i _).proj 1 = _
    rw [hpt, hq _ hP]
    simp [RibbonExamples.flatCoupon_apply]
  refine ⟨c, q 1, q 1 + h, ⟨_, hP, hpt.symm⟩, ?_, ?_, fun t ht y hy hy' => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hq x hx]
    exact height_mem_of_flat hh.le hx
  · rw [hv1]
    refine mul_ne_zero (fun h0 => ?_) hh.ne'
    rw [h0] at ha
    simp at ha
  rw [hv1, hpos] at hy
  have hb2 : b = 0 ∨ b = 1 := by omega
  rcases p with j | j <;>
    simp only [CouponLabel.portPoint, CouponLabel.portEnd, CouponLabel.arrives,
      Sum.elim_inl, Sum.elim_inr] at ha hdir hy <;>
    rcases hb2 with rfl | rfl <;>
    (simp at hdir; simp [hdir] at ha; simp at hy
     have h1 := mul_nonneg (abs_nonneg a) hh.le
     have h2 := mul_nonneg (sub_nonneg.2 hy'.1) (mul_nonneg (sub_nonneg.2 ht.1) h1)
     have h3 := mul_nonneg (sub_nonneg.2 hy'.1) (mul_nonneg (sub_nonneg.2 ht.2) h1)
     have h4 := mul_nonneg (sub_nonneg.2 hy'.2) (mul_nonneg (sub_nonneg.2 ht.1) h1)
     have h5 := mul_nonneg (sub_nonneg.2 hy'.2) (mul_nonneg (sub_nonneg.2 ht.2) h1)
     first
       | rw [abs_of_pos ha] at h1 h2 h3 h4 h5
       | rw [abs_of_neg ha] at h1 h2 h3 h4 h5
     ring_nf at h2 h3 h4 h5 hy
     linarith)

/-- Close perturbations keep the interior of every strand in the cube and off the coupons. -/
lemma eventuallyClose_interior (hG : IsBoxed G δ) (hflat : HasFlatCoupons G) :
    EventuallyClose G fun p _ => ∀ e, ∀ t ∈ interior (G.domain e),
      p e t ∈ modelBox \ couponSet G := by
  have hO : IsOpen (modelBox \ couponSet G) := isOpen_modelBox.sdiff (isClosed_couponSet G)
  have hfar : ∀ (e : G.Strand) (K : Set ℝ), IsCompact K → K ⊆ Icc 0 1 →
      (∀ t ∈ K, G.curve e t ∈ modelBox \ couponSet G) →
      EventuallyClose G fun p _ => ∀ t ∈ K, p e t ∈ modelBox \ couponSet G := by
    intro e K hK hK01 hmem
    obtain ⟨r, hr, hrO⟩ := (hK.image_of_continuousOn ((contDiffOn_curve G e).continuousOn.mono
      (hK01.trans (unit_subset_domain G e)))).exists_thickening_subset_open hO
      (by rintro _ ⟨t, ht, rfl⟩; exact hmem t ht)
    filter_upwards [Ioo_mem_nhdsGT hr] with ε hε p f hp hc t ht
    exact hrO (mem_thickening_iff.2 ⟨_, mem_image_of_mem _ ht,
      by rw [dist_eq_norm]; exact (hc e t (hK01 ht)).1.trans_lt hε.2⟩)
  have hnot : ∀ (i : Fin G.numEdges), ∀ t ∈ Ioo (0 : ℝ) 1,
      G.curve (Sum.inr i) t ∈ modelBox \ couponSet G := fun i t ht =>
    ⟨hG.edge_mem i t ht, by
      simp only [couponSet, mem_iUnion, not_exists]
      exact fun c => G.edge_notMem_coupon i t ht c⟩
  have hends : ∀ q : Fin G.numEdges × Fin 2, ∃ η > 0, EventuallyClose G fun p _ =>
      ∀ t ∈ Ioo (0 : ℝ) 1, |t - ((q.2 : ℕ) : ℝ)| < η →
        p (Sum.inr q.1) t ∈ modelBox \ couponSet G := by
    rintro ⟨i, b⟩
    set β : ℝ := ((b : ℕ) : ℝ) with hβ
    have hne : ∀ t ∈ Ioo (0 : ℝ) 1, t ≠ β := fun t ht h => by
      fin_cases b <;> simp [hβ] at h <;> rw [h] at ht <;> simp at ht
    by_cases hb : IsFreeEnd G i b
    · obtain ⟨hx, hy, hz⟩ := hG.free_mem i b hb
      change |G.curve (Sum.inr i) β 0| < 1 at hx
      change |G.curve (Sum.inr i) β 1| = 1 at hy
      change G.curve (Sum.inr i) β 2 = 0 at hz
      have hv : speed G (Sum.inr i) β 1 ≠ 0 :=
        (hG.collar i β (by fin_cases b <;> simp [hβ]) (by
          show _ ≤ |G.curve (Sum.inr i) β 1|
          linarith [hG.pos])).2.1
      have hr : 0 < min δ (min (1 - |G.curve (Sum.inr i) β 0|) 1) :=
        lt_min hG.pos (lt_min (by linarith) one_pos)
      obtain ⟨η, hη, hev⟩ := exists_eventuallyClose_end G i b hv hr
      refine ⟨η, hη, ?_⟩
      have hid : ∀ t ∈ Ioo (0 : ℝ) 1, |t - β| < η →
          0 < (G.curve (Sum.inr i) t 1 - G.curve (Sum.inr i) β 1) *
            ((t - β) * speed G (Sum.inr i) β 1) := fun t ht htb => by
        obtain ⟨ε, h1, h2⟩ := (hev.and self_mem_nhdsWithin).exists
        exact ((h1 G.curve (framing G)
          ⟨contDiffOn_curve G, contDiffOn_framing G, periodic_curve G, periodic_framing G,
            fun _ _ => rfl, fun i b _ => ⟨(speed_eq_derivWithin G _ _).symm, rfl⟩,
            1, one_pos, fun _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩
          (fun e t _ => by simp [speed_eq_derivWithin, (show 0 ≤ ε from le_of_lt h2)]))
          t (Ioo_subset_Icc_self ht) htb).2 (hne t ht)
      filter_upwards [hev] with ε hε p f hp hc t ht htb
      obtain ⟨hd, hsgn⟩ := hε p f hp hc t (Ioo_subset_Icc_self ht) htb
      have h2 := hid t ht htb
      have h3 := hsgn (hne t ht)
      have hG1 := abs_lt.1 (hG.edge_mem i t ht 1)
      change -1 < G.curve (Sum.inr i) t 1 ∧ G.curve (Sum.inr i) t 1 < 1 at hG1
      rw [dist_eq_norm] at hd
      have hk : ∀ j, |p (Sum.inr i) t j - G.curve (Sum.inr i) β j| <
          min δ (min (1 - |G.curve (Sum.inr i) β 0|) 1) := fun j =>
        lt_of_le_of_lt (by simpa using
          PiLp.norm_apply_le (p (Sum.inr i) t - G.curve (Sum.inr i) β) j) hd
      have m1 := min_le_left δ (min (1 - |G.curve (Sum.inr i) β 0|) 1)
      have m2 := (min_le_right δ (min (1 - |G.curve (Sum.inr i) β 0|) 1)).trans (min_le_left _ _)
      have m3 := (min_le_right δ (min (1 - |G.curve (Sum.inr i) β 0|) 1)).trans (min_le_right _ _)
      have k0 := abs_lt.1 (hk 0)
      have k1 := abs_lt.1 (hk 1)
      have k2 := abs_lt.1 (hk 2)
      rw [hz] at k2
      have hin : -1 < p (Sum.inr i) t 1 ∧ p (Sum.inr i) t 1 < 1 := by
        rcases eq_or_eq_neg_of_abs_eq hy with e | e <;> rw [e] at h2 h3 k1
        · have hw := ((pos_and_pos_or_neg_and_neg_of_mul_pos h2).resolve_left
            fun h => by linarith [h.1]).2
          exact ⟨by linarith [k1.1], by linarith [neg_of_mul_pos_left h3 hw.le]⟩
        · have hw := ((pos_and_pos_or_neg_and_neg_of_mul_pos h2).resolve_right
            fun h => by linarith [h.1]).2
          exact ⟨by linarith [pos_of_mul_pos_left h3 hw.le], by linarith [k1.2]⟩
      refine ⟨fun j => abs_lt.2 ?_, fun hmem => ?_⟩
      · have := abs_nonneg (G.curve (Sum.inr i) β 0)
        have := neg_abs_le (G.curve (Sum.inr i) β 0)
        have := le_abs_self (G.curve (Sum.inr i) β 0)
        fin_cases j
        exacts [⟨by simp; linarith, by simp; linarith⟩, hin, ⟨by simp; linarith, by simp; linarith⟩]
      · simp only [couponSet, mem_iUnion, mem_image] at hmem
        obtain ⟨c, x, hx', hxe⟩ := hmem
        have := (hG.coupon_mem c x hx').2
        rw [hxe] at this
        have h5 := abs_abs_sub_abs_le_abs_sub (p (Sum.inr i) t 1) (G.curve (Sum.inr i) β 1)
        rw [hy] at h5
        linarith [hk 1, neg_abs_le (|p (Sum.inr i) t 1| - 1)]
    · obtain ⟨c, lo, hi, hend, hband, hv, hsgn⟩ := exists_attached_data hflat hb
      let U : Set Space := modelBox ∩
        ⋂ c' ∈ {c' : Fin G.numCoupons | c' ≠ c}, (G.coupon c' '' Icc (0 : ℝ × ℝ) 1)ᶜ
      have hU : IsOpen U := isOpen_modelBox.inter ((Set.toFinite _).isOpen_biInter fun c' _ =>
        (isCompact_Icc.image (G.smooth_coupon c').continuous).isClosed.isOpen_compl)
      have hzU : G.curve (Sum.inr i) β ∈ U := by
        obtain ⟨x, hx, hxe⟩ := hend
        refine ⟨by rw [← hxe]; exact (hG.coupon_mem c x hx).1, mem_iInter₂.2 fun c' hc' => ?_⟩
        rintro ⟨x', hx', hxe'⟩
        have := @G.injOn_coupon (c', x') hx' (c, x) hx (hxe'.trans hxe.symm)
        exact hc' (congrArg Prod.fst this)
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU _ hzU
      obtain ⟨η, hη, hev⟩ := exists_eventuallyClose_end G i b hv hr
      refine ⟨η, hη, ?_⟩
      filter_upwards [hev] with ε hε p f hp hc t ht htb
      obtain ⟨hd, hpos⟩ := hε p f hp hc t (Ioo_subset_Icc_self ht) htb
      have hin := hball hd
      refine ⟨hin.1, fun hmem => ?_⟩
      simp only [couponSet, mem_iUnion] at hmem
      obtain ⟨c', hc'⟩ := hmem
      by_cases h : c' = c
      · subst h
        exact hsgn t (Ioo_subset_Icc_self ht) _ (hpos (hne t ht)) (hband _ hc')
      · exact mem_iInter₂.1 hin.2 c' h hc'
  choose η hη hend using hends
  have hmid : ∀ i : Fin G.numEdges, EventuallyClose G fun p _ =>
      ∀ t ∈ Icc (η (i, 0)) (1 - η (i, 1)), p (Sum.inr i) t ∈ modelBox \ couponSet G := fun i =>
    hfar _ _ isCompact_Icc
      (Icc_subset_Icc (hη _).le (by linarith [hη (i, 1)]))
      fun t ht => hnot i t ⟨lt_of_lt_of_le (hη (i, 0)) ht.1, by linarith [ht.2, hη (i, 1)]⟩
  have hloop : ∀ i : Fin G.numLoops, EventuallyClose G fun p _ =>
      ∀ t ∈ Icc (0 : ℝ) 1, p (Sum.inl i) t ∈ modelBox \ couponSet G := fun i =>
    hfar _ _ isCompact_Icc subset_rfl fun t _ => ⟨(hG.loop_mem i t).1, by
      simp only [couponSet, mem_iUnion, not_exists]
      exact fun c => G.loop_notMem_coupon i t c⟩
  filter_upwards [eventually_all.2 hend, eventually_all.2 hmid, eventually_all.2 hloop]
    with ε he hm hl p f hp hc
  rintro (i | i) t ht
  · obtain ⟨k, hk, hk'⟩ := exists_shift_mem_unit G (Sum.inl i) (t := t) trivial
    rw [← apply_sub_shift hp.periodic hk]
    exact hl i p f hp hc _ hk'
  · have ht' : t ∈ Ioo (0 : ℝ) 1 := by simpa [EmbeddedRibbonGraph.domain] using ht
    by_cases h0 : t < η (i, 0)
    · exact he (i, 0) p f hp hc t ht' (by simpa [abs_of_pos ht'.1] using h0)
    by_cases h1 : 1 - η (i, 1) < t
    · refine he (i, 1) p f hp hc t ht' ?_
      simp [abs_of_neg (sub_neg.2 ht'.2)]
      linarith
    exact hm i p f hp hc t ⟨not_lt.1 h0, not_lt.1 h1⟩

/-- Close perturbations are replacements inside the cube. -/
theorem exists_pos_isReplacement (hG : IsBoxed G δ) (hflat : HasFlatCoupons G) :
    ∃ ε > 0, ∀ p f, IsPerturbation G p f → IsClose G ε p f → IsReplacement G p f ∧
      ∀ e, ∀ t ∈ interior (G.domain e), p e t ∈ modelBox := by
  obtain ⟨ε, ⟨⟨h1, h2⟩, h3⟩, hε⟩ := ((((eventuallyClose_independent G).and
    (eventuallyClose_injective G)).and (eventuallyClose_interior hG hflat)).and
      self_mem_nhdsWithin).exists
  refine ⟨ε, hε, fun p f hp hc => ⟨⟨hp.smooth, hp.smooth_field, hp.periodic, hp.periodic_field,
    h1 p f hp hc, h2 p f hp hc, fun e t ht c hm => (h3 p f hp hc e t ht).2
      (mem_iUnion.2 ⟨c, hm⟩), hp.end_eq, hp.attached⟩, fun e t ht => (h3 p f hp hc e t ht).1⟩⟩

/-- The segment between the strands and a perturbation consists of perturbations. -/
lemma IsPerturbation.blend {p f : G.Strand → ℝ → Space} (h : IsPerturbation G p f) (σ : ℝ) :
    IsPerturbation G (blendCurve G p σ) (blendField G f σ) where
  smooth e := (contDiffOn_curve G e).add
    (((h.smooth e).sub (contDiffOn_curve G e)).const_smul σ)
  smooth_field e := (contDiffOn_framing G e).add
    (((h.smooth_field e).sub (contDiffOn_framing G e)).const_smul σ)
  periodic i t := by simp only [blendCurve, h.periodic i t, periodic_curve G i t]
  periodic_field i t := by simp only [blendField, h.periodic_field i t, periodic_framing G i t]
  end_eq i b := by simp [blendCurve, h.end_eq i b]
  attached i b hb := by
    obtain ⟨hd, hf⟩ := h.attached i b hb
    refine ⟨?_, by simp [blendField, hf]⟩
    have hβ : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
    have h1 := (contDiffOn_curve G (Sum.inr i)).differentiableOn (by simp) _ hβ
    have h2 := (h.smooth (Sum.inr i)).differentiableOn (by simp) _ hβ
    have h12 := (h1.hasDerivWithinAt.fun_add
      ((h2.hasDerivWithinAt.fun_sub h1.hasDerivWithinAt).fun_const_smul σ)).derivWithin
        (uniqueDiffOn_Icc zero_lt_one _ hβ)
    refine h12.trans ?_
    rw [← speed_eq_derivWithin]
    show _ + σ • (derivWithin (p (Sum.inr i)) (Icc 0 1) _ - _) = _
    rw [hd, sub_self, smul_zero, add_zero]
  free_eq := by
    obtain ⟨η, hη, hfix⟩ := h.free_eq
    refine ⟨η, hη, fun i b hb t ht htb => ?_⟩
    obtain ⟨h1, h2⟩ := hfix i b hb t ht htb
    simp [blendCurve, blendField, h1, h2]

/-- The velocity on the segment between the strands and a perturbation. -/
lemma IsPerturbation.derivWithin_blend {p f : G.Strand → ℝ → Space} (h : IsPerturbation G p f)
    (σ : ℝ) (e : G.Strand) {t : ℝ} (ht : t ∈ G.domain e) :
    derivWithin (blendCurve G p σ e) (G.domain e) t =
      speed G e t + σ • (derivWithin (p e) (G.domain e) t - speed G e t) := by
  have h1 := (contDiffOn_curve G e).differentiableOn (by simp) t ht
  have h2 := (h.smooth e).differentiableOn (by simp) t ht
  rw [speed_eq_derivWithin]
  exact (h1.hasDerivWithinAt.fun_add
    ((h2.hasDerivWithinAt.fun_sub h1.hasDerivWithinAt).fun_const_smul σ)).derivWithin
      (uniqueDiffOn_domain G e t ht)

/-- The segment to a close perturbation stays close. -/
lemma IsClose.blend {ε : ℝ} {p f : G.Strand → ℝ → Space} (hc : IsClose G ε p f)
    (h : IsPerturbation G p f) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    IsClose G ε (blendCurve G p σ) (blendField G f σ) := by
  intro e t ht
  obtain ⟨h1, h2, h3⟩ := hc e t ht
  have key : ∀ x : Space, ‖x‖ ≤ ε → ‖σ • x‖ ≤ ε := fun x hx => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ.1]
    exact (mul_le_of_le_one_left (norm_nonneg x) hσ.2).trans hx
  refine ⟨by simpa [blendCurve] using key _ h1, ?_, by simpa [blendField] using key _ h3⟩
  rw [h.derivWithin_blend σ e (unit_subset_domain G e ht), add_sub_cancel_left]
  exact key _ h2

/-- A replacement inside the cube that is unchanged near the free ends is boxed. -/
lemma exists_isBoxed_replace (hG : IsBoxed G δ) {p f : G.Strand → ℝ → Space}
    (h : IsReplacement G p f) (hp : IsPerturbation G p f)
    (hmem : ∀ e, ∀ t ∈ interior (G.domain e), p e t ∈ modelBox) :
    ∃ δ' > 0, IsBoxed (replace G p f h) δ' := by
  classical
  obtain ⟨η, hη, hfix⟩ := hp.free_eq
  let K : G.Strand → Set ℝ := fun e => Icc (0 : ℝ) 1 \
    Sum.elim (fun _ => ∅) (fun i => ⋃ b ∈ {b : Fin 2 | IsFreeEnd G i b},
      Metric.ball ((b : ℕ) : ℝ) η) e
  have hopen : ∀ e : G.Strand, IsOpen (Sum.elim (fun _ => (∅ : Set ℝ))
      (fun i => ⋃ b ∈ {b : Fin 2 | IsFreeEnd G i b}, Metric.ball ((b : ℕ) : ℝ) η) e) := by
    rintro (i | i)
    exacts [isOpen_empty, isOpen_biUnion fun _ _ => Metric.isOpen_ball]
  have hK : ∀ e, IsCompact (K e) := fun e => isCompact_Icc.diff (hopen e)
  have hKpos : ∀ e, ∀ t ∈ K e, |p e t 1| < 1 := by
    rintro (i | i) t ht
    · exact hmem (Sum.inl i) t (by simp [EmbeddedRibbonGraph.domain]) 1
    rcases ht.1.1.eq_or_lt with h0 | h0
    · subst h0
      by_cases hb : IsFreeEnd G i 0
      · exact absurd (mem_biUnion (x := (0 : Fin 2)) hb (by simpa using hη)) ht.2
      · have he := h.end_eq i 0
        obtain ⟨⟨c, q⟩, hq⟩ : ∃ q, G.endpoint (i, 0) = Sum.inl q := by
          rcases hh : G.endpoint (i, 0) with q | k
          exacts [⟨q, rfl⟩, absurd ⟨k, hh⟩ hb]
        simp only [Fin.val_zero, Nat.cast_zero] at he
        rw [he]
        obtain ⟨x, hx, hxe⟩ : G.curve (Sum.inr i) 0 ∈ G.coupon c '' Icc (0 : ℝ × ℝ) 1 :=
          ⟨_, CouponLabel.portPoint_mem (G.label c) q, by
            simpa [EmbeddedRibbonGraph.curve, EmbeddedRibbonGraph.band] using
              (G.attached i 0 c q hq).2.2.1.symm⟩
        rw [← hxe]
        exact (hG.coupon_mem c x hx).1 1
    rcases ht.1.2.eq_or_lt with h1 | h1
    · subst h1
      by_cases hb : IsFreeEnd G i 1
      · exact absurd (mem_biUnion (x := (1 : Fin 2)) hb (by simpa using hη)) ht.2
      · have he := h.end_eq i 1
        obtain ⟨⟨c, q⟩, hq⟩ : ∃ q, G.endpoint (i, 1) = Sum.inl q := by
          rcases hh : G.endpoint (i, 1) with q | k
          exacts [⟨q, rfl⟩, absurd ⟨k, hh⟩ hb]
        simp only [Fin.val_one, Nat.cast_one] at he
        rw [he]
        obtain ⟨x, hx, hxe⟩ : G.curve (Sum.inr i) 1 ∈ G.coupon c '' Icc (0 : ℝ × ℝ) 1 :=
          ⟨_, CouponLabel.portPoint_mem (G.label c) q, by
            simpa [EmbeddedRibbonGraph.curve, EmbeddedRibbonGraph.band] using
              (G.attached i 1 c q hq).2.2.1.symm⟩
        rw [← hxe]
        exact (hG.coupon_mem c x hx).1 1
    exact hmem (Sum.inr i) t (by simp [EmbeddedRibbonGraph.domain, h0, h1]) 1
  have hev : ∀ e, ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ t ∈ K e, |p e t 1| < 1 - d := fun e =>
    eventually_lt_one_sub (hK e) (continuous_apply_one.comp_continuousOn
      (((h.smooth e).continuousOn).mono (sdiff_subset.trans (unit_subset_domain G e)))).abs
      (hKpos e)
  obtain ⟨d, hd, hd0, hdδ⟩ :=
    ((eventually_all.2 hev).and (Ioo_mem_nhdsGT hG.pos)).exists
  refine ⟨d, hd0, hd0, fun i t => ?_, fun c q hq => ⟨(hG.coupon_mem c q hq).1,
    (hG.coupon_mem c q hq).2.trans_le (by linarith)⟩,
    fun i t ht => hmem (Sum.inr i) t
      (by rwa [show G.domain (Sum.inr i) = Icc 0 1 from rfl, interior_Icc]),
    fun i b hb => ?_, fun i t ht hle => ?_⟩
  · refine ⟨hmem (Sum.inl i) t (show t ∈ interior (univ : Set ℝ) by simp), ?_⟩
    obtain ⟨k, hk, hk'⟩ := exists_shift_mem_unit G (Sum.inl i) (t := t) trivial
    show |p (Sum.inl i) t 1| < _
    rw [← apply_sub_shift h.periodic hk]
    exact hd (Sum.inl i) _ ⟨hk', fun hm => (hm : (t - (k : ℝ)) ∈ (∅ : Set ℝ))⟩
  · show |p (Sum.inr i) _ 0| < 1 ∧ |p (Sum.inr i) _ 1| = 1 ∧ p (Sum.inr i) _ 2 = 0
    rw [h.end_eq i b]
    exact hG.free_mem i b hb
  · change 1 - d ≤ |p (Sum.inr i) t 1| at hle
    obtain ⟨b, hb, htb⟩ : ∃ b, IsFreeEnd G i b ∧ |t - ((b : ℕ) : ℝ)| < η := by
      by_contra hno
      push Not at hno
      refine absurd (hd (Sum.inr i) t ⟨ht, fun hm => ?_⟩) (not_lt.2 hle)
      obtain ⟨b, hb, hlt⟩ := mem_iUnion₂.1
        (show t ∈ ⋃ b ∈ {b : Fin 2 | IsFreeEnd G i b}, Metric.ball ((b : ℕ) : ℝ) η from hm)
      rw [Metric.mem_ball, Real.dist_eq] at hlt
      exact absurd hlt (not_lt.2 (hno b hb))
    obtain ⟨hpe, hfe⟩ := hfix i b hb t ht htb
    obtain ⟨hz, hv, hF⟩ := hG.collar i t ht (by
      show _ ≤ |G.curve (Sum.inr i) t 1|
      rw [← hpe]
      linarith)
    have hspeed : speed (replace G p f h) (Sum.inr i) t = speed G (Sum.inr i) t := by
      rw [speed_eq_derivWithin, speed_eq_derivWithin]
      refine Filter.EventuallyEq.derivWithin_eq ?_ hpe
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt (f := fun u : ℝ => |u - ((b : ℕ) : ℝ)|) (by fun_prop)
          continuous_const).mem_nhds htb)] with u hu hub
      exact (hfix i b hb u hu hub).1
    refine ⟨?_, ?_, ?_⟩
    · show p (Sum.inr i) t 2 = 0
      rw [hpe]
      exact hz
    · show speed (replace G p f h) (Sum.inr i) t 1 ≠ 0
      rw [hspeed]
      exact hv
    · constructor
      · show f (Sum.inr i) t 2 = 0
        rw [hfe]
        exact hF.1
      · show 0 < speed (replace G p f h) (Sum.inr i) t 0 * f (Sum.inr i) t 1 -
          speed (replace G p f h) (Sum.inr i) t 1 * f (Sum.inr i) t 0
        rw [hspeed, hfe]
        exact hF.2

/-- Perturbations that are close enough give boxed tangles reached by a motion. -/
theorem exists_pos_motion (hG : IsBoxed G δ) (hflat : HasFlatCoupons G) :
    ∃ ε > 0, ∀ p f, IsPerturbation G p f → IsClose G ε p f →
      ∃ h : IsReplacement G p f, Nonempty (Motion G (replace G p f h)) ∧
        ∃ δ' > 0, IsBoxed (replace G p f h) δ' := by
  obtain ⟨ε, hε, hrep⟩ := exists_pos_isReplacement hG hflat
  refine ⟨ε, hε, fun p f hp hc => ?_⟩
  obtain ⟨h, hmem⟩ := hrep p f hp hc
  refine ⟨h, ⟨motionOfBlend h (fun σ hσ => (hrep _ _ (hp.blend σ) (hc.blend hp hσ)).1)
    (fun c q hq => (hG.coupon_mem c q hq).1)
    (fun σ hσ => (hrep _ _ (hp.blend σ) (hc.blend hp hσ)).2) hp.free_eq⟩,
    exists_isBoxed_replace hG h hp hmem⟩

end Canon.Skein.RibbonTangle

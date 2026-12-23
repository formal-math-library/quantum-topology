import Canon.Other.Proofs.Lemmas.Skein.Bigon.PairTangle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Shapes of the local configurations

A pair of graphs over the first coordinate, a U-shaped arc with both ends on one edge, and an oval.
The conditions on each shape are preserved by linear interpolation, so two curves of one shape are
joined by an isotopy.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.Skein.Bigon

open StripCurve

variable {bl bt : ℝ}

/-- The curve over the graph of `f`, at height `g`. -/
def graphCurve (f g : ℝ → ℝ) : StripCurve := ⟨id, f, g⟩

/-- Two graphs that form a local configuration: in the window up to `x = 3/4`, then at their
final positions. -/
structure IsGraphPair (bl bt : ℝ) (f g : Fin 2 → ℝ → ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (f i) ∧ ContDiff ℝ ∞ (g i)
  window : ∀ i, ∀ t ∈ Icc (0 : ℝ) (3 / 4), g i t ∈ Ioo (1 / 4 : ℝ) (3 / 4)
  position : ∀ t ∈ Ioc (3 / 4 : ℝ) 1, f 0 t = -(1 / 4) ∧ f 1 t = 1 / 4
  height : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, g i t ∈ Ioo (0 : ℝ) 1
  start : g 0 0 ≠ g 1 0
  finish : g 0 1 = bl ∧ g 1 1 = bt
  apart : ∀ t ∈ Icc (0 : ℝ) (3 / 4), f 0 t ≠ f 1 t ∨ g 0 t ≠ g 1 t

namespace IsGraphPair

variable {f g : Fin 2 → ℝ → ℝ}

lemma isArc (h : IsGraphPair bl bt f g) (i : Fin 2) : (graphCurve (f i) (g i)).IsArc where
  smooth := ⟨contDiff_id, (h.smooth i).1, (h.smooth i).2⟩
  ends b := by cases b <;> simp [graphCurve, endTime]
  interior _ ht := ht
  height t ht := h.height i t ht
  transverse b := by simp [graphCurve]
  regular _ _ := .inl (by simp [graphCurve])
  injective _ _ _ _ e := congrArg Prod.fst e
  ends_ne e := by simp [graphCurve, endTime] at e

lemma areDisjoint (h : IsGraphPair bl bt f g) (hne : bl ≠ bt) :
    AreDisjoint (graphCurve (f 0) (g 0)) (graphCurve (f 1) (g 1)) where
  coord_ne s hs t _ e := by
    simp only [coord, graphCurve, id_eq, Prod.mk.injEq] at e
    obtain ⟨rfl, e2, e3⟩ := e
    rcases le_or_gt s (3 / 4) with h' | h'
    · rcases h.apart s ⟨hs.1, h'⟩ with h'' | h''
      exacts [h'' e2, h'' e3]
    · obtain ⟨e4, e5⟩ := h.position s ⟨h', hs.2⟩
      rw [e4, e5] at e2
      norm_num at e2
  ends_ne c c' e := by
    cases c <;> cases c' <;> simp only [graphCurve, endTime, cond_false, cond_true, id_eq] at e ⊢
    · exact h.start
    · simp at e
    · simp at e
    · rw [h.finish.1, h.finish.2]; exact hne

lemma isPairPart (h : IsGraphPair bl bt f g) (hne : bl ≠ bt) :
    IsPairPart bl bt (fun i : Fin 0 => i.elim0) fun i => graphCurve (f i) (g i) where
  isStripTangle :=
    { loops := fun i => i.elim0
      arcs := h.isArc
      loops_ne := fun i => i.elim0
      loop_arc_ne := fun i => i.elim0
      arcs_disjoint := fun i j hij => by
        fin_cases i <;> fin_cases j
        exacts [absurd rfl hij, h.areDisjoint hne, (h.areDisjoint hne).symm, absurd rfl hij] }
  loop_zone i := i.elim0
  arc_zone i t ht := by
    refine ⟨?_, fun e => ?_, fun e => ?_⟩
    · rcases le_or_gt t (3 / 4) with h' | h'
      · exact .inl ⟨h', h.window i t ⟨ht.1, h'⟩⟩
      · refine .inr ?_
        obtain ⟨e0, e1⟩ := h.position t ⟨h', ht.2⟩
        fin_cases i <;> simp [coord, graphCurve, e0, e1]
    · simp only [coord, graphCurve, id_eq] at e ⊢
      subst e
      exact h.window i 0 ⟨le_rfl, by norm_num⟩
    · simp only [coord, graphCurve, id_eq] at e ⊢
      subst e
      fin_cases i
      exacts [.inl h.finish.1, .inr h.finish.2]

lemma mix {f' g' : Fin 2 → ℝ → ℝ} (h : IsGraphPair bl bt f g) (h' : IsGraphPair bl bt f' g')
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hd : ∀ t ∈ Icc (0 : ℝ) (3 / 4), (f 0 t < f 1 t ∧ f' 0 t < f' 1 t) ∨
      (g 0 t < g 1 t ∧ g' 0 t ≤ g' 1 t))
    (hs : (g 0 0 < g 1 0 ∧ g' 0 0 < g' 1 0) ∨ (g 1 0 < g 0 0 ∧ g' 1 0 < g' 0 0)) :
    IsGraphPair bl bt (fun i t => (1 - p) * f i t + p * f' i t)
      fun i t => (1 - p) * g i t + p * g' i t where
  smooth i := ⟨(contDiff_const.mul (h.smooth i).1).add (contDiff_const.mul (h'.smooth i).1),
    (contDiff_const.mul (h.smooth i).2).add (contDiff_const.mul (h'.smooth i).2)⟩
  window i t ht := convex_Ioo _ _ (h.window i t ht) (h'.window i t ht) (sub_nonneg.2 hp.2.le)
    hp.1.le (by ring)
  position t ht := by
    obtain ⟨e0, e1⟩ := h.position t ht
    obtain ⟨e0', e1'⟩ := h'.position t ht
    simp only [e0, e1, e0', e1']
    constructor <;> ring
  height i t ht := convex_Ioo _ _ (h.height i t ht) (h'.height i t ht) (sub_nonneg.2 hp.2.le)
    hp.1.le (by ring)
  start := by
    rcases hs with ⟨a, b⟩ | ⟨a, b⟩
    exacts [(convex_lt hp a b).ne, (convex_lt hp a b).ne']
  finish := by
    rw [h.finish.1, h.finish.2, h'.finish.1, h'.finish.2]
    constructor <;> ring
  apart t ht := by
    rcases hd t ht with ⟨a, b⟩ | ⟨a, b⟩
    · exact .inl (convex_lt hp a b).ne
    · refine .inr (ne_of_lt ?_)
      exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left a (sub_pos.2 hp.2))
        (mul_le_mul_of_nonneg_left b hp.1.le)

end IsGraphPair

/-- The arc which at time `t` has the parameter `s = 2 t - 1` on three functions. -/
def uCurve (ξ η ζ : ℝ → ℝ) : StripCurve :=
  ⟨fun t => ξ (2 * t - 1), fun t => η (2 * t - 1), fun t => ζ (2 * t - 1)⟩

lemma two_mul_sub_one_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 2 * t - 1 ∈ Icc (-1 : ℝ) 1 :=
  ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- A U shape with both ends at `x = e`: the position along the strip does not decrease and does
increase for `|s| ≤ a`, and outside this the position across moves towards the ends. -/
structure IsUShape (a σ e : ℝ) (ξ η ζ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ξ ∧ ContDiff ℝ ∞ η ∧ ContDiff ℝ ∞ ζ
  ends : ξ (-1) = e ∧ ξ 1 = e
  interior : ∀ s ∈ Ioo (-1 : ℝ) 1, ξ s ∈ Ioo (0 : ℝ) 1
  height : ∀ s ∈ Icc (-1 : ℝ) 1, ζ s ∈ Ioo (0 : ℝ) 1
  deriv_nonneg : ∀ s ∈ Icc (-1 : ℝ) 1, 0 ≤ deriv η s
  deriv_pos : ∀ s, |s| ≤ a → 0 < deriv η s
  deriv_side : ∀ s ∈ Icc (-1 : ℝ) 1, a ≤ |s| → 0 < σ * (s * deriv ξ s)

namespace IsUShape

variable {a σ e : ℝ} {ξ η ζ : ℝ → ℝ}

lemma isArc (h : IsUShape a σ e ξ η ζ) (ha : a ∈ Ioo (0 : ℝ) 1) (he : e = 0 ∨ e = 1)
    (hζ : ζ (-1) ≠ ζ 1) : (uCurve ξ η ζ).IsArc := by
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 2 * t - 1) 2 t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
  have hc : ContDiff ℝ ∞ fun t : ℝ => 2 * t - 1 := by fun_prop
  have dd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ∀ t,
      deriv (fun t => f (2 * t - 1)) t = deriv f (2 * t - 1) * 2 := fun hf t =>
    ((hf.differentiable (by simp) _).hasDerivAt.comp t (hl t)).deriv
  have dne : ∀ s ∈ Icc (-1 : ℝ) 1, a ≤ |s| → deriv ξ s ≠ 0 := fun s hs h' e0 => by
    have := h.deriv_side s hs h'
    simp [e0] at this
  refine
    { smooth := ⟨h.smooth.1.comp hc, h.smooth.2.1.comp hc, h.smooth.2.2.comp hc⟩
      ends := fun b => ?_
      interior := fun t ht => h.interior _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
      height := fun t ht => h.height _ (two_mul_sub_one_mem ht)
      transverse := fun b => ?_
      regular := fun t ht => ?_
      injective := fun s hs t ht e' => ?_
      ends_ne := fun _ => ?_ }
  · cases b <;> norm_num [uCurve, endTime, h.ends.1, h.ends.2, he]
  · show deriv (fun t => ξ (2 * t - 1)) (endTime b) ≠ 0
    rw [dd h.smooth.1]
    refine mul_ne_zero (dne _ (two_mul_sub_one_mem (endTime_mem b)) ?_) two_ne_zero
    cases b <;> norm_num [endTime] <;> linarith [ha.2]
  · show deriv (fun t => ξ (2 * t - 1)) t ≠ 0 ∨ deriv (fun t => η (2 * t - 1)) t ≠ 0
    rw [dd h.smooth.1, dd h.smooth.2.1]
    rcases le_total |2 * t - 1| a with h' | h'
    · exact .inr (mul_ne_zero (h.deriv_pos _ h').ne' two_ne_zero)
    · exact .inl (mul_ne_zero (dne _ (two_mul_sub_one_mem ht) h') two_ne_zero)
  · simp only [coord, uCurve, Prod.mk.injEq] at e'
    have hmono : MonotoneOn η (Icc (-1) 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _) h.smooth.2.1.continuous.continuousOn
        (h.smooth.2.1.differentiable (by simp)).differentiableOn
        fun x hx => h.deriv_nonneg x (interior_subset hx)
    have key : ∀ u v : ℝ, u ∈ Icc (-1 : ℝ) 1 → v ∈ Icc (-1 : ℝ) 1 → u < v → η u = η v →
        ξ u ≠ ξ v := by
      intro u v hu hv huv eη
      have flat : ∀ w ∈ Ioo u v, ¬|w| ≤ a := fun w hw h' => by
        refine (h.deriv_pos w h').ne' ?_
        have : η =ᶠ[nhds w] fun _ => η u := by
          filter_upwards [Ioo_mem_nhds hw.1 hw.2] with z hz
          have hz' : z ∈ Icc (-1 : ℝ) 1 := ⟨hu.1.trans hz.1.le, hz.2.le.trans hv.2⟩
          exact le_antisymm ((hmono hz' hv hz.2.le).trans eη.ge) (hmono hu hz' hz.1.le)
        rw [this.deriv_eq, deriv_const]
      have hsub : _root_.interior (Icc u v) ⊆ Icc (-1 : ℝ) 1 := fun w hw =>
        ⟨hu.1.trans (interior_subset hw).1, (interior_subset hw).2.trans hv.2⟩
      have hside : (∀ w ∈ Ioo u v, a < w) ∨ ∀ w ∈ Ioo u v, w < -a := by
        by_contra hn
        push Not at hn
        obtain ⟨⟨w, hw, h1⟩, z, hz, h2⟩ := hn
        have h3 : a < |w| := not_le.1 (flat w hw)
        have h4 : a < |z| := not_le.1 (flat z hz)
        rcases abs_cases w with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases abs_cases z with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
          try linarith [ha.1]
        exact flat 0 ⟨by linarith [hw.1, ha.1], by linarith [hz.2, ha.1]⟩ (by simp [ha.1.le])
      have hsmul : StrictMonoOn (fun w => σ * ξ w) (Icc u v) ∨
          StrictAntiOn (fun w => σ * ξ w) (Icc u v) := by
        have hd : ∀ w, deriv (fun w => σ * ξ w) w = σ * deriv ξ w := fun w =>
          ((h.smooth.1.differentiable (by simp) w).hasDerivAt.const_mul σ).deriv
        have hcon : ContinuousOn (fun w => σ * ξ w) (Icc u v) :=
          (continuous_const.mul h.smooth.1.continuous).continuousOn
        rcases hside with hs' | hs'
        · refine .inl (strictMonoOn_of_deriv_pos (convex_Icc _ _) hcon fun w hw => ?_)
          rw [interior_Icc] at hw
          have hw1 := hs' w hw
          have := h.deriv_side w (hsub (by rwa [interior_Icc])) (hw1.le.trans (le_abs_self w))
          rw [hd]
          nlinarith [ha.1]
        · refine .inr (strictAntiOn_of_deriv_neg (convex_Icc _ _) hcon fun w hw => ?_)
          rw [interior_Icc] at hw
          have hw1 := hs' w hw
          have := h.deriv_side w (hsub (by rwa [interior_Icc]))
            (le_trans (by linarith) (neg_le_abs w))
          rw [hd]
          nlinarith [ha.1]
      intro eξ
      rcases hsmul with hm | hm <;>
        linarith [hm (left_mem_Icc.2 huv.le) (right_mem_Icc.2 huv.le) huv, congrArg (σ * ·) eξ]
    rcases lt_trichotomy s t with h' | h' | h'
    · exact absurd e'.1 (key _ _ (two_mul_sub_one_mem hs) (two_mul_sub_one_mem ht) (by linarith)
        e'.2.1)
    · exact h'
    · exact absurd e'.1.symm (key _ _ (two_mul_sub_one_mem ht) (two_mul_sub_one_mem hs)
          (by linarith)
        e'.2.1.symm)
  · norm_num [uCurve, endTime]
    exact hζ

lemma mix {ξ' η' ζ' : ℝ → ℝ} (h : IsUShape a σ e ξ η ζ) (h' : IsUShape a σ e ξ' η' ζ') {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) :
    IsUShape a σ e (fun s => (1 - p) * ξ s + p * ξ' s) (fun s => (1 - p) * η s + p * η' s)
      fun s => (1 - p) * ζ s + p * ζ' s := by
  have dd : ∀ {f g : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ∀ s,
      deriv (fun s => (1 - p) * f s + p * g s) s = (1 - p) * deriv f s + p * deriv g s :=
    fun hf hg s => (((hf.differentiable (by simp) s).hasDerivAt.const_mul (1 - p)).add
      ((hg.differentiable (by simp) s).hasDerivAt.const_mul p)).deriv
  have c : ∀ {f g : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun s => (1 - p) * f s + p * g s :=
    fun hf hg => (contDiff_const.mul hf).add (contDiff_const.mul hg)
  have q := sub_pos.2 hp.2
  refine ⟨⟨c h.smooth.1 h'.smooth.1, c h.smooth.2.1 h'.smooth.2.1, c h.smooth.2.2 h'.smooth.2.2⟩,
    ⟨by rw [h.ends.1, h'.ends.1]; ring, by rw [h.ends.2, h'.ends.2]; ring⟩,
    fun s hs => convex_Ioo _ _ (h.interior s hs) (h'.interior s hs) q.le hp.1.le (by ring),
    fun s hs => convex_Ioo _ _ (h.height s hs) (h'.height s hs) q.le hp.1.le (by ring),
    fun s hs => ?_, fun s hs => ?_, fun s hs hs' => ?_⟩
  · rw [dd h.smooth.2.1 h'.smooth.2.1]
    exact add_nonneg (mul_nonneg q.le (h.deriv_nonneg s hs))
      (mul_nonneg hp.1.le (h'.deriv_nonneg s hs))
  · rw [dd h.smooth.2.1 h'.smooth.2.1]
    exact add_pos (mul_pos q (h.deriv_pos s hs)) (mul_pos hp.1 (h'.deriv_pos s hs))
  · rw [dd h.smooth.1 h'.smooth.1]
    nlinarith [mul_pos q (h.deriv_side s hs hs'), mul_pos hp.1 (h'.deriv_side s hs hs')]

end IsUShape

/-- A cap at the left edge, below `x = 1/4`, its end at time `1` lower. -/
structure IsCap (ξ η ζ : ℝ → ℝ) : Prop where
  shape : IsUShape (1 / 64) (-1) 0 ξ η ζ
  near : ∀ s ∈ Icc (-1 : ℝ) 1, ξ s < 1 / 4 ∧ ζ s ∈ Ioo (1 / 4 : ℝ) (3 / 4)
  falls : ζ 1 < ζ (-1)

lemma IsCap.mix {ξ η ζ ξ' η' ζ' : ℝ → ℝ} (h : IsCap ξ η ζ) (h' : IsCap ξ' η' ζ') {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) :
    IsCap (fun s => (1 - p) * ξ s + p * ξ' s) (fun s => (1 - p) * η s + p * η' s)
      fun s => (1 - p) * ζ s + p * ζ' s :=
  ⟨h.shape.mix h'.shape hp, fun s hs =>
    ⟨convex_Iio (1 / 4 : ℝ) (h.near s hs).1 (h'.near s hs).1 (sub_nonneg.2 hp.2.le) hp.1.le
      (by ring),
    convex_Ioo _ _ (h.near s hs).2 (h'.near s hs).2 (sub_nonneg.2 hp.2.le) hp.1.le (by ring)⟩,
    convex_lt hp h.falls h'.falls⟩

/-- A turnback arc from the right edge at the lower to the right edge at the upper position. -/
structure IsTurn (bl bt : ℝ) (ξ η ζ : ℝ → ℝ) : Prop where
  shape : IsUShape (1 / 192) 1 1 ξ η ζ
  window : ∀ s, |s| < 1 / 16 → ξ s ≤ 3 / 4 ∧ ζ s ∈ Ioo (1 / 4 : ℝ) (3 / 4)
  position : ∀ s, 1 / 16 ≤ s → η s = 1 / 4 ∧ η (-s) = -(1 / 4)
  finish : ζ (-1) = bl ∧ ζ 1 = bt

lemma IsTurn.mix {ξ η ζ ξ' η' ζ' : ℝ → ℝ} (h : IsTurn bl bt ξ η ζ) (h' : IsTurn bl bt ξ' η' ζ')
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    IsTurn bl bt (fun s => (1 - p) * ξ s + p * ξ' s) (fun s => (1 - p) * η s + p * η' s)
      fun s => (1 - p) * ζ s + p * ζ' s := by
  refine ⟨h.shape.mix h'.shape hp, fun s hs =>
    ⟨convex_Iic (3 / 4 : ℝ) (h.window s hs).1 (h'.window s hs).1 (sub_nonneg.2 hp.2.le) hp.1.le
      (by ring),
    convex_Ioo _ _ (h.window s hs).2 (h'.window s hs).2 (sub_nonneg.2 hp.2.le) hp.1.le (by ring)⟩,
    fun s hs => ?_, ?_⟩
  · rw [(h.position s hs).1, (h'.position s hs).1, (h.position s hs).2, (h'.position s hs).2]
    constructor <;> ring
  · rw [h.finish.1, h.finish.2, h'.finish.1, h'.finish.2]
    constructor <;> ring

namespace IsCap

variable {ξ η ζ : ℝ → ℝ}

lemma isArc (h : IsCap ξ η ζ) : (uCurve ξ η ζ).IsArc :=
  h.shape.isArc ⟨by norm_num, by norm_num⟩ (.inl rfl) h.falls.ne'

lemma inZone (h : IsCap ξ η ζ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    InZone bl bt ((uCurve ξ η ζ).coord t) := by
  obtain ⟨h1, h2⟩ := h.near _ (two_mul_sub_one_mem ht)
  exact ⟨.inl ⟨by simp only [coord, uCurve]; linarith, h2⟩, fun _ => h2,
    fun e => by simp only [coord, uCurve] at e; linarith⟩

end IsCap

namespace IsTurn

variable {ξ η ζ : ℝ → ℝ}

lemma isArc (h : IsTurn bl bt ξ η ζ) (hne : bl ≠ bt) : (uCurve ξ η ζ).IsArc :=
  h.shape.isArc ⟨by norm_num, by norm_num⟩ (.inr rfl) (by rw [h.finish.1, h.finish.2]; exact hne)

lemma inZone (h : IsTurn bl bt ξ η ζ) (h0 : ∀ s ∈ Icc (-1 : ℝ) 1, 0 < ξ s) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : InZone bl bt ((uCurve ξ η ζ).coord t) := by
  have hs := two_mul_sub_one_mem ht
  refine ⟨?_, fun e => absurd e (h0 _ hs).ne', fun e => ?_⟩
  · rcases lt_or_ge |2 * t - 1| (1 / 16) with h' | h'
    · exact .inl (h.window _ h')
    · refine .inr ?_
      show |η (2 * t - 1)| = 1 / 4
      rcases le_total 0 (2 * t - 1) with h'' | h''
      · rw [abs_of_nonneg h''] at h'
        rw [(h.position _ h').1]; norm_num
      · rw [abs_of_nonpos h''] at h'
        rw [← neg_neg (2 * t - 1), (h.position _ h').2]; norm_num
  · simp only [coord, uCurve] at e ⊢
    rcases eq_or_lt_of_le hs.1 with e' | e'
    · exact .inl (by rw [← e', h.finish.1])
    rcases eq_or_lt_of_le hs.2 with e'' | e''
    · exact .inr (by rw [e'', h.finish.2])
    · exact absurd e (h.shape.interior _ ⟨e', e''⟩).2.ne

lemma pos (h : IsTurn bl bt ξ η ζ) : ∀ s ∈ Icc (-1 : ℝ) 1, 0 < ξ s := fun s hs => by
  rcases eq_or_lt_of_le hs.1 with e | e
  · rw [← e, h.shape.ends.1]; exact one_pos
  rcases eq_or_lt_of_le hs.2 with e' | e'
  · rw [e', h.shape.ends.2]; exact one_pos
  · exact (h.shape.interior s ⟨e, e'⟩).1

lemma isPairPart (h : IsTurn bl bt ξ η ζ) (hne : bl ≠ bt) :
    IsPairPart bl bt (fun i : Fin 0 => i.elim0) fun _ : Fin 1 => uCurve ξ η ζ where
  isStripTangle :=
    { loops := fun i => i.elim0
      arcs := fun _ => h.isArc hne
      loops_ne := fun i => i.elim0
      loop_arc_ne := fun i => i.elim0
      arcs_disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij }
  loop_zone i := i.elim0
  arc_zone _ _ ht := h.inZone h.pos ht

end IsTurn

/-- A cap next to a turnback to the right of `x = 1/4`. -/
lemma isPairPart_cap_turn {ξ η ζ ξ' η' ζ' : ℝ → ℝ} (h : IsCap ξ η ζ)
    (h' : IsTurn bl bt ξ' η' ζ') (hne : bl ≠ bt) (hr : ∀ s ∈ Icc (-1 : ℝ) 1, 1 / 4 ≤ ξ' s) :
    IsPairPart bl bt (fun i : Fin 0 => i.elim0) ![uCurve ξ η ζ, uCurve ξ' η' ζ'] := by
  have hd : AreDisjoint (uCurve ξ η ζ) (uCurve ξ' η' ζ') :=
    ⟨fun s hs t ht e => by
      have e0 : ξ (2 * s - 1) = ξ' (2 * t - 1) := congrArg Prod.fst e
      linarith [(h.near _ (two_mul_sub_one_mem hs)).1, hr _ (two_mul_sub_one_mem ht)],
    fun c c' e => by
      cases c <;> cases c' <;> norm_num [uCurve, endTime] at e <;>
        norm_num [h.shape.ends.1, h.shape.ends.2, h'.shape.ends.1, h'.shape.ends.2] at e⟩
  refine ⟨⟨fun i => i.elim0, fun i => ?_, fun i => i.elim0, fun i => i.elim0, fun i j hij => ?_⟩,
    fun i => i.elim0, fun i t ht => ?_⟩
  · fin_cases i
    exacts [h.isArc, h'.isArc hne]
  · fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, hd, hd.symm, absurd rfl hij]
  · fin_cases i
    exacts [h.inZone ht, h'.inZone h'.pos ht]

/-! ### Ovals -/

/-- The closed curve over an oval with centre `(c, 0)`. -/
def ovalCurve (c ρ : ℝ) (g ζ : ℝ → ℝ) : StripCurve :=
  ⟨fun t => c - ρ * Real.cos (2 * Real.pi * t), fun t => g (Real.sin (2 * Real.pi * t)),
    fun t => ζ (Real.sin (2 * Real.pi * t))⟩

/-- The conditions on an oval left of `x = 1/4`, in the window. -/
structure IsOval (c ρ : ℝ) (g ζ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ ζ
  radius : 0 < ρ ∧ ρ < c ∧ c + ρ < 1 / 4
  sign : ∀ s ∈ Icc (-1 : ℝ) 1, s ≠ 0 → 0 < s * g s
  slope : 0 < deriv g 0
  window : ∀ s ∈ Icc (-1 : ℝ) 1, ζ s ∈ Ioo (1 / 4 : ℝ) (3 / 4)

namespace IsOval

open Real (cos sin)

variable {c ρ : ℝ} {g ζ : ℝ → ℝ}

lemma x_mem (h : IsOval c ρ g ζ) (t : ℝ) :
    (ovalCurve c ρ g ζ).x t ∈ Ioo (0 : ℝ) (1 / 4) := by
  obtain ⟨h1, h2, h3⟩ := h.radius
  have h4 := mul_le_mul_of_nonneg_left (Real.cos_le_one (2 * Real.pi * t)) h1.le
  have h5 := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (2 * Real.pi * t)) h1.le
  simp only [ovalCurve, mem_Ioo]
  constructor <;> linarith

lemma sin_mem (t : ℝ) : sin t ∈ Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_sin t, Real.sin_le_one t⟩

lemma isLoop (h : IsOval c ρ g ζ) : (ovalCurve c ρ g ζ).IsLoop where
  smooth := ⟨contDiff_const.sub (contDiff_const.mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))),
    h.smooth.1.comp (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)),
    h.smooth.2.comp (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))⟩
  periodic t := by simp [coord, ovalCurve, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
  mem t := by
    have hx := h.x_mem t
    have hz := h.window _ (sin_mem (2 * Real.pi * t))
    exact ⟨⟨hx.1, hx.2.trans (by norm_num)⟩, lt_trans (by norm_num) hz.1,
      lt_trans hz.2 (by norm_num)⟩
  regular t := by
    have hθ : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    rcases eq_or_ne (sin (2 * Real.pi * t)) 0 with k | k
    · refine .inr ?_
      have hg : HasDerivAt g (deriv g 0) (sin (2 * Real.pi * t)) := by
        rw [k]; exact (h.smooth.1.differentiable (by simp) 0).hasDerivAt
      have hd : HasDerivAt (fun t => g (sin (2 * Real.pi * t)))
          (deriv g 0 * (cos (2 * Real.pi * t) * (2 * Real.pi))) t :=
        hg.comp_of_eq t ((Real.hasDerivAt_sin _).comp t hθ) rfl
      show deriv (fun t => g (sin (2 * Real.pi * t))) t ≠ 0
      rw [hd.deriv]
      refine mul_ne_zero h.slope.ne' (mul_ne_zero (fun hc => ?_) (by positivity))
      nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)]
    · refine .inl ?_
      have hd : HasDerivAt (fun t => c - ρ * cos (2 * Real.pi * t))
          (-(ρ * (-sin (2 * Real.pi * t) * (2 * Real.pi)))) t :=
        (((Real.hasDerivAt_cos _).comp t hθ).const_mul ρ).const_sub c
      show deriv (fun t => c - ρ * cos (2 * Real.pi * t)) t ≠ 0
      rw [hd.deriv]
      simp [h.radius.1.ne', k, Real.pi_ne_zero]
  injective s t e := by
    simp only [coord, ovalCurve, Prod.mk.injEq, sub_right_inj] at e
    obtain ⟨e1, e2, -⟩ := e
    have hc := mul_left_cancel₀ h.radius.1.ne' e1
    have hs : sin (2 * Real.pi * s) = sin (2 * Real.pi * t) := by
      have hsq : sin (2 * Real.pi * s) ^ 2 = sin (2 * Real.pi * t) ^ 2 := by
        rw [Real.sin_sq, Real.sin_sq, hc]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e3 | e3
      · exact e3
      · rcases eq_or_ne (sin (2 * Real.pi * t)) 0 with k | k
        · rw [e3, k, neg_zero]
        · have h1 := h.sign _ (sin_mem (2 * Real.pi * t)) k
          have h2 := h.sign _ (sin_mem (2 * Real.pi * s)) (by rw [e3]; simpa using k)
          rw [e2, e3] at h2
          linarith
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
    refine ⟨-k, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
    push_cast
    linarith

lemma mix {c' ρ' : ℝ} {g' ζ' : ℝ → ℝ} (h : IsOval c ρ g ζ) (h' : IsOval c' ρ' g' ζ') {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) :
    IsOval ((1 - p) * c + p * c') ((1 - p) * ρ + p * ρ') (fun s => (1 - p) * g s + p * g' s)
      fun s => (1 - p) * ζ s + p * ζ' s := by
  obtain ⟨r1, r2, r3⟩ := h.radius
  obtain ⟨r1', r2', r3'⟩ := h'.radius
  have q := sub_pos.2 hp.2
  refine ⟨⟨(contDiff_const.mul h.smooth.1).add (contDiff_const.mul h'.smooth.1),
      (contDiff_const.mul h.smooth.2).add (contDiff_const.mul h'.smooth.2)⟩,
    ⟨add_pos (mul_pos q r1) (mul_pos hp.1 r1'), convex_lt hp r2 r2', ?_⟩,
    fun s hs hs' => ?_, ?_,
    fun s hs => convex_Ioo _ _ (h.window s hs) (h'.window s hs) q.le hp.1.le (by ring)⟩
  · have := convex_lt hp r3 r3'
    linarith
  · nlinarith [mul_pos q (h.sign s hs hs'), mul_pos hp.1 (h'.sign s hs hs')]
  · have hd : HasDerivAt (fun s => (1 - p) * g s + p * g' s) _ 0 :=
      ((h.smooth.1.differentiable (by simp) 0).hasDerivAt.const_mul (1 - p)).add
        ((h'.smooth.1.differentiable (by simp) 0).hasDerivAt.const_mul p)
    rw [hd.deriv]
    exact add_pos (mul_pos q h.slope) (mul_pos hp.1 h'.slope)

lemma isPairPart (h : IsOval c ρ g ζ) {ξ η ζ' : ℝ → ℝ} (h' : IsTurn bl bt ξ η ζ') (hne : bl ≠ bt)
    (hr : ∀ s ∈ Icc (-1 : ℝ) 1, 1 / 4 ≤ ξ s) :
    IsPairPart bl bt (fun _ : Fin 1 => ovalCurve c ρ g ζ) fun _ : Fin 1 => uCurve ξ η ζ' where
  isStripTangle :=
    { loops := fun _ => h.isLoop
      arcs := fun _ => h'.isArc hne
      loops_ne := fun i j hij => absurd (Subsingleton.elim i j) hij
      loop_arc_ne := fun _ _ s t ht e => by
        have e0 : (ovalCurve c ρ g ζ).x s = ξ (2 * t - 1) := congrArg Prod.fst e
        linarith [(h.x_mem s).2, hr _ (two_mul_sub_one_mem ht)]
      arcs_disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij }
  loop_zone _ t := by
    have hx := h.x_mem t
    have hz := h.window _ (sin_mem (2 * Real.pi * t))
    exact ⟨.inl ⟨hx.2.le.trans (by norm_num), hz⟩, fun e => absurd e hx.1.ne',
      fun e => absurd e (hx.2.trans (by norm_num)).ne⟩
  arc_zone _ _ ht := h'.inZone h'.pos ht

end IsOval

end Canon.Skein.Bigon

end

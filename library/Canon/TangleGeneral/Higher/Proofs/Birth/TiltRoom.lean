import Canon.Lemmas.TangleGeneral.SpanTilt

/-!
# Room for the tilt of a span

Let a family of functions rise at both ends of a span, which lies in a wider one with the values at
its ends inside two levels and the critical values in it between them.  Then the values on the wider
span lie between those at its ends, so a flattening by the slope which the tilt of the span adds
times the length of the wider span over the distances of these values from the levels gives the
tilt room inside the levels.

## Main definitions

* `TangleGeneral.Higher.IsTiltRoom g P Q A B bot top`: the hypotheses.
* `TangleGeneral.Higher.tiltFlattening`: the flattening which makes the room.

## Main results

* `TangleGeneral.Higher.IsTiltRoom.value_mem`: the values on the span.
* `TangleGeneral.Higher.IsTiltRoom.abs_rise_le`: the room.
* `TangleGeneral.Higher.IsTiltRoom.deriv_pos_of_level`: levels which only rose still only rise.
-/

open Set
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {E : Type*}

/-- The flattening which gives the tilt room between the two levels. -/
def tiltFlattening (g : ℝ × E → ℝ) (P Q A B bot top : E → ℝ) (w : E) : ℝ :=
  spanTiltRate g P Q w * (B w - A w) *
    ((g (A w, w) - bot w)⁻¹ + (top w - g (B w, w))⁻¹)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A family rising at both ends of a span inside a wider one `[A, B]`, with the values at the ends
of that inside two levels and the critical values in it between them. -/
structure IsTiltRoom (g : ℝ × E → ℝ) (P Q A B bot top : E → ℝ) : Prop
    extends IsRisingSpan g P Q where
  /-- The left end of the wider span moves smoothly. -/
  contDiff_outer_left : ContDiff ℝ ∞ A
  /-- The right end of the wider span moves smoothly. -/
  contDiff_outer_right : ContDiff ℝ ∞ B
  /-- The wider span starts first. -/
  outer_left : ∀ w, A w ≤ P w
  /-- The wider span ends last. -/
  outer_right : ∀ w, Q w ≤ B w
  /-- The lower level moves smoothly. -/
  contDiff_bot : ContDiff ℝ ∞ bot
  /-- The upper level moves smoothly. -/
  contDiff_top : ContDiff ℝ ∞ top
  /-- The start is above the lower level. -/
  bot_lt : ∀ w, bot w < g (A w, w)
  /-- The end is below the upper level. -/
  lt_top : ∀ w, g (B w, w) < top w
  /-- The end is not below the start. -/
  le_ends : ∀ w, g (A w, w) ≤ g (B w, w)
  /-- The critical values lie between the values at the ends. -/
  window : ∀ w, ∀ X ∈ Ioo (A w) (B w), deriv (fun Y ↦ g (Y, w)) X = 0 →
    g (X, w) ∈ Icc (g (A w, w)) (g (B w, w))

namespace IsTiltRoom

variable {g : ℝ × E → ℝ} {P Q A B bot top : E → ℝ} (h : IsTiltRoom g P Q A B bot top)
include h

/-- The wider span is one. -/
theorem outer_lt (w : E) : A w < B w :=
  (h.outer_left w).trans_lt ((h.lt w).trans_le (h.outer_right w))

/-- **The values on the wider span** lie between those at its ends. -/
theorem value_mem {w : E} {X : ℝ} (hX : X ∈ Icc (A w) (B w)) :
    g (X, w) ∈ Icc (g (A w, w)) (g (B w, w)) := by
  have hc : ContinuousOn (fun Y ↦ g (Y, w)) (Icc (A w) (B w)) :=
    (h.contDiff_slice w).continuous.continuousOn
  have hne : (Icc (A w) (B w)).Nonempty := nonempty_Icc.2 (h.outer_lt w).le
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn hne hc
  obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hc
  have hext : ∀ {c}, c ∈ Icc (A w) (B w) → IsExtrOn (fun Y ↦ g (Y, w)) (Icc (A w) (B w)) c →
      g (c, w) ∈ Icc (g (A w, w)) (g (B w, w)) := fun {c} hc' he ↦ by
    rcases hc'.1.eq_or_lt with rfl | h₁
    · exact left_mem_Icc.2 (h.le_ends w)
    rcases hc'.2.eq_or_lt with e | h₂
    · rw [e]
      exact right_mem_Icc.2 (h.le_ends w)
    · exact h.window w c ⟨h₁, h₂⟩ (he.isLocalExtr (Icc_mem_nhds h₁ h₂)).deriv_eq_zero
  exact ⟨(hext ha hmin.isExtr).1.trans (hmin hX), (hmax hX).trans (hext hb hmax.isExtr).2⟩

/-- The values on the span lie inside the levels. -/
theorem value_mem_levels {w : E} {X : ℝ} (hX : X ∈ Icc (A w) (B w)) :
    g (X, w) ∈ Ioo (bot w) (top w) :=
  ⟨(h.bot_lt w).trans_le (h.value_mem hX).1, (h.value_mem hX).2.trans_lt (h.lt_top w)⟩

/-- The flattening is not negative. -/
theorem tiltFlattening_nonneg (w : E) : 0 ≤ tiltFlattening g P Q A B bot top w :=
  mul_nonneg (mul_nonneg (spanTiltRate_nonneg g P Q w) (sub_nonneg.2 (h.outer_lt w).le))
    (add_nonneg (inv_nonneg.2 (sub_nonneg.2 (h.bot_lt w).le))
      (inv_nonneg.2 (sub_nonneg.2 (h.lt_top w).le)))

/-- **The room**: on the span the rise is at most the flattening times either distance of the value
from the levels. -/
theorem abs_rise_le {w : E} {X : ℝ} (hX : X ∈ Icc (A w) (B w)) :
    |spanTiltRate g P Q w * (X - spanInflection g w)| ≤
        tiltFlattening g P Q A B bot top w * (g (X, w) - bot w) ∧
      |spanTiltRate g P Q w * (X - spanInflection g w)| ≤
        tiltFlattening g P Q A B bot top w * (top w - g (X, w)) := by
  have hb := spanTiltRate_nonneg g P Q w
  have hlen := sub_pos.2 (h.outer_lt w)
  have hbot := sub_pos.2 (h.bot_lt w)
  have htop := sub_pos.2 (h.lt_top w)
  obtain ⟨hg₀, hg₁⟩ := h.value_mem hX
  have hle : |spanTiltRate g P Q w * (X - spanInflection g w)| ≤
      spanTiltRate g P Q w * (B w - A w) := by
    rw [abs_mul, abs_of_nonneg hb]
    by_cases hw : iteratedDeriv 2 (fun X ↦ g (X, w)) (P w) < 0 ∧
        0 < iteratedDeriv 2 (fun X ↦ g (X, w)) (Q w)
    · obtain ⟨hc₀, hc₁⟩ := (h.spanInflection_spec hw).1
      exact mul_le_mul_of_nonneg_left (abs_le.2
        ⟨by linarith [hX.1, h.outer_right w], by linarith [hX.2, h.outer_left w]⟩) hb
    · simp [spanTiltRate, if_neg hw]
  have hR : 0 ≤ spanTiltRate g P Q w * (B w - A w) := mul_nonneg hb hlen.le
  constructor
  · refine hle.trans ?_
    rw [tiltFlattening, mul_assoc _ (_ + _)]
    refine le_mul_of_one_le_right hR ?_
    rw [add_mul]
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (inv_nonneg.2 htop.le) (by linarith))
    rw [inv_mul_eq_div, one_le_div hbot]
    linarith
  · refine hle.trans ?_
    rw [tiltFlattening, mul_assoc _ (_ + _)]
    refine le_mul_of_one_le_right hR ?_
    rw [add_mul]
    refine le_add_of_nonneg_of_le (mul_nonneg (inv_nonneg.2 hbot.le) (by linarith)) ?_
    rw [inv_mul_eq_div, one_le_div htop]
    linarith

variable [FiniteDimensional ℝ E]

/-- The flattening is smooth. -/
theorem contDiff_tiltFlattening : ContDiff ℝ ∞ (tiltFlattening g P Q A B bot top) := by
  have hP : ContDiff ℝ ∞ fun w ↦ g (A w, w) :=
    h.smooth.comp (h.contDiff_outer_left.prodMk contDiff_id)
  have hQ : ContDiff ℝ ∞ fun w ↦ g (B w, w) :=
    h.smooth.comp (h.contDiff_outer_right.prodMk contDiff_id)
  exact (h.contDiff_spanTiltRate.mul (h.contDiff_outer_right.sub h.contDiff_outer_left)).mul
    (((hP.sub h.contDiff_bot).inv fun w ↦ (sub_pos.2 (h.bot_lt w)).ne').add
      ((h.contDiff_top.sub hQ).inv fun w ↦ (sub_pos.2 (h.lt_top w)).ne'))

omit [FiniteDimensional ℝ E] in
/-- **Levels which only rose still only rise**: a level taken only rising on the span is taken
only rising at every stage of the tilt. -/
theorem deriv_pos_of_level {w : E} {X τ : ℝ} (hτ : 0 ≤ τ) (hX : X ∈ Icc (P w) (Q w))
    {L : Set ℝ} (hrise : ∀ v ∈ L, ∀ Y ∈ Icc (P w) (Q w), g (Y, w) = v →
      0 < deriv (fun Z ↦ g (Z, w)) Y)
    (hL : spanTilted g P Q (X, w, τ) ∈ L) :
    0 < deriv (fun Y ↦ spanTilted g P Q (Y, w, τ)) X := by
  by_contra! hle
  obtain ⟨-, c₁, c₂, hc₁, hc, hc₂, e₁, e₂, hv⟩ := h.exists_criticalValues hτ hX hle
  exact Set.disjoint_left.1 (CobordismLow.Sites.disjoint_Icc_criticalValues
    ((h.contDiff_slice w).of_le (WithTop.coe_le_coe.2 le_top)) (fun Y ↦ h.third Y w) hc e₁ e₂
    (show Icc c₁ c₂ ⊆ Icc (P w) (Q w) from Icc_subset_Icc hc₁.le hc₂.le) hrise) hL hv

end IsTiltRoom

end TangleGeneral.Higher

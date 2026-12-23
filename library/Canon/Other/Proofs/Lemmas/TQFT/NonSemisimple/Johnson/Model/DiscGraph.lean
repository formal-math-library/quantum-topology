import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Disc
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Legs

/-!
# The model graph in the charts round its legs

The chart round a right leg or round the left leg of the pair meets the model graph in its axis
only.

## Main definitions

* `Canon.JohnsonModel.IsLegChart`: the charts round legs.

## Main results

* `Canon.JohnsonModel.discChart_mem_graph_iff`
* `Canon.JohnsonModel.exists_axisTime`, `Canon.JohnsonModel.exists_strand_discChart`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology

namespace Canon.JohnsonModel

open HandlebodyProfile
open StandardSurface (Space holeAbscissa holeEdge arcMiddle arcRadius arcStretch arcBand arcPoint
  arcPlane arcAbscissa rim)

variable {g k : ℕ} {s : Bool}

variable {l : Layout} {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
  (C : Colouring l κ) (B : Boxes C Coupon)

/-- Which charts meet the model graph in their axis only: those round right legs and the one round
the left leg of the pair. -/
def IsLegChart (l : Layout) (k : ℕ) (s : Bool) : Prop :=
  k < l.genus ∧ (s = true → k = l.pair)

lemma discShrink_axis {p : Space} :
    discShrink l.genus p 0 = 0 ∧ discShrink l.genus p 1 = 0 ↔ p 0 = 0 ∧ p 1 = 0 := by
  simp [discShrink, (discScale_pos l.genus (p 0) (p 1)).ne']

/-- The heights of a chart are in the span of its hole in the spine. -/
lemma inSpan_discAbscissa (s : Bool) (z : ℝ) :
    l.InSpan k false (discAbscissa k s z) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_discAbscissa k s z)
  have hc := Layout.three_le_holeAbscissa k
  rcases lt_trichotomy k l.pair with h' | h' | h'
  · exact .inl ⟨h', by linarith [(Layout.lowerTop_mem false).2],
      by linarith [(Layout.loopTop_mem k false).1]⟩
  · refine .inr (.inl ⟨h', by linarith [(Layout.lowerTop_mem false).2], ?_⟩)
    have e : holeAbscissa k = holeAbscissa l.pair := by rw [h']
    linarith [(l.upperBottom_mem false).1]
  · exact .inr (.inr ⟨h', by linarith [(l.upperTop_mem false).2,
      Layout.holeAbscissa_add_three_le h'], by linarith [(Layout.loopTop_mem k false).1]⟩)

/-- The leg of the chart passes through its axis. -/
lemma discPlace_axis (h : IsLegChart l k s) {q : Space} (h0 : q 0 = 0) (h1 : q 1 = 0) :
    discPlace l.genus k s q = place l false (l.leg k (!s) (discAbscissa k s (q 2)))
      (discAbscissa k s (q 2)) := by
  have hd := abs_discAbscissa k s (q 2)
  have hw : window (discAbscissa k s (q 2) - holeAbscissa k) = 1 := window_of_abs_le hd.le
  cases s with
  | false =>
    ext i
    fin_cases i <;> simp [discPlace, place, h0, h1, Layout.leg, StandardSurface.sign,
      l.rightLeg_of_window (i := k) (hd.le.trans (by norm_num)), Layout.rightPath, hw]
  | true =>
    obtain rfl := h.2 rfl
    ext i
    fin_cases i <;> simp [discPlace, place, h0, h1, Layout.leg, StandardSurface.sign,
      Layout.leftLeg, hw]

/-- Of the arcs only the leg of the chart passes through it, in the axis. -/
lemma abscissa_of_mem_chart (h : IsLegChart l k s) {i : ℕ} {m : Bool} {X y : ℝ}
    (hi : i < l.genus) (hX : l.IsSpot i m X y) (hy : |y - holeAbscissa k| < 1 / 2)
    (hsign : 0 < -StandardSurface.sign s * X) (hleg : X = l.leftLeg i y ∨ X = l.rightLeg i y) :
    X = -StandardSurface.sign s * arcMiddle l.genus k y := by
  have h3 : -(3 / 10) ≤ y := by linarith [(abs_lt.1 hy).1, Layout.three_le_holeAbscissa k]
  have hw : window (y - holeAbscissa k) = 1 := window_of_abs_le hy.le
  have hleft : l.leftLeg i y < 0 := by linarith [l.leftLeg_lt hi fun _ => h3]
  have hright : i ≠ k → l.rightLeg i y < 0 := fun hik => by
    rw [l.rightLeg_of_swing_zero]
    · linarith [l.base_lt hi (s := true) fun _ => h3]
    · obtain ⟨h1, h2⟩ := abs_lt.1 hy
      rcases lt_or_gt_of_ne hik with h' | h'
      · exact le_abs.2 (.inl (by linarith [Layout.holeAbscissa_add_three_le h']))
      · exact le_abs.2 (.inr (by linarith [Layout.holeAbscissa_add_three_le h']))
  cases s with
  | false =>
    simp only [StandardSurface.sign, Bool.false_eq_true, if_false, neg_neg, one_mul] at hsign ⊢
    rcases hleg with rfl | rfl
    · linarith
    · obtain rfl : i = k := by_contra fun hik => by linarith [hright hik]
      simp [l.rightLeg_of_window (i := i) (hy.le.trans (by norm_num)), Layout.rightPath, hw]
  | true =>
    simp only [StandardSurface.sign, if_true, neg_one_mul] at hsign ⊢
    obtain ⟨hk, hp⟩ := h
    obtain rfl := hp rfl
    obtain ⟨h1, h2⟩ := abs_lt.1 hy
    obtain rfl : i = l.pair := by
      rcases hX.span with ⟨hlt, -, b⟩ | ⟨he, -⟩ | ⟨hgt, a, -⟩
      · linarith [Layout.holeAbscissa_add_three_le hlt, (Layout.loopTop_mem i m).2]
      · exact he
      · linarith [(l.upperTop_mem m).1]
    rcases hleg with rfl | rfl
    · simp [Layout.leftLeg, hw]
    · rw [l.rightLeg_of_window (hy.le.trans (by norm_num))] at hsign
      linarith [(l.rightPath_mem hi (h := y)).1]

/-- The model graph meets a chart round one of its legs in the axis only. -/
theorem discChart_mem_graph_iff (h : IsLegChart l k s) (p : Space) :
    discChart l.genus k s p ∈ (graph C B).1.image ↔ p 0 = 0 ∧ p 1 = 0 := by
  obtain ⟨hk, hsk⟩ := h
  set q := discShrink l.genus p with hq
  set y := discAbscissa k s (q 2)
  have hy : |y - holeAbscissa k| < 1 / 2 := abs_discAbscissa k s _
  obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
  have hc3 := Layout.three_le_holeAbscissa k
  constructor
  · intro hp
    obtain ⟨hR, hY0, hY1, hS⟩ := disc_bounds_shrink hk s p
    have hcp0 : discChart l.genus k s p 0 = -StandardSurface.sign s * (arcMiddle l.genus k y +
        arcRadius l.genus k y * q 0) := rfl
    have hcp1 : discChart l.genus k s p 1 = y := rfl
    have habs : |discChart l.genus k s p 0| < l.centre - 1 := by
      rw [hcp0, abs_mul, abs_of_pos hY0,
        show |-StandardSurface.sign s| = 1 by cases s <;> simp [StandardSurface.sign], one_mul]
      unfold Layout.centre
      linarith
    simp only [EmbeddedRibbonGraph.image, mem_union, mem_iUnion, mem_image] at hp
    rcases hp with ⟨e | e, t, ht, he⟩ | ⟨c, z, hz, he⟩
    · change ring l e t = discChart l.genus k s p at he
      obtain ⟨hr1, hr2⟩ := abs_le.1 (ring_one_mem l e t)
      rw [he, hcp1] at hr1 hr2
      rcases lt_trichotomy (e : Fin l.genus).1 k with h' | h' | h'
      · linarith [Layout.holeAbscissa_add_three_le h']
      · rw [h'] at hr1; linarith
      · linarith [Layout.holeAbscissa_add_three_le h']
    · change arcCore C (arcOf C B e) t = discChart l.genus k s p at he
      rcases arc_cases (arcOf C B e) with ⟨i, m, hi⟩ | ⟨j, hj⟩
      · obtain ⟨X, y', hX, sX⟩ := arcPath_spot hi (arcCore_mem C _ ht)
        have hpl : place l m X y' = discChart l.genus k s p := hX.symm.trans he
        obtain rfl : y' = y := by
          have := congrArg (fun q => q 1) hpl
          simpa [hcp1] using this
        have hX0 : (bif m then 2 * l.centre - X else X) = discChart l.genus k s p 0 := by
          rw [← hpl, place_zero]
        have hm : m = false := by
          cases m
          · rfl
          · exfalso
            simp only [cond_true] at hX0
            obtain ⟨a1, a2⟩ := abs_lt.1 habs
            obtain ⟨b1, b2⟩ := abs_lt.1 sX.abs_lt_centre
            linarith
        subst hm
        simp only [cond_false] at hX0
        have hz0 : discChart l.genus k s p 2 = 0 := by rw [← hpl, place_two, cond_false]
        have hQ : q 1 = 0 := by
          have : -(arcRadius l.genus k y * q 1 *
              √(arcStretch l.genus k (y, arcMiddle l.genus k y + arcRadius l.genus k y * q 0))) =
              0 := hz0
          exact (mul_eq_zero.1 ((mul_eq_zero.1 (neg_eq_zero.1 this)).resolve_right
            (Real.sqrt_pos.2 hS).ne')).resolve_left hR.ne'
        have hleg : X = l.leftLeg i y ∨ X = l.rightLeg i y := by
          rcases hi with ⟨hne, hae⟩ | ⟨hip, s', hae⟩
          · rw [hae] at hX
            exact loop_leg_of_near hne false hy hX
          · rw [hae] at hX
            have hP := (arcPath_rise (l := l) s' false (arcCore_mem C (arcOf C B e) ht)).1
            rw [hae] at hP
            obtain ⟨-, hXe, hye⟩ := place_inj l (hX.symm.trans hP)
            rw [hXe, ← hye, hip]
            cases s'
            · exact .inl rfl
            · exact .inr rfl
        have hsign : 0 < -StandardSurface.sign s * X := by
          rw [hX0, hcp0, ← mul_assoc, neg_mul_neg, sign_mul_sign, one_mul]
          exact hY0
        have hXM := abscissa_of_mem_chart ⟨hk, hsk⟩ i.2 sX hy hsign hleg
        rw [hX0, hcp0] at hXM
        have hne : -StandardSurface.sign s ≠ 0 := by cases s <;> simp [StandardSurface.sign]
        have hP0 : q 0 = 0 :=
          (mul_eq_zero.1 (by linarith [mul_left_cancel₀ hne hXM] :
            arcRadius l.genus k y * q 0 = 0)).resolve_left hR.ne'
        exact discShrink_axis.1 ⟨hP0, hQ⟩
      · obtain ⟨X, y', z, hX, htop, -⟩ := arcPath_point j (arcCore_mem C _ ht)
        have := congrArg (fun q => q 1) ((show arcPath l _ _ = _ from hj ▸ hX).symm.trans he)
        simp [hcp1] at this
        linarith [(Layout.pointTop_mem (l := l) j.2).2]
    · change couponSquare l c z = discChart l.genus k s p at he
      have hq' := couponSquare_mem (l := l) c hz
      rw [he, hcp1] at hq'
      have hl := fun m => (Layout.lowerTop_mem m).2
      have hb := fun m => (l.upperBottom_mem m).1
      have hu := fun m => (l.upperTop_mem m).2
      rcases lt_trichotomy k l.pair with h' | h' | h'
      · have := Layout.holeAbscissa_add_three_le h'
        rcases hq' with ⟨-, ⟨a, b⟩, -⟩ | ⟨-, ⟨a, b⟩, -⟩ | ⟨-, ⟨a, b⟩, -⟩ | ⟨-, ⟨a, b⟩, -⟩ <;>
          linarith [hl false, hl true, hb false, hb true]
      · rw [h'] at hy1 hy2 hc3
        rcases hq' with ⟨-, ⟨a, b⟩, -⟩ | ⟨-, ⟨a, b⟩, -⟩ | ⟨-, ⟨a, b⟩, -⟩ | ⟨-, ⟨a, b⟩, -⟩ <;>
          linarith [hl false, hl true, hb false, hb true]
      · have := Layout.holeAbscissa_add_three_le h'
        rcases hq' with ⟨-, ⟨a, b⟩, -⟩ | ⟨-, ⟨a, b⟩, -⟩ | ⟨-, ⟨a, b⟩, -⟩ | ⟨-, ⟨a, b⟩, -⟩ <;>
          linarith [hl false, hl true, hu false, hu true]
  · intro hp
    obtain ⟨h0, h1⟩ := discShrink_axis (l := l).2 hp
    rw [discChart, discPlace_axis ⟨hk, hsk⟩ h0 h1]
    exact leg_mem_image C B ⟨k, hk⟩ (!s) (inSpan_discAbscissa s _) fun _ => by
      linarith [(Layout.loopTop_mem k false).1]

include B in
/-- The axis of a chart round a leg runs along the arc of the leg, forwards exactly if the arc is
directed along its path and the leg is the right one of the pair or the other way round for both. -/
theorem exists_axisTime (h : IsLegChart l k s) :
    ∃ σ : ℝ → ℝ,
      (if (arcEnd C (legArc ⟨k, h.1⟩ (!s) false)).2 = (decide (k = l.pair) == !s) then StrictMono σ
        else StrictAnti σ) ∧ Continuous σ ∧
      ∀ z, σ z ∈ Icc (0 : ℝ) 1 ∧ discChart l.genus k s !₂[0, 0, z] = (graph C B).1.curve
        (.inr (Fintype.equivFin (Arc l) (legArc ⟨k, h.1⟩ (!s) false))) (σ z) := by
  obtain ⟨τ, hmono, hcont, hτ⟩ := exists_legRun (l := l) ⟨k, h.1⟩ (!s) false
  set e := legArc (l := l) ⟨k, h.1⟩ (!s) false
  set y : ℝ → ℝ := discAbscissa k s
  have hy : ∀ z, l.InSpan k false (y z) ∧ (k ≠ l.pair → y z ≤ Layout.loopTop k false - 1 / 100) :=
    fun z => ⟨inSpan_discAbscissa s z, fun _ => by
      linarith [(abs_lt.1 (abs_discAbscissa k s z)).2, (Layout.loopTop_mem k false).1]⟩
  have hyc : Continuous y := (contDiff_discAbscissa k s).continuous
  have hy' : if s then StrictAnti y else StrictMono y := by
    cases s
    · rw [if_neg Bool.false_ne_true]
      intro a b hab
      simp only [y, discAbscissa, StandardSurface.sign, Bool.false_eq_true, if_false]
      linarith [div_lt_div_of_pos_right (arctan_strictMono (by linarith : a / 2 < b / 2)) pi_pos]
    · rw [if_pos rfl]
      intro a b hab
      simp only [y, discAbscissa, StandardSurface.sign, if_true]
      linarith [div_lt_div_of_pos_right (arctan_strictMono (by linarith : a / 2 < b / 2)) pi_pos]
  have hτy : if (decide (k = l.pair) == !s) then StrictMono (τ ∘ y) else StrictAnti (τ ∘ y) := by
    cases s
    · simp only [Bool.false_eq_true, if_false] at hy'
      by_cases hk : k = l.pair <;> simp [LegRises, hk] at hmono ⊢
      · exact fun a b hab => hmono (hk ▸ (hy a).1) (hk ▸ (hy b).1) (hy' hab)
      · exact fun a b hab => hmono (hy a).1 (hy b).1 (hy' hab)
    · simp only [if_true] at hy'
      have hk : k = l.pair := h.2 rfl
      simp [LegRises, hk] at hmono ⊢
      exact fun a b hab => hmono (hk ▸ (hy b).1) (hk ▸ (hy a).1) (hy' hab)
  set dir : ℝ → ℝ := fun t => bif (arcEnd C e).2 then t else 1 - t with hdir
  have hdc : Continuous dir := by
    cases hd : (arcEnd C e).2 <;> simp only [hdir, hd, cond_false, cond_true] <;> fun_prop
  refine ⟨dir ∘ (τ ∘ y), ?_, hdc.comp (hcont.comp hyc), fun z => ?_⟩
  · cases hd : (arcEnd C e).2 <;> cases hb : (decide (k = l.pair) == !s) <;> simp [hb] at hτy ⊢ <;>
      intro a b hab <;> have := hτy hab <;>
      simp only [comp_apply, hdir, hd, cond_false, cond_true] at this ⊢ <;> linarith
  · obtain ⟨hmem, heq⟩ := hτ (y z) (hy z).1 (hy z).2
    refine ⟨arcCore_mem C e hmem, ?_⟩
    show _ = arcCore C ((Fintype.equivFin (Arc l)).symm (Fintype.equivFin (Arc l) e)) _
    rw [Equiv.symm_apply_apply]
    have hsh : discShrink l.genus !₂[0, 0, z] 2 = z := by simp [discShrink]
    obtain ⟨h0, h1⟩ :=
      discShrink_axis (l := l) (p := !₂[0, 0, z]).2 ⟨by simp, by simp⟩
    rw [discChart, discPlace_axis h h0 h1, hsh]
    refine heq.symm.trans ?_
    simp only [arcCore, comp_apply, hdir]
    cases (arcEnd C e).2 <;> simp [y]

include B in
/-- The axis of a chart round a leg runs monotonically along one strand, of the colour of the
leg. -/
theorem exists_strand_discChart (h : IsLegChart l k s) :
    ∃ (e : (graph C B).1.Strand) (σ : ℝ → ℝ),
      (graph C B).1.strandColour e = (C.legEnd ⟨k, h.1⟩ (!s)).1 ∧
      (StrictMono σ ∨ StrictAnti σ) ∧ Continuous σ ∧
      ∀ z, σ z ∈ (graph C B).1.domain e ∧
        discChart l.genus k s !₂[0, 0, z] = (graph C B).1.curve e (σ z) := by
  obtain ⟨σ, hσ, hc, hz⟩ := exists_axisTime C B h
  refine ⟨.inr (Fintype.equivFin (Arc l) (legArc ⟨k, h.1⟩ (!s) false)), σ, ?_, ?_, hc, hz⟩
  · show (arcEnd C ((Fintype.equivFin (Arc l)).symm (Fintype.equivFin (Arc l) _))).1 = _
    rw [Equiv.symm_apply_apply]
    exact arcEnd_legArc_fst C _ _ _
  · split_ifs at hσ
    exacts [.inl hσ, .inr hσ]

end Canon.JohnsonModel

end

import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.SplitFamily
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.ZigzagCrossing
import Canon.Other.Proofs.Lemmas.Skein.Layers.SmoothingGraph

/-!
# The states of the zigzag are flat

When every crossing of the zigzag is smoothed the link is flat. Outside narrow slabs round the
crossing levels it consists of lines, and in the slab of a crossing of two arcs, which are graphs
over the levels or stay short of the crossing level.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.Encircling

open LineKink (Space)

variable {m : ℕ} {δ : ℝ} {x : Fin m → ℝ} {up : Bool}

/-- The level of a crossing. -/
def crossAt (x : Fin m → ℝ) (p : Fin m × Bool) : ℝ := boolSign p.2 * crossLevel (x p.1)

/-- Whether the state smooths the crossing into graphs over the levels. -/
def IsGraphState (up : Bool) (t : Finset (Fin m × Bool)) (p : Fin m × Bool) : Prop :=
  p ∈ t ↔ up = true

/-- The plane point with given coordinates along and across the zigzag near a crossing. -/
def localPoint (δ : ℝ) (x : Fin m → ℝ) (p : Fin m × Bool) (q : ℝ × ℝ) : ℝ × ℝ :=
  (x p.1 + 2 * δ * (q.1 + q.2), crossAt x p + δ * boolSign p.2 * q.1)

/-- The arcs of a smoothing in these coordinates. -/
def localArcs (up : Bool) (t : Finset (Fin m × Bool)) (p : Fin m × Bool) : Set (ℝ × ℝ) :=
  {q | (IsGraphState up t p → |q.2| = smoothingWidth q.1) ∧
    (¬IsGraphState up t p → |q.1| = smoothingWidth q.2) ∧ |q.1| ≤ 3 / 4}

/-- The plane set of a state of the zigzag. -/
def statePlane (up : Bool) (δ : ℝ) (x : Fin m → ℝ) (t : Finset (Fin m × Bool)) : Set (ℝ × ℝ) :=
  {P | (P.1 = zigPos P.2 ∨ ∃ i, P.1 = x i) ∧
      ∀ p, |P.2 - crossAt x p| < 3 * δ / 4 → ∃ i, i ≠ p.1 ∧ P.1 = x i} ∪
    ⋃ p, localPoint δ x p '' localArcs up t p

lemma boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> simp [boolSign]

lemma abs_le_of_mem_localArcs {t : Finset (Fin m × Bool)} {p : Fin m × Bool} {q : ℝ × ℝ}
    (h : q ∈ localArcs up t p) : |q.1| ≤ 3 / 4 ∧ |q.1| + |q.2| < 2 := by
  obtain ⟨hg, ht, hs⟩ := h
  refine ⟨hs, ?_⟩
  by_cases hgr : IsGraphState up t p
  · rw [hg hgr]
    rcases le_or_gt (1 / 2) |q.1| with h' | h'
    · rw [smoothingWidth_of_half_le_abs h']; linarith
    · linarith [smoothingWidth_le_abs_add q.1]
  · linarith [abs_le_smoothingWidth q.2, ht hgr]

namespace IsRow

variable (hx : IsRow δ x)
include hx

omit hx in
/-- The chart of a crossing in the coordinates along and across the zigzag. -/
lemma zigChart_plane (up : Bool) (p : Fin m × Bool) (w : Space) :
    ((zigChart up δ x p w 0, zigChart up δ x p w 1) : ℝ × ℝ) =
      localPoint δ x p (boolSign p.2 * (w 0 + boolSign up * w 1), boolSign up * w 0 - w 1) := by
  rw [zigChart_zero, zigChart_one, localPoint, crossAt]
  refine Prod.ext ?_ ?_
  · obtain ⟨j, b⟩ := p
    cases b <;> cases up <;> simp [boolSign] <;> ring
  · show _ = _ + δ * boolSign p.2 * (boolSign p.2 * _)
    linear_combination -(δ * (w 0 + boolSign up * w 1)) * boolSign_mul_self p.2

omit hx in
lemma exists_zigChart_eq (up : Bool) (p : Fin m × Bool) {q : ℝ × ℝ} (hq : |q.1| + |q.2| < 2)
    {z : ℝ} (hz : |z| < 1) : ∃ w ∈ modelBox, zigChart up δ x p w =
      !₂[(localPoint δ x p q).1, (localPoint δ x p q).2, z] ∧
      boolSign p.2 * (w 0 + boolSign up * w 1) = q.1 ∧ boolSign up * w 0 - w 1 = q.2 ∧
      w 2 = z := by
  set w : Space := !₂[(boolSign p.2 * q.1 + boolSign up * q.2) / 2,
    (boolSign up * boolSign p.2 * q.1 - q.2) / 2, z] with hw
  have h0 : w 0 = (boolSign p.2 * q.1 + boolSign up * q.2) / 2 := rfl
  have h1 : w 1 = (boolSign up * boolSign p.2 * q.1 - q.2) / 2 := rfl
  have h2 : w 2 = z := rfl
  have e1 : boolSign p.2 * (w 0 + boolSign up * w 1) = q.1 := by
    rw [h0, h1]
    linear_combination q.1 * boolSign_mul_self p.2 +
      (boolSign p.2 * boolSign p.2 * q.1 / 2) * boolSign_mul_self up
  have e2 : boolSign up * w 0 - w 1 = q.2 := by
    rw [h0, h1]; linear_combination (q.2 / 2) * boolSign_mul_self up
  refine ⟨w, fun i => ?_, ?_, e1, e2, h2⟩
  · have ha := abs_add_le q.1 q.2
    have hb := abs_sub q.1 q.2
    fin_cases i
    · show |w 0| < 1
      rw [h0, abs_lt]
      rcases boolSign_eq p.2 with e | e <;> rcases boolSign_eq up with e' | e' <;> rw [e, e'] <;>
        constructor <;> linarith [le_abs_self q.1, neg_abs_le q.1, le_abs_self q.2, neg_abs_le q.2]
    · show |w 1| < 1
      rw [h1, abs_lt]
      rcases boolSign_eq p.2 with e | e <;> rcases boolSign_eq up with e' | e' <;> rw [e, e'] <;>
        constructor <;> linarith [le_abs_self q.1, neg_abs_le q.1, le_abs_self q.2, neg_abs_le q.2]
    · exact hz
  · have h := zigChart_plane (δ := δ) (x := x) up p w
    rw [e1, e2] at h
    ext i
    fin_cases i
    · exact (congrArg Prod.fst h :)
    · exact (congrArg Prod.snd h :)
    · exact h2

omit hx in
lemma mem_stateModel_iff (up : Bool) (t : Finset (Fin m × Bool)) (p : Fin m × Bool) (w : Space) :
    w ∈ stateModel t p ↔ w 2 = 0 ∧
      (IsGraphState up t p → |boolSign up * w 0 - w 1| =
        smoothingWidth (boolSign p.2 * (w 0 + boolSign up * w 1))) ∧
      (¬IsGraphState up t p → |boolSign p.2 * (w 0 + boolSign up * w 1)| =
        smoothingWidth (boolSign up * w 0 - w 1)) := by
  have hev : ∀ s, smoothingWidth (-s) = smoothingWidth s := fun s => by simp [smoothingWidth]
  have hb : ∀ s, smoothingWidth (boolSign p.2 * s) = smoothingWidth s := fun s => by
    rcases boolSign_eq p.2 with e | e <;> simp [e, hev]
  rw [abs_mul, abs_boolSign, one_mul, hb]
  by_cases hp : p ∈ t <;> cases up <;>
    simp [stateModel, IsGraphState, hp, boolSign, mem_smoothingModelA_iff,
      mem_smoothingModelB_iff, ← sub_eq_add_neg, and_comm]
  all_goals
    intro
    rw [show -w 0 - w 1 = -(w 0 + w 1) by ring]
    first | rw [hev] | rw [abs_neg]

/-- The coordinates of the lines near a crossing. -/
lemma eq_localPoint_of_line {p : Fin m × Bool} {P : ℝ × ℝ}
    (hy : |P.2 - crossAt x p| < 2 * δ) :
    (P.1 = zigPos P.2 → ∃ s, |s| < 2 ∧ P = localPoint δ x p (s, s)) ∧
      (P.1 = x p.1 → ∃ s, |s| < 2 ∧ P = localPoint δ x p (s, -s)) := by
  set s := boolSign p.2 * (P.2 - crossAt x p) / δ with hs
  have hδ := hx.pos
  have habs : |s| < 2 := by
    rw [hs, abs_div, abs_mul, abs_boolSign, one_mul, abs_of_pos hδ, div_lt_iff₀ hδ]
    exact hy
  have hsd : δ * s = boolSign p.2 * (P.2 - crossAt x p) := by rw [hs]; field_simp
  have h2 : P.2 = crossAt x p + δ * boolSign p.2 * s := by
    rw [mul_right_comm, hsd]
    linear_combination -(P.2 - crossAt x p) * boolSign_mul_self p.2
  refine ⟨fun h => ⟨s, habs, Prod.ext ?_ h2⟩, fun h => ⟨s, habs, Prod.ext ?_ h2⟩⟩
  · rw [h, hx.zigPos_near (p := p) hy]
    show _ = x p.1 + 2 * δ * (s + s)
    simp only [crossAt] at hsd ⊢
    linear_combination -4 * hsd
  · rw [h]
    show x p.1 = x p.1 + 2 * δ * (s + -s)
    ring

lemma crossBump_crossAt_eq_zero {i : Fin m} {b : Bool} {y : ℝ}
    (h : 3 * δ / 4 ≤ |y - crossAt x (i, b)|) :
    crossBump δ (boolSign b * crossLevel (x i)) y = 0 := by
  simp only [crossAt] at h
  exact crossBump_eq_zero hx.pos (by linarith [hx.pos])

/-- A point of the zigzag near a crossing on one of its two strands is in the box there. -/
lemma mem_chart_of_zigSet {p : Fin m × Bool} {q : Space × Space}
    (hy : |q.1 1 - crossAt x p| < 3 * δ / 4) (hz : |q.1 2| < 1)
    (hline : q.1 0 = zigPos (q.1 1) ∨ q.1 0 = x p.1) :
    q.1 ∈ zigChart up δ x p '' modelBox := by
  have hy' : |((q.1 0, q.1 1) : ℝ × ℝ).2 - crossAt x p| < 2 * δ := by
    show |_| < _; linarith [hx.pos]
  obtain ⟨r, hr, e⟩ : ∃ r : ℝ × ℝ, (r.2 = r.1 ∨ r.2 = -r.1) ∧
      ((q.1 0, q.1 1) : ℝ × ℝ) = localPoint δ x p r := by
    rcases hline with h | h
    · obtain ⟨s, -, e⟩ := (hx.eq_localPoint_of_line hy').1 h; exact ⟨(s, s), .inl rfl, e⟩
    · obtain ⟨s, -, e⟩ := (hx.eq_localPoint_of_line hy').2 h; exact ⟨(s, -s), .inr rfl, e⟩
  have hr1 : |r.1| < 3 / 4 := by
    have h2 : q.1 1 = crossAt x p + δ * boolSign p.2 * r.1 := congrArg Prod.snd e
    rw [h2, add_sub_cancel_left, abs_mul, abs_mul, abs_boolSign, mul_one, abs_of_pos hx.pos] at hy
    nlinarith [hx.pos]
  obtain ⟨w, hw, hwq, -⟩ := exists_zigChart_eq (δ := δ) (x := x) up p (q := r) (by
    rcases hr with h | h <;> rw [h] <;> (try rw [abs_neg]) <;> linarith) hz
  refine ⟨w, hw, hwq.trans ?_⟩
  rw [← e]
  ext i
  fin_cases i <;> rfl

/-- The push of a smoothing model by the chart of a crossing. -/
lemma mem_chartPush_stateModel (up : Bool) (t : Finset (Fin m × Bool)) (p : Fin m × Bool)
    (q : Space × Space) : q ∈ chartPush (zigChart up δ x p) (verticalSet (stateModel t p)) ↔
      ∃ w ∈ modelBox, w ∈ stateModel t p ∧ q = (zigChart up δ x p w, vertical) := by
  rw [chartPush_verticalSet (hx.fderiv_zigChart_vertical up p)]
  constructor
  · rintro ⟨⟨w, ⟨hw, hb⟩, e⟩, hv⟩; exact ⟨w, hb, hw, Prod.ext e.symm hv⟩
  · rintro ⟨w, hb, hw, rfl⟩; exact ⟨⟨w, ⟨hw, hb⟩, rfl⟩, rfl⟩

lemma stateSet_subset_planarLift (up : Bool) (t : Finset (Fin m × Bool)) :
    stateSet (zigChart up δ x) (zigSet up δ x) Finset.univ t ⊆
      planarLift (statePlane up δ x t) := by
  intro q
  simp only [stateSet, Finset.mem_univ, true_implies, mem_union, mem_iUnion, exists_prop, true_and,
    hx.mem_chartPush_stateModel]
  rintro (⟨hq, hout⟩ | ⟨p, w, hb, hw, rfl⟩)
  · have hv : q.2 = vertical :=
      hq.elim (·.2.2) fun h => (mem_iUnion.1 h).elim fun _ h => h.2.2
    rcases hq with hq | hq
    · have hz : |q.1 2| < 1 := by
        rw [hq.2.1]
        exact lt_of_le_of_lt (hx.abs_upperBumps_le up _) (by norm_num)
      have hfar : ∀ p, 3 * δ / 4 ≤ |q.1 1 - crossAt x p| := fun p => not_lt.1 fun hlt =>
        hout p (hx.mem_chart_of_zigSet hlt hz (.inl hq.1))
      refine ⟨.inl ⟨.inl hq.1, fun p hp => absurd hp (not_lt.2 (hfar p))⟩, ?_, hv⟩
      rw [hq.2.1]
      show upperBumps up δ x (q.1 1) = 0
      exact Finset.sum_eq_zero fun j _ => hx.crossBump_crossAt_eq_zero (hfar (j, up))
    · obtain ⟨i, hq⟩ := mem_iUnion.1 hq
      have hz : |q.1 2| < 1 := by
        rw [hq.2.1]
        show |crossBump _ _ _| < _
        rw [abs_of_nonneg (crossBump_mem _ _ _).1]
        exact lt_of_le_of_lt (crossBump_mem _ _ _).2 (by norm_num)
      have hfar : ∀ b, 3 * δ / 4 ≤ |q.1 1 - crossAt x (i, b)| := fun b => not_lt.1 fun hlt =>
        hout (i, b) (hx.mem_chart_of_zigSet hlt hz (.inr hq.1))
      refine ⟨.inl ⟨.inr ⟨i, hq.1⟩, fun p hp => ⟨i, fun e => ?_, hq.1⟩⟩, ?_, hv⟩
      · exact absurd hp (not_lt.2 (by rw [show p = (i, p.2) from Prod.ext e.symm rfl]
                                      exact hfar p.2))
      · rw [hq.2.1]
        exact hx.crossBump_crossAt_eq_zero (hfar (!up))
  · obtain ⟨h2, hg, ht⟩ := (mem_stateModel_iff up t p w).1 hw
    refine ⟨?_, by rw [zigChart_two, h2], rfl⟩
    show ((zigChart up δ x p w 0, zigChart up δ x p w 1) : ℝ × ℝ) ∈ _
    rw [zigChart_plane]
    set s := boolSign p.2 * (w 0 + boolSign up * w 1) with hs
    set d := boolSign up * w 0 - w 1 with hd
    rcases le_or_gt |s| (3 / 4) with hle | hgt
    · exact .inr (mem_iUnion.2 ⟨p, (s, d), ⟨hg, ht, hle⟩, rfl⟩)
    -- further out the smoothing runs along the lines
    have hds : |d| = |s| := by
      by_cases hgr : IsGraphState up t p
      · rw [hg hgr, smoothingWidth_of_half_le_abs (by linarith)]
      · rw [ht hgr, smoothingWidth_of_half_le_abs ?_]
        by_contra hlt
        have h1 := sq_smoothingWidth d
        rw [← ht hgr] at h1
        nlinarith [bend_le (d ^ 2), sq_abs d, abs_nonneg d, abs_nonneg s]
    have hy : |(localPoint δ x p (s, d)).2 - crossAt x p| < 2 * δ := by
      have := (hx.near_of_mem_modelBox up p hb).1
      rw [show zigChart up δ x p w 1 = (localPoint δ x p (s, d)).2 from
        congrArg Prod.snd (zigChart_plane (δ := δ) (x := x) up p w)] at this
      exact this
    have hyge : 3 * δ / 4 ≤ |(localPoint δ x p (s, d)).2 - crossAt x p| := by
      show _ ≤ |crossAt x p + δ * boolSign p.2 * s - crossAt x p|
      rw [add_sub_cancel_left, abs_mul, abs_mul, abs_boolSign, mul_one, abs_of_pos hx.pos]
      nlinarith [hx.pos]
    refine .inl ⟨?_, fun p' hp' => absurd hp' (not_lt.2 ?_)⟩
    · rcases abs_eq_abs.1 hds with e | e <;> rw [e]
      · refine .inl ?_
        show x p.1 + 2 * δ * (s + s) = zigPos (crossAt x p + δ * boolSign p.2 * s)
        rw [hx.zigPos_near (p := p) (by rw [e] at hy; exact hy), crossAt]
        linear_combination -(4 * δ * s) * boolSign_mul_self p.2
      · refine .inr ⟨p.1, ?_⟩
        show x p.1 + 2 * δ * (s + -s) = _
        ring
    · by_cases hpp : p' = p
      · exact hpp ▸ hyge
      · have hap : 4 * δ < |crossAt x p' - crossAt x p| := hx.levels_apart hpp
        have := abs_sub_le (crossAt x p') (localPoint δ x p (s, d)).2 (crossAt x p)
        rw [abs_sub_comm (crossAt x p') (localPoint δ x p (s, d)).2] at this
        linarith [hx.pos]

lemma planarLift_subset_stateSet (up : Bool) (t : Finset (Fin m × Bool)) :
    planarLift (statePlane up δ x t) ⊆
      stateSet (zigChart up δ x) (zigSet up δ x) Finset.univ t := by
  intro q
  simp only [stateSet, Finset.mem_univ, true_implies, mem_union, mem_iUnion, exists_prop, true_and,
    hx.mem_chartPush_stateModel]
  rintro ⟨hP, h2, hv⟩
  have hq1 : q.1 = !₂[q.1 0, q.1 1, 0] := by ext i; fin_cases i <;> simp [h2]
  have hmodel : ∀ p w, w 2 = 0 →
      (IsGraphState up t p → |boolSign up * w 0 - w 1| =
        smoothingWidth (boolSign p.2 * (w 0 + boolSign up * w 1))) →
      (¬IsGraphState up t p → |boolSign p.2 * (w 0 + boolSign up * w 1)| =
        smoothingWidth (boolSign up * w 0 - w 1)) → w ∈ stateModel t p := fun p w a b c =>
    (mem_stateModel_iff up t p w).2 ⟨a, b, c⟩
  rcases hP with ⟨hline, hfar⟩ | hP
  · by_cases hU : ∃ p, q.1 ∈ zigChart up δ x p '' modelBox
    · obtain ⟨p, w, hb, e⟩ := hU
      obtain ⟨hy, hu⟩ := hx.near_of_mem_modelBox up p hb
      have hPy : |((q.1 0, q.1 1) : ℝ × ℝ).2 - crossAt x p| < 2 * δ := by rw [← e]; exact hy
      have hne : ¬∃ i, i ≠ p.1 ∧ q.1 0 = x i := fun ⟨i, hi, h⟩ => by
        rw [← e] at h
        rw [h] at hu
        linarith [hx.abs_sub_gap hi, hx.pos]
      have hge : 3 * δ / 4 ≤ |q.1 1 - crossAt x p| := not_lt.1 fun h => hne (hfar p h)
      obtain ⟨r, hr, er⟩ : ∃ r : ℝ × ℝ, |r.2| = |r.1| ∧
          ((q.1 0, q.1 1) : ℝ × ℝ) = localPoint δ x p r := by
        rcases hline with h | ⟨i, h⟩
        · obtain ⟨s, -, es⟩ := (hx.eq_localPoint_of_line hPy).1 h; exact ⟨(s, s), rfl, es⟩
        · obtain rfl : i = p.1 := not_not.1 fun hi => hne ⟨i, hi, h⟩
          obtain ⟨s, -, es⟩ := (hx.eq_localPoint_of_line hPy).2 h
          exact ⟨(s, -s), abs_neg s, es⟩
      have hsw := zigChart_plane (δ := δ) (x := x) up p w
      rw [e, er] at hsw
      have h1 : r.1 = boolSign p.2 * (w 0 + boolSign up * w 1) := by
        have := congrArg Prod.snd hsw
        simp only [localPoint, add_right_inj] at this
        exact mul_left_cancel₀ (mul_ne_zero hx.pos.ne' (by cases p.2 <;> simp [boolSign])) this
      have h2' : r.2 = boolSign up * w 0 - w 1 := by
        have := congrArg Prod.fst hsw
        simp only [localPoint, add_right_inj, mul_right_inj' (mul_ne_zero two_ne_zero hx.pos.ne'),
          h1] at this
        exact this
      have hsge : 1 / 2 ≤ |r.1| := by
        have h' : q.1 1 = crossAt x p + δ * boolSign p.2 * r.1 := congrArg Prod.snd er
        rw [h', add_sub_cancel_left, abs_mul, abs_mul, abs_boolSign, mul_one,
          abs_of_pos hx.pos] at hge
        nlinarith [hx.pos]
      refine .inr ⟨p, w, hb, hmodel p w ?_ (fun _ => ?_) (fun _ => ?_), Prod.ext e.symm hv⟩
      · rw [← zigChart_two up p w (δ := δ) (x := x), e, h2]
      · rw [← h1, ← h2', hr, smoothingWidth_of_half_le_abs hsge]
      · rw [← h1, ← h2', smoothingWidth_of_half_le_abs (hr ▸ hsge), hr]
    · push Not at hU
      refine .inl ⟨?_, hU⟩
      have hz : |q.1 2| < 1 := by rw [h2]; norm_num
      have hclear : ∀ p, (q.1 0 = zigPos (q.1 1) ∨ q.1 0 = x p.1) →
          3 * δ / 4 ≤ |q.1 1 - crossAt x p| := fun p hl =>
        not_lt.1 fun hlt => hU p (hx.mem_chart_of_zigSet hlt hz hl)
      rcases hline with hl | ⟨i, hl⟩
      · refine .inl ⟨hl, ?_, hv⟩
        show q.1 2 = upperBumps up δ x (q.1 1)
        rw [h2]
        exact (Finset.sum_eq_zero fun j _ =>
          hx.crossBump_crossAt_eq_zero (hclear (j, up) (.inl hl))).symm
      · refine .inr (mem_iUnion.2 ⟨i, hl, ?_, hv⟩)
        show q.1 2 = crossBump _ _ _
        rw [h2]
        exact (hx.crossBump_crossAt_eq_zero (hclear (i, !up) (.inr hl))).symm
  · obtain ⟨p, r, hr, e⟩ := mem_iUnion.1 hP
    obtain ⟨w, hb, hwq, e1, e2, ew⟩ := exists_zigChart_eq (δ := δ) (x := x) up p (q := r)
      (abs_le_of_mem_localArcs hr).2 (z := 0) (by norm_num)
    refine .inr ⟨p, w, hb, hmodel p w ew (fun h => ?_) (fun h => ?_), Prod.ext ?_ hv⟩
    · rw [e1, e2]; exact hr.1 h
    · rw [e1, e2]; exact hr.2.1 h
    · show q.1 = zigChart up δ x p w
      rw [hwq, hq1, e]

/-- **Flat states.** The state of the zigzag is the lift of its plane set. -/
theorem stateSet_eq_planarLift (up : Bool) (t : Finset (Fin m × Bool)) :
    stateSet (zigChart up δ x) (zigSet up δ x) Finset.univ t =
      planarLift (statePlane up δ x t) :=
  (hx.stateSet_subset_planarLift up t).antisymm (hx.planarLift_subset_stateSet up t)

end IsRow

end Canon.Skein.Encircling

end

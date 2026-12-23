import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.BandLayoutFacts
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.PortLayoutFacts
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SlabPlaces
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepRescale

/-!
# Drawings of a band with a loop and of a cut band

In the coordinates that squeeze the band into the cube, the strands and squares of a band with the
loop are a drawing of its diagram, one slab for each event, and so are those of a cut band.

## Main statements

* `Canon.Skein.ProbeLayout.isDrawing_loop`: the band with the loop.
* `Canon.Skein.ProbeLayout.isDrawing_cut`: the cut band.
-/

noncomputable section

open Set

namespace Canon.Skein.ProbeLayout

open RibbonExamples (Space)
open SlicedTangle (Slice)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {x y w : κ}
  (B : BandBoxes Coupon x y w)

variable (x y w) in
/-- The straight strands of the band at their places. -/
private lemma straight_places (t : ℝ) :
    (loopStrand x y w 0).x t = -2 * unit ∧ (loopStrand x y w 1).x t = -2 * unit ∧
    (loopStrand x y w 2).x t = -2 * unit ∧ (loopStrand x y w 3).x t = 2 * unit ∧
    (loopStrand x y w 4).x t = 2 * unit ∧ (loopStrand x y w 5).x t = 2 * unit ∧
    (loopStrand x y w 8).x t = 5 * unit ∧
    (loopStrand x y w 0).w t = 0 ∧ (loopStrand x y w 1).w t = 0 ∧ (loopStrand x y w 2).w t = 0 ∧
    (loopStrand x y w 3).w t = 0 ∧ (loopStrand x y w 4).w t = 0 ∧ (loopStrand x y w 5).w t = 0 ∧
    (loopStrand x y w 8).w t = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable (x y w) in
/-- The arcs of the loop near its squares. -/
private lemma arc_places :
    (∀ t, t ≤ -3 / 5 → (loopStrand x y w 6).x t = 4 * unit) ∧
    (∀ t, -3 / 20 ≤ t → (loopStrand x y w 6).x t = -4 * unit) ∧
    (∀ t, t ≤ 3 / 20 → (loopStrand x y w 7).x t = -4 * unit) ∧
    (∀ t, 3 / 5 ≤ t → (loopStrand x y w 7).x t = 4 * unit) ∧
    (∀ t, t ≤ -16 / 25 → (loopStrand x y w 6).w t = 0) ∧
    (∀ t, -3 / 5 ≤ t → (loopStrand x y w 6).w t = -1) ∧
    (∀ t, t ≤ 7 / 100 → (loopStrand x y w 7).w t = -1) ∧
    ∀ t, 16 / 25 ≤ t → (loopStrand x y w 7).w t = 0 :=
  ⟨fun t => (backArc_facts w t).2.2.2.1, fun t => (backArc_facts w t).2.2.2.2.1,
    fun t => (frontArc_facts w t).2.2.2.1, fun t => (frontArc_facts w t).2.2.2.2.1,
    fun t => (backArc_facts w t).2.2.2.2.2.2, fun t => (backArc_facts w t).2.2.2.2.2.1,
    fun t => (frontArc_facts w t).2.2.2.2.2.1, fun t => (frontArc_facts w t).2.2.2.2.2.2.1⟩

variable (x y w) in
/-- The arcs of the loop at their crossings, the first two behind, the last two in front. -/
private lemma arc_ramps (t : ℝ) :
    (t ≤ -3 / 8 → (loopStrand x y w 6).x t = 4 * unit - 4 * unit * heightRamp (-3 / 5) (-3 / 8) t) ∧
    (-3 / 8 ≤ t → (loopStrand x y w 6).x t = -4 * unit * heightRamp (-3 / 8) (-3 / 20) t) ∧
    (t ≤ 3 / 8 → (loopStrand x y w 7).x t = -4 * unit + 4 * unit * heightRamp (3 / 20) (3 / 8) t) ∧
    (3 / 8 ≤ t → (loopStrand x y w 7).x t = 4 * unit * heightRamp (3 / 8) (3 / 5) t) ∧
    (3 / 25 ≤ t → t ≤ 3 / 5 → (loopStrand x y w 7).w t = 1) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
    (frontArc_facts w t).2.2.2.2.2.2.2⟩ <;>
    simp only [show loopStrand x y w 6 = backArc w from rfl,
      show loopStrand x y w 7 = frontArc w from rfl, backArc, frontArc, twoRamps]
  · rw [heightRamp_of_le (a := -3 / 8) (by norm_num) h]; ring
  · rw [heightRamp_of_ge (b := -3 / 8) (by norm_num) h]; ring
  · rw [heightRamp_of_le (a := 3 / 8) (by norm_num) h]; ring
  · rw [heightRamp_of_ge (b := 3 / 8) (by norm_num) h]; ring

/-- A ramp at a height below, at or above its middle. -/
private lemma ramp_middle {a b : ℝ} (hab : a < b) (t : ℝ) :
    (0 ≤ heightRamp a b t ∧ heightRamp a b t ≤ 1) ∧
      (t < (a + b) / 2 → heightRamp a b t < 1 / 2) ∧
      ((a + b) / 2 < t → 1 / 2 < heightRamp a b t) :=
  ⟨heightRamp_mem a b t, heightRamp_lt_half hab, half_lt_heightRamp hab⟩

/-- The square on the low strand below the loop. -/
private lemma isSlice_low : IsSlice (stepPicture (loopStrand x y w) (loopSquare B))
    ⟨[], .coupon B.low, [(y, false)]⟩ (-4 + 1 / 64) (-33 / 40) := by
  refine isSlice_coupon_places (p := fun _ => -5 * unit) (q := fun _ => 0) continuousOn_const
    continuousOn_const 0 ![] ![3] ![0] ![1] rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp [IsRow, Fin.forall_fin_succ, loopSquare, rectangle, straight_places, unit] <;>
      norm_num

/-- The square on the high strand below the loop. -/
private lemma isSlice_high : IsSlice (stepPicture (loopStrand x y w) (loopSquare B))
    ⟨[(x, true)], .coupon B.high, []⟩ (-33 / 40) (-29 / 40) := by
  refine isSlice_coupon_places (p := fun _ => 0) (q := fun _ => 5 * unit) continuousOn_const
    continuousOn_const 1 ![1] ![] ![3] ![4] rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp [IsRow, Fin.forall_fin_succ, loopSquare, rectangle, straight_places, unit] <;>
      norm_num

/-- The square at the bottom of the loop. -/
private lemma isSlice_bottom : IsSlice (stepPicture (loopStrand x y w) (loopSquare B))
    ⟨[(x, true), (y, false)], .coupon B.bottom, []⟩ (-29 / 40) (-5 / 8) := by
  refine isSlice_coupon_places (p := fun _ => 5 / 2 * unit) (q := fun _ => 7 * unit)
    continuousOn_const continuousOn_const 2 ![1, 4] ![] ![] ![6, 8] rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_
  all_goals
    simp [IsRow, Fin.forall_fin_succ, loopSquare, rectangle, straight_places, unit] <;>
      norm_num
  refine ⟨(arc_places x y w).2.2.2.2.1 _ (by norm_num), fun t _ h => ?_⟩
  rw [(arc_places x y w).1 t (by linarith)]
  norm_num [unit]

/-- The square on the loop. -/
private lemma isSlice_middle : IsSlice (stepPicture (loopStrand x y w) (loopSquare B))
    ⟨[], .coupon B.middle, [(x, true), (y, false), (w, false)]⟩ (-1 / 10) (1 / 10) := by
  refine isSlice_coupon_places (p := fun _ => -6 * unit) (q := fun _ => -3 * unit)
    continuousOn_const continuousOn_const 3 ![] ![1, 4, 8] ![6] ![7] rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_
  all_goals
    simp [IsRow, Fin.forall_fin_succ, loopSquare, rectangle, straight_places, unit] <;>
      norm_num
  · refine ⟨(arc_places x y w).2.2.2.2.2.1 _ (by norm_num), fun t h _ => ?_⟩
    rw [(arc_places x y w).2.1 t (by linarith)]
    norm_num [unit]
  · refine ⟨(arc_places x y w).2.2.2.2.2.2.1 _ (by norm_num), fun t _ h => ?_⟩
    rw [(arc_places x y w).2.2.1 t (by linarith)]
    norm_num [unit]

/-- The square at the top of the loop. -/
private lemma isSlice_top : IsSlice (stepPicture (loopStrand x y w) (loopSquare B))
    ⟨[(x, true), (y, false)], .coupon B.top, []⟩ (5 / 8) (29 / 40) := by
  refine isSlice_coupon_places (p := fun _ => 5 / 2 * unit) (q := fun _ => 7 * unit)
    continuousOn_const continuousOn_const 4 ![1, 4] ![] ![7, 8] ![] rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_
  all_goals
    simp [IsRow, Fin.forall_fin_succ, loopSquare, rectangle, straight_places, unit] <;>
      norm_num
  refine ⟨(arc_places x y w).2.2.2.2.2.2.2 _ (by norm_num), fun t h _ => ?_⟩
  rw [(arc_places x y w).2.2.2.1 t (by linarith)]
  norm_num [unit]

/-- The square on the low strand above the loop. -/
private lemma isSlice_lowAbove : IsSlice (stepPicture (loopStrand x y w) (loopSquare B))
    ⟨[], .coupon B.lowAbove, [(y, false)]⟩ (29 / 40) (33 / 40) := by
  refine isSlice_coupon_places (p := fun _ => -5 * unit) (q := fun _ => 0) continuousOn_const
    continuousOn_const 5 ![] ![4] ![1] ![2] rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp [IsRow, Fin.forall_fin_succ, loopSquare, rectangle, straight_places, unit] <;>
      norm_num

/-- The square on the high strand above the loop. -/
private lemma isSlice_highAbove : IsSlice (stepPicture (loopStrand x y w) (loopSquare B))
    ⟨[(x, true)], .coupon B.highAbove, []⟩ (33 / 40) 1 := by
  refine isSlice_coupon_places (p := fun _ => 0) (q := fun _ => 5 * unit) continuousOn_const
    continuousOn_const 6 ![2] ![] ![4] ![5] rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp [IsRow, Fin.forall_fin_succ, loopSquare, rectangle, straight_places, unit] <;>
      norm_num

/-- The loop behind the high strand. -/
private lemma isSlice_behindHigh : IsSlice (stepPicture (loopStrand x y w) (loopSquare B))
    ⟨[(x, true)], .crossing (y, false) (w, true) true, [(w, false)]⟩ (-5 / 8) (-3 / 8) := by
  have hx := arc_ramps x y w
  have hs := straight_places x y w
  have hab : (-3 / 5 : ℝ) < -3 / 8 := by norm_num
  refine isSlice_crossing_stepPicture (m := -39 / 80) (p := fun _ => -unit)
    (q := fun _ => 9 / 2 * unit) continuousOn_const continuousOn_const ![1] ![8] 4 6
    ?_ ?_ ?_ ?_ ?_ ?_ (fun t ht => ?_) ⟨by norm_num, by norm_num⟩ (fun t ht => ?_)
    (fun t ht => ?_) ?_ ?_ ?_ ?_
  any_goals
    (simp [IsRow, Fin.forall_fin_succ, loopSquare, rectangle, straight_places, unit] <;>
      norm_num <;> done)
  all_goals have hu := unit_pos
  · obtain ⟨h₁, h₂⟩ := ramp_middle hab t
    rw [(hx t).1 (by linarith [ht.1, ht.2])]
    simp only [hs]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  · rw [(hx t).1 (by linarith [ht.1, ht.2])]
    simp only [hs]
    nlinarith [(ramp_middle hab t).2.1 (by linarith [ht.2])]
  · rw [(hx t).1 (by linarith [ht.1, ht.2])]
    simp only [hs]
    nlinarith [(ramp_middle hab t).2.2 (by linarith [ht.1])]
  · rw [(hx _).1 (by norm_num),
      show (-39 / 80 : ℝ) = ((-3 / 5) + (-3 / 8)) / 2 by norm_num,
      heightRamp_middle hab]
    simp only [hs]
    ring
  · rw [cond_true, (arc_places x y w).2.2.2.2.2.1 _ (by norm_num)]
    simp only [hs]
    norm_num

/-- The loop behind the low strand. -/
private lemma isSlice_behindLow : IsSlice (stepPicture (loopStrand x y w) (loopSquare B))
    ⟨[], .crossing (x, true) (w, true) true, [(y, false), (w, false)]⟩ (-3 / 8) (-1 / 10) := by
  have hx := arc_ramps x y w
  have hs := straight_places x y w
  have hab : (-3 / 8 : ℝ) < -3 / 20 := by norm_num
  refine isSlice_crossing_stepPicture (m := -21 / 80) (p := fun _ => -6 * unit)
    (q := fun _ => unit) continuousOn_const continuousOn_const ![] ![4, 8] 1 6
    ?_ ?_ ?_ ?_ ?_ ?_ (fun t ht => ?_) ⟨by norm_num, by norm_num⟩ (fun t ht => ?_)
    (fun t ht => ?_) ?_ ?_ ?_ ?_
  any_goals
    (simp [IsRow, Fin.forall_fin_succ, loopSquare, rectangle, straight_places, unit] <;>
      norm_num <;> done)
  all_goals have hu := unit_pos
  · obtain ⟨h₁, h₂⟩ := ramp_middle hab t
    rw [(hx t).2.1 (by linarith [ht.1, ht.2])]
    simp only [hs]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  · rw [(hx t).2.1 (by linarith [ht.1, ht.2])]
    simp only [hs]
    nlinarith [(ramp_middle hab t).2.1 (by linarith [ht.2])]
  · rw [(hx t).2.1 (by linarith [ht.1, ht.2])]
    simp only [hs]
    nlinarith [(ramp_middle hab t).2.2 (by linarith [ht.1])]
  · rw [(hx _).2.1 (by norm_num),
      show (-21 / 80 : ℝ) = ((-3 / 8) + (-3 / 20)) / 2 by norm_num,
      heightRamp_middle hab]
    simp only [hs]
    ring
  · rw [cond_true, (arc_places x y w).2.2.2.2.2.1 _ (by norm_num)]
    simp only [hs]
    norm_num

/-- The loop in front of the low strand. -/
private lemma isSlice_frontLow : IsSlice (stepPicture (loopStrand x y w) (loopSquare B))
    ⟨[], .crossing (w, true) (x, true) true, [(y, false), (w, false)]⟩ (1 / 10) (3 / 8) := by
  have hx := arc_ramps x y w
  have hs := straight_places x y w
  have hab : (3 / 20 : ℝ) < 3 / 8 := by norm_num
  refine isSlice_crossing_stepPicture (m := 21 / 80) (p := fun _ => -6 * unit)
    (q := fun _ => unit) continuousOn_const continuousOn_const ![] ![4, 8] 7 1
    ?_ ?_ ?_ ?_ ?_ ?_ (fun t ht => ?_) ⟨by norm_num, by norm_num⟩ (fun t ht => ?_)
    (fun t ht => ?_) ?_ ?_ ?_ ?_
  any_goals
    (simp [IsRow, Fin.forall_fin_succ, loopSquare, rectangle, straight_places, unit] <;>
      norm_num <;> done)
  all_goals have hu := unit_pos
  · obtain ⟨h₁, h₂⟩ := ramp_middle hab t
    rw [(hx t).2.2.1 (by linarith [ht.1, ht.2])]
    simp only [hs]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  · rw [(hx t).2.2.1 (by linarith [ht.1, ht.2])]
    simp only [hs]
    nlinarith [(ramp_middle hab t).2.1 (by linarith [ht.2])]
  · rw [(hx t).2.2.1 (by linarith [ht.1, ht.2])]
    simp only [hs]
    nlinarith [(ramp_middle hab t).2.2 (by linarith [ht.1])]
  · rw [(hx _).2.2.1 (by norm_num),
      show (21 / 80 : ℝ) = ((3 / 20) + (3 / 8)) / 2 by norm_num,
      heightRamp_middle hab]
    simp only [hs]
    ring
  · rw [cond_true, (hx _).2.2.2.2 (by norm_num) (by norm_num)]
    simp only [hs]
    norm_num

/-- The loop in front of the high strand. -/
private lemma isSlice_frontHigh : IsSlice (stepPicture (loopStrand x y w) (loopSquare B))
    ⟨[(x, true)], .crossing (w, true) (y, false) true, [(w, false)]⟩ (3 / 8) (5 / 8) := by
  have hx := arc_ramps x y w
  have hs := straight_places x y w
  have hab : (3 / 8 : ℝ) < 3 / 5 := by norm_num
  refine isSlice_crossing_stepPicture (m := 39 / 80) (p := fun _ => -unit)
    (q := fun _ => 9 / 2 * unit) continuousOn_const continuousOn_const ![1] ![8] 7 4
    ?_ ?_ ?_ ?_ ?_ ?_ (fun t ht => ?_) ⟨by norm_num, by norm_num⟩ (fun t ht => ?_)
    (fun t ht => ?_) ?_ ?_ ?_ ?_
  any_goals
    (simp [IsRow, Fin.forall_fin_succ, loopSquare, rectangle, straight_places, unit] <;>
      norm_num <;> done)
  all_goals have hu := unit_pos
  · obtain ⟨h₁, h₂⟩ := ramp_middle hab t
    rw [(hx t).2.2.2.1 (by linarith [ht.1, ht.2])]
    simp only [hs]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  · rw [(hx t).2.2.2.1 (by linarith [ht.1, ht.2])]
    simp only [hs]
    nlinarith [(ramp_middle hab t).2.1 (by linarith [ht.2])]
  · rw [(hx t).2.2.2.1 (by linarith [ht.1, ht.2])]
    simp only [hs]
    nlinarith [(ramp_middle hab t).2.2 (by linarith [ht.1])]
  · rw [(hx _).2.2.2.1 (by norm_num),
      show (39 / 80 : ℝ) = ((3 / 8) + (3 / 5)) / 2 by norm_num,
      heightRamp_middle hab]
    simp only [hs]
    ring
  · rw [cond_true, (hx _).2.2.2.2 (by norm_num) (by norm_num)]
    simp only [hs]
    norm_num

/-- The strands and squares of a band with the loop show the slices of its diagram. -/
theorem isWordPicture_loop : IsWordPicture (stepPicture (loopStrand x y w) (loopSquare B))
    (bandDiagram B).slices [(x, true), (y, false)] (-4 + 1 / 64) (4 - 1 / 64) := by
  refine ⟨-33 / 40, ?_, isSlice_low B, -29 / 40, ?_, isSlice_high B, -5 / 8, ?_, isSlice_bottom B,
    -3 / 8, ?_, isSlice_behindHigh B, -1 / 10, ?_, isSlice_behindLow B, 1 / 10, ?_,
    isSlice_middle B, 3 / 8, ?_, isSlice_frontLow B, 5 / 8, ?_, isSlice_frontHigh B,
    29 / 40, ?_, isSlice_top B, 33 / 40, ?_, isSlice_lowAbove B, 1, ?_, isSlice_highAbove B, ?_⟩
  iterate 11 exact ⟨by norm_num, by norm_num⟩
  refine isWordPicture_nil_stepPicture (s := [(x, true), (y, false)]) ![2, 5] ?_ ?_ ?_
  all_goals
    simp [IsRow, Fin.forall_fin_succ, loopSquare, rectangle, straight_places, unit] <;>
      norm_num

/-- In the coordinates of the cube that it fills, the band with the loop is a drawing of its
diagram. -/
theorem isDrawing_loop : IsDrawing
    (((stepPicture (loopStrand x y w) (loopSquare B)).map
      (axisAffine ![16, 64 / 255, 1 / 2] 0) : SpacePicture κ Coupon).restrict
        {z | z 1 ∈ Icc (-1 : ℝ) 1}) (bandDiagram B) := by
  refine isDrawing_map_axisAffine (a := -4 + 1 / 64) (b := 4 - 1 / 64)
    (fun i => by fin_cases i <;> norm_num) 0 (by norm_num) (by norm_num) ?_ ?_
    (isWordPicture_loop B) (isOfArcs_restrict_stepPicture (by norm_num)
      (fun i _ _ => by fin_cases i <;> norm_num [loopStrand_lo, loopStrand_hi])
      fun i j h t hi hj => loopStrand_point_ne x y w h hi hj)
  · intro z hz _
    have hu : unit = 1 / 128 := rfl
    suffices (-1 / 16 < z 0 ∧ z 0 < 1 / 16) ∧ -2 < z 2 ∧ z 2 < 2 by
      simp only [Matrix.cons_val, PiLp.zero_apply, add_zero, abs_lt]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [this.1.1, this.1.2, this.2.1, this.2.2]
    rcases (mem_points_stepPicture _ _).1 hz with ⟨i, t, -, rfl⟩ | ⟨j, p, rfl⟩
    · simp only [StepStrand.point_apply_zero, StepStrand.point_apply_two]
      by_cases h6 : i = 6
      · subst h6
        show (_ < (backArc w).x t ∧ (backArc w).x t < _) ∧
          _ < (backArc w).w t ∧ (backArc w).w t < _
        obtain ⟨⟨⟨a, b⟩, c, d⟩, -⟩ := backArc_facts w t
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
      by_cases h7 : i = 7
      · subst h7
        show (_ < (frontArc w).x t ∧ (frontArc w).x t < _) ∧
          _ < (frontArc w).w t ∧ (frontArc w).w t < _
        obtain ⟨⟨⟨a, b⟩, -, d⟩, -⟩ := frontArc_facts w t
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> try linarith
        obtain ⟨h1, h2⟩ := heightRamp_mem (7 / 100) (3 / 25) t
        obtain ⟨h3, h4⟩ := heightRamp_mem (3 / 5) (16 / 25) t
        simp only [frontArc, twoRamps]
        rcases le_total t (3 / 5) with h | h
        · rw [heightRamp_of_le (a := 3 / 5) (by norm_num) h]
          linarith
        · rw [heightRamp_of_ge (b := 3 / 25) (by norm_num) (by linarith)]
          linarith
      obtain ⟨a, b⟩ := loopStrand_straight x y w h6 h7 t
      rw [a, b]
      fin_cases i <;> simp [unit] <;> norm_num
    · obtain ⟨⟨h1, h2⟩, -, h3⟩ := loopSquare_mem x y w B j p
      rw [h3]
      fin_cases j <;> simp [unit] at h1 h2 ⊢ <;> (repeat' constructor) <;> linarith
  · rintro _ ⟨j, rfl⟩ p p' -
    obtain ⟨-, ⟨h1, h2⟩, -⟩ := loopSquare_mem x y w B j p'
    fin_cases j <;> simp at h1 h2 ⊢ <;> constructor <;> linarith

variable (close : Coupon [(x, true), (y, false)] []) (start : Coupon [] [(x, true), (y, false)])

/-- In the coordinates of the cube that it fills, the cut band is a drawing of its diagram. -/
theorem isDrawing_cut : IsDrawing
    (((stepPicture (fun a : Bool × Fin 2 => cutStrand a.1 0 (portLevel a.1) x y a.2)
      (fun s : Bool =>
        endSquare s 0 (portLevel s) (bif s then ⟨_, _, start⟩ else ⟨_, _, close⟩))).map
      (axisAffine ![16, 64 / 255, 1 / 2] 0) : SpacePicture κ Coupon).restrict
        {z | z 1 ∈ Icc (-1 : ℝ) 1}) (cutDiagram close start) := by
  have hd := fun s k t => ((cutStrand_data (κ := κ) s 0 (portLevel s) x y k).2.2 t)
  refine isDrawing_map_axisAffine (a := -4 + 1 / 64) (b := 4 - 1 / 64)
    (fun i => by fin_cases i <;> norm_num) 0 (by norm_num) (by norm_num) ?_ ?_
    ⟨0, ⟨by norm_num, by norm_num⟩,
      isSlice_coupon_places (p := fun _ => -8 * unit) (q := fun _ => 8 * unit) continuousOn_const
        continuousOn_const false ![] ![] ![(false, 0), (false, 1)] ![] rfl ?_ (isRow_nil _ _ _)
        (isRow_nil _ _ _) (fun i => i.elim0) (fun i => i.elim0) ?_ ?_ (fun i => i.elim0) ?_ ?_,
      4 - 3 / 128, ⟨by norm_num, by norm_num⟩,
      isSlice_coupon_places (p := fun _ => -8 * unit) (q := fun _ => 8 * unit) continuousOn_const
        continuousOn_const true ![] ![] ![] ![(true, 0), (true, 1)] rfl ?_ (isRow_nil _ _ _)
        (isRow_nil _ _ _) (fun i => i.elim0) (fun i => i.elim0) ?_ (fun i => i.elim0) ?_ ?_ ?_,
      isWordPicture_nil_stepPicture (s := [(x, true), (y, false)]) ![(true, 0), (true, 1)]
        ?_ ?_ ?_⟩
    (isOfArcs_restrict_stepPicture (by norm_num) (fun a _ _ => by
        obtain ⟨⟨h1, h2⟩, -⟩ := cutStrand_data (κ := κ) a.1 0 (portLevel a.1) x y a.2
        rw [h1, h2]
        rcases a with ⟨s, k⟩
        fin_cases k <;> cases s <;> norm_num [portLevel])
      fun a a' h t ha ha' => cutStrand_point_ne x y x y h ha ha')
  · intro z hz _
    simp only [Matrix.cons_val, PiLp.zero_apply, add_zero, abs_lt]
    rcases (mem_points_stepPicture _ _).1 hz with ⟨⟨s, k⟩, t, -, rfl⟩ | ⟨s, p, rfl⟩
    · simp only [StepStrand.point_apply_zero, StepStrand.point_apply_two, hd]
      fin_cases k <;> norm_num [unit]
    · obtain ⟨⟨h1, h2⟩, -, h3⟩ := portSquare_mem s 0 (portLevel s) 2
        (bif s then ⟨_, _, start⟩ else ⟨_, _, close⟩) p
      simp [portSquare] at h1 h2 h3
      rw [h3]
      norm_num [unit] at h1 h2 ⊢
      (repeat' constructor) <;> linarith
  · rintro _ ⟨s, rfl⟩ p p' -
    obtain ⟨-, ⟨h1, h2⟩, -⟩ := portSquare_mem s 0 (portLevel s) 2
      (bif s then ⟨_, _, start⟩ else ⟨_, _, close⟩) p'
    cases s <;> simp [portSquare, portLevel] at h1 h2 ⊢ <;> constructor <;> linarith
  all_goals
    simp [IsRow, Fin.forall_fin_succ, Prod.forall, Bool.forall_bool, cutStrand, straight,
      StepStrand.vertical, endSquare, rectangle, portLevel, unit] <;>
      norm_num

end Canon.Skein.ProbeLayout

end

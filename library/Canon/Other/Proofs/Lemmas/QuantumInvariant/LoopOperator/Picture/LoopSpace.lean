import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.Picture
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.Gates

/-!
# Which side of the holes the loops of the picture take

Over the window of a hole that it passes beyond, a loop is near the axis or moving out on the two
sides and beyond the hole in the middle; elsewhere it is near the axis. The radii that do this at
one angle form an interval, so any two families of radii that do it give homotopic loops.

## Main results

* `Canon.LoopOperator.Picture.near_loopPosition`: the loops of the picture;
* `Canon.LoopOperator.Picture.Near.mem`: such radii give points of the handlebody.
-/

noncomputable section

open Finset
open scoped Real

namespace Canon.LoopOperator.Picture

open BraidSchedule DiscPolar

variable {g k : ℕ}

/-- The time of the ray at an offset from the centre of a hole. -/
def cut (e : Fin g) (u : ℝ) : ℝ := sectorTime g (holeCentre e + u)

lemma cut_mem (e : Fin g) (u : ℝ) : cut e u ∈ Set.Ioo (0 : ℝ) (1 / 2) := sectorTime_mem g _

lemma cut_lt_cut (e : Fin g) {u v : ℝ} (h : u < v) : cut e v < cut e u :=
  sectorTime_strictAnti g (by linarith)

lemma cut_le_cut (e : Fin g) {u v : ℝ} (h : u ≤ v) : cut e v ≤ cut e u :=
  (sectorTime_strictAnti g).antitone (by linarith)

/-- The holes are met in their order. -/
lemma cut_le_of_lt {e e' : Fin g} (h : e < e') : cut e (-(3 / 2)) ≤ cut e' (3 / 2) := by
  refine (sectorTime_strictAnti g).antitone ?_
  have : ((e'.rev : ℕ) : ℝ) + 1 ≤ (e.rev : ℕ) := by exact_mod_cast Fin.rev_lt_rev.2 h
  simp only [holeCentre]
  linarith

/-- How far out a loop may be over a hole. -/
def reach (e : Fin g) : ℝ := holeDistance g e.rev + 21 / 20

/-- A radius at a time for a loop that passes beyond the holes of `S`. -/
def Near (S : Finset (Fin g)) (t r : ℝ) : Prop :=
  (∀ e ∈ S, t ∈ Set.Icc (cut e (3 / 2)) (cut e (-(3 / 2))) → r ∈ Set.Icc 0 (reach e) ∧
      (t ∈ Set.Icc (cut e (29 / 20)) (cut e (-(29 / 20))) → holeDistance g e.rev + 1 < r)) ∧
    ((∀ e ∈ S, t ∉ Set.Icc (cut e (3 / 2)) (cut e (-(3 / 2)))) → r ∈ Set.Icc 0 (1 / 4))

/-- The ray of a time in a window. -/
lemma exists_cut_eq {e : Fin g} {t a b : ℝ} (ht : t ∈ Set.Icc (cut e b) (cut e a)) :
    ∃ u ∈ Set.Icc a b, cut e u = t := by
  obtain ⟨x, hx, e'⟩ := exists_sectorTime_eq ht
  exact ⟨x - holeCentre e, ⟨by linarith [hx.1], by linarith [hx.2]⟩, by simp [cut, e']⟩

variable {S : Finset (Fin g)} {t r r' : ℝ}

/-- Such radii give points of the disc with holes. -/
lemma Near.mem (h : Near S t r) : polar g r t ∈ interior (discWithHoles g) := by
  by_cases hw : ∃ e ∈ S, t ∈ Set.Icc (cut e (3 / 2)) (cut e (-(3 / 2)))
  · obtain ⟨e, he, hte⟩ := hw
    obtain ⟨⟨h0, hr⟩, hmid⟩ := h.1 e he hte
    obtain ⟨u, hu, rfl⟩ := exists_cut_eq hte
    have hx : |holeCentre e + u - 3 * ((e.rev : ℝ) + 1)| ≤ 3 / 2 := by
      rw [holeCentre, add_sub_cancel_left, abs_le]; exact ⟨by linarith [hu.1], hu.2⟩
    rcases le_or_gt |u| (29 / 20) with h' | h'
    · exact mem_interior_beyond e.rev hx (hmid ⟨cut_le_cut e (abs_le.1 h').2,
        cut_le_cut e (abs_le.1 h').1⟩) hr
    · refine mem_interior_side e.rev hx ?_ h0 hr
      rw [holeCentre, add_sub_cancel_left]
      exact h'.le
  · simp only [not_exists, not_and] at hw
    exact mem_interior_of_le (h.2 hw).1 (h.2 hw).2 _

/-- Between two such radii all are. -/
lemma Near.segment (h : Near S t r) (h' : Near S t r') {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Near S t ((1 - s) * r + s * r') := by
  have hs' : 0 ≤ 1 - s := by linarith [hs.2]
  refine ⟨fun e he ht => ⟨?_, fun hm => ?_⟩, fun hw => ?_⟩
  · exact convex_Icc _ _ (h.1 e he ht).1 (h'.1 e he ht).1 hs' hs.1 (by ring)
  · exact convex_Ioi _ (Set.mem_Ioi.2 ((h.1 e he ht).2 hm)) (Set.mem_Ioi.2 ((h'.1 e he ht).2 hm))
      hs' hs.1 (by ring)
  · exact convex_Icc _ _ (h.2 hw) (h'.2 hw) hs' hs.1 (by ring)

/-- Excursions from a lane, each inside the window of its hole, add to such a radius. -/
lemma near_add_sum {L : ℝ} (hL : L ∈ Set.Icc (0 : ℝ) (1 / 4)) (h : Fin g → ℝ)
    (hout : ∀ e ∈ S, t ∉ Set.Ioo (cut e (3 / 2)) (cut e (-(3 / 2))) → h e = 0)
    (hin : ∀ e ∈ S, t ∈ Set.Icc (cut e (3 / 2)) (cut e (-(3 / 2))) →
      L + h e ∈ Set.Icc 0 (reach e) ∧ (t ∈ Set.Icc (cut e (29 / 20)) (cut e (-(29 / 20))) →
        holeDistance g e.rev + 1 < L + h e)) :
    Near S t (L + ∑ e ∈ S, h e) := by
  refine ⟨fun e he ht => ?_, fun hw => ?_⟩
  · rw [Finset.sum_eq_single_of_mem e he fun e' he' hne => hout e' he' fun ht' => ?_]
    · exact hin e he ht
    · rcases lt_or_gt_of_ne hne with hlt | hlt
      · linarith [cut_le_of_lt hlt, ht'.2, ht.1]
      · linarith [cut_le_of_lt hlt, ht'.1, ht.2]
  · rw [Finset.sum_eq_zero fun e he => hout e he fun h' => hw e he (Set.Ioo_subset_Icc_self h'),
      add_zero]
    exact hL

/-- Up from `a` to `b` and down from `c` to `d`. -/
def pulse (a b c d t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) / (b - a)) - Real.smoothTransition ((t - c) / (d - c))

section Pulse

variable {a b c d : ℝ} (hab : a < b) (hbc : b ≤ c) (hcd : c < d) (t : ℝ)

@[fun_prop]
lemma continuous_pulse : Continuous (pulse a b c d) := by
  unfold pulse; fun_prop

include hab hbc hcd

lemma pulse_mem : pulse a b c d t ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨sub_nonneg.2 ?_, by
    linarith [Real.smoothTransition.le_one ((t - a) / (b - a)),
      Real.smoothTransition.nonneg ((t - c) / (d - c)),
      show pulse a b c d t = Real.smoothTransition ((t - a) / (b - a)) -
        Real.smoothTransition ((t - c) / (d - c)) from rfl]⟩
  rcases le_or_gt t c with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith) : (t - c) / (d - c) ≤ 0)]
    exact Real.smoothTransition.nonneg _
  · rw [Real.smoothTransition.one_of_one_le
      ((one_le_div (by linarith)).2 (by linarith) : 1 ≤ (t - a) / (b - a))]
    exact Real.smoothTransition.le_one _

lemma pulse_eq_zero (ht : t ≤ a ∨ d ≤ t) : pulse a b c d t = 0 := by
  rcases ht with ht | ht
  · rw [pulse, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
      Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), sub_zero]
  · rw [pulse, Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)),
      Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)), sub_self]

end Pulse

lemma pulse_eq_one {a b c d t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc b c) (hcd : c < d) :
    pulse a b c d t = 1 := by
  rw [pulse,
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith [ht.1])),
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) (by linarith))]
  norm_num

/-- The moves of one item among steps of distinct items. -/
lemma exists_track_spread {m : ℕ} {i : Fin m} {p : ℝ × ℝ} :
    ∀ {a b : ℝ} (l : List (Fin m × (ℝ × ℝ))), a < b → (l.map Prod.fst).Nodup → (i, p) ∈ l →
      ∃ s u, a ≤ s ∧ s < u ∧ u ≤ b ∧ track i (spread a b l) = [(s, u, p)]
  | _, _, [], _, _, h => by simp at h
  | a, b, (j, q) :: l, hab, hnd, h => by
    set d := (b - a) / (2 * (l.length : ℝ) + 2) with hd
    have hd0 : 0 < d := div_pos (by linarith) (by positivity)
    have hdb : a + d < b := by
      have : d * (2 * (l.length : ℝ) + 2) = b - a := div_mul_cancel₀ _ (by positivity)
      nlinarith [Nat.cast_nonneg (α := ℝ) l.length]
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 h with he | he
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      have hrest : track i (spread (a + d) b l) = [] := track_spread_eq_nil _ _ _ _
        fun s hs e => hnd.1 (List.mem_map.2 ⟨s, hs, e⟩)
      refine ⟨a + d / 2, a + d, by linarith, by linarith, by linarith, ?_⟩
      simp only [track] at hrest ⊢
      simp [spread, ← hd, hrest]
    · have hji : j ≠ i := fun e => hnd.1 (List.mem_map.2 ⟨_, he, e.symm⟩)
      obtain ⟨s, u, h1, h2, h3, h4⟩ := exists_track_spread l hdb hnd.2 he
      refine ⟨s, u, by linarith, h2, h3, ?_⟩
      simp only [track] at h4 ⊢
      simpa [spread, ← hd, hji] using h4

/-- A track of excursions from one point and back adds their pulses. -/
lemma follow_flatMap_excursions {α : Type*} [DecidableEq α] (p : ℝ × ℝ) (S : Finset α)
    (B : α → ℝ × ℝ) (u : α → ℝ × ℝ × ℝ × ℝ) (t : ℝ) : ∀ l : List α,
    follow p (l.flatMap fun e => if e ∈ S then
        [((u e).1, (u e).2.1, B e), ((u e).2.2.1, (u e).2.2.2, p)] else []) t =
      p + ((l.filter fun e => decide (e ∈ S)).map fun e =>
        pulse (u e).1 (u e).2.1 (u e).2.2.1 (u e).2.2.2 t • (B e - p)).sum
  | [] => by simp [follow]
  | e :: l => by
    by_cases he : e ∈ S
    · simp only [List.flatMap_cons, he, if_true, List.cons_append, List.nil_append, follow,
        follow_flatMap_excursions p S B u t l, List.filter_cons, decide_true, List.map_cons,
        List.sum_cons, pulse, sub_smul, smul_sub]
      abel
    · simp only [List.flatMap_cons, he, if_false, List.nil_append,
        follow_flatMap_excursions p S B u t l, List.filter_cons, decide_false]
      simp

/-- The loops of the picture take the sides of their holes. -/
lemma near_loopPosition (S : Fin k → Finset (Fin g)) (a : Fin k) {t : ℝ}
    (ht : Int.fract t = t) :
    Near (S a) t (loopPosition S a t).1 ∧ (loopPosition S a t).2 = loopHeight a := by
  classical
  have hnd : ∀ {f : Fin k → ℝ × ℝ} (l : List (Fin k)), l.Nodup →
      ((l.map fun b => (b, f b)).map Prod.fst).Nodup := fun l hl => by
    simpa [List.map_map, Function.comp_def] using hl
  have hl : ∀ e : Fin g, (outerLoops S e).Nodup := fun e => (List.nodup_finRange k).filter _
  have hblock : ∀ e : Fin g, ∃ u : ℝ × ℝ × ℝ × ℝ, (e ∈ S a → cut e (3 / 2) ≤ u.1 ∧ u.1 < u.2.1 ∧
      u.2.1 ≤ cut e (29 / 20) ∧ cut e (-(29 / 20)) ≤ u.2.2.1 ∧ u.2.2.1 < u.2.2.2 ∧
      u.2.2.2 ≤ cut e (-(3 / 2))) ∧
      track a (spread (sectorTime g (holeCentre e + 3 / 2)) (sectorTime g (holeCentre e + 29 / 20))
          ((outerLoops S e).reverse.map fun b =>
            (b, (beyondLane (holeDistance g e.rev) b, loopHeight b)))) ++
        track a (spread (sectorTime g (holeCentre e - 29 / 20))
          (sectorTime g (holeCentre e - 3 / 2))
          ((outerLoops S e).map fun b => (b, (loopLane b, loopHeight b)))) =
      if e ∈ S a then [(u.1, u.2.1, (beyondLane (holeDistance g e.rev) a, loopHeight a)),
        (u.2.2.1, u.2.2.2, (loopLane a, loopHeight a))] else [] := by
    intro e
    have hmem : a ∈ outerLoops S e ↔ e ∈ S a := by simp [outerLoops]
    by_cases he : e ∈ S a
    · obtain ⟨s₁, u₁, h1, h2, h3, e₁⟩ := exists_track_spread (i := a)
        (p := (beyondLane (holeDistance g e.rev) a, loopHeight a)) _
        (cut_lt_cut e (by norm_num : (29 / 20 : ℝ) < 3 / 2))
        (hnd (f := fun b => (beyondLane (holeDistance g e.rev) b, loopHeight b))
          _ (List.nodup_reverse.2 (hl e))) (List.mem_map.2 ⟨a, by simpa using hmem.2 he, rfl⟩)
      obtain ⟨s₂, u₂, h4, h5, h6, e₂⟩ := exists_track_spread (i := a)
        (p := (loopLane a, loopHeight a)) _
        (cut_lt_cut e (by norm_num : -(3 / 2 : ℝ) < -(29 / 20)))
        (hnd (f := fun b => (loopLane b, loopHeight b)) _ (hl e))
        (List.mem_map.2 ⟨a, hmem.2 he, rfl⟩)
      simp only [cut, ← sub_eq_add_neg] at e₁ e₂
      exact ⟨(s₁, u₁, s₂, u₂), fun _ => ⟨h1, h2, h3, h4, h5, h6⟩, by
        rw [if_pos he, e₁, e₂]; rfl⟩
    · refine ⟨0, fun h => absurd h he, ?_⟩
      rw [if_neg he, track_spread_eq_nil _ _ _ _ ?_, track_spread_eq_nil _ _ _ _ ?_]
      · rfl
      all_goals
        intro s hs e'
        simp only [List.mem_map, List.mem_reverse] at hs
        obtain ⟨b, hb, rfl⟩ := hs
        subst e'
        exact he (hmem.1 hb)
  choose u hu htrack using hblock
  have hpos : loopPosition S a t = (loopLane a, loopHeight a) + ∑ e ∈ S a,
      pulse (u e).1 (u e).2.1 (u e).2.2.1 (u e).2.2.2 t •
        ((beyondLane (holeDistance g e.rev) a, loopHeight a) - (loopLane a, loopHeight a)) := by
    rw [loopPosition, ht, loopTrack]
    simp only [htrack]
    rw [follow_flatMap_excursions, ← List.sum_toFinset _ ((List.nodup_finRange g).filter _)]
    congr 2
    ext e
    simp
  simp only [hpos, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, sub_self, smul_eq_mul, mul_zero, sum_const_zero,
    add_zero, and_true]
  obtain ⟨hL0, hL1⟩ := loopLane_mem a
  refine near_add_sum ⟨hL0.le, hL1⟩ _ (fun e he ht => ?_) fun e he ht => ?_
  all_goals obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hu e he
  all_goals have h34 : (u e).2.1 ≤ (u e).2.2.1 :=
    h3.trans ((cut_le_cut e (by norm_num)).trans h4)
  · rw [pulse_eq_zero h2 h34 h5, zero_mul]
    rcases le_or_gt t (cut e (3 / 2)) with h | h
    · exact .inl (h.trans h1)
    · exact .inr (h6.trans (not_lt.1 fun h' => ht ⟨h, h'⟩))
  · obtain ⟨hB0, hB1⟩ := beyondLane_mem (holeDistance g e.rev) a
    obtain ⟨hq0, hq1⟩ := pulse_mem h2 h34 h5 t
    have := (holeDistance_mem e.rev).1
    refine ⟨⟨by nlinarith, by rw [reach]; nlinarith⟩, fun hm => ?_⟩
    rw [pulse_eq_one h2 ⟨h3.trans hm.1, hm.2.trans h4⟩ h5]
    linarith

end Canon.LoopOperator.Picture

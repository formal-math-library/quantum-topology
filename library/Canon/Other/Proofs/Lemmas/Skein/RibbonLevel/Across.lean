import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.CutSize
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.LevelPath

/-!
# The level above a height

The segments that go on upwards from a height form its level, also at the bottom, where they begin
there. The level at the start of a slab is made of the segments through the height of the event
and its legs below, that at the end of the slab of the same and the legs above.

## Main definitions

* `Canon.Skein.RibbonLevel.Layout.Across`: the segments that go on upwards from a height.
* `Canon.Skein.RibbonLevel.Layout.endsAt`: their ends, from left to right.
* `Canon.Skein.RibbonLevel.Layout.belowEquiv`, `Canon.Skein.RibbonLevel.Layout.aboveEquiv`: the
  levels at the two sides of a slab.
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

namespace Layout

variable (L : Layout S)

/-- The segments that go on upwards from a height. -/
abbrev Across (p : ℝ) : Type :=
  {k : Fin S.numSegments // L.pos (L.lowNode k) 1 ≤ p ∧ p < L.pos (L.highNode k) 1}

instance (p : ℝ) : Fintype (L.Across p) := Fintype.ofFinite _

/-- The colours and directions of the segments that go on from a height. -/
def acrossEnd (p : ℝ) (k : L.Across p) : TangleEnd κ := L.segmentEnd k.1

/-- The level of the segments that go on from a height. -/
def acrossLevel (p : ℝ) : Level (L.Across p) := fun k => L.levelPoint k.1 p p

/-- The ends of the level above a height, from left to right. -/
def endsAt (p : ℝ) : List (TangleEnd κ) := levelEnds (L.acrossEnd p) (L.acrossLevel p)

variable {L}

theorem dir_ne_zero_across {p : ℝ} (k : L.Across p) : L.dir k.1 1 ≠ 0 := fun e => by
  have := k.2.1.trans_lt k.2.2
  simp [lowNode, highNode, e] at this

theorem reaches_across {p : ℝ} (k : L.Across p) : L.Reaches k.1 p :=
  (L.reaches_iff (dir_ne_zero_across k)).2 ⟨k.2.1, k.2.2.le⟩

/-- Which segments go on upwards from a height, whichever of the two ends is lower. -/
theorem across_iff_mem_Ico {p : ℝ} {k : Fin S.numSegments} :
    (L.pos (L.lowNode k) 1 ≤ p ∧ p < L.pos (L.highNode k) 1) ↔
      (L.pos (S.node k false) 1 ≤ p ∧ p < L.pos (S.node k true) 1) ∨
        (L.pos (S.node k true) 1 ≤ p ∧ p < L.pos (S.node k false) 1) := by
  have := L.dir_apply_one k
  rcases lt_trichotomy (L.dir k 1) 0 with h | h | h
  · simp [lowNode, highNode, h, h.not_gt]
    intros
    constructor <;> linarith
  · rw [show L.pos (S.node k true) 1 = L.pos (S.node k false) 1 by linarith]
    simp [lowNode, highNode, h]
  · simp [lowNode, highNode, h, h.not_gt]
    intros
    constructor <;> linarith

variable (hL : L.IsAdmissible)
include hL

/-- The level above a height where no vertex or coupon lies is a level. -/
theorem IsAdmissible.isLevel_acrossLevel {p : ℝ} (hp : ∀ a, L.height a ≠ p) :
    IsLevel (L.acrossLevel p) :=
  ⟨fun k k' e => Subtype.ext (hL.levelPoint_injective (reaches_across k) (reaches_across k')
    hp e), fun k => hL.levelPoint_snd_ne_zero (reaches_across k) p⟩

section Slab

variable {a : S.EventNode} {p q : ℝ} (h : L.IsSlab a p q)
include h

/-- The segments at the start of a slab: those through the height of the event and the legs
below. -/
def belowEquiv : L.Crossing (L.height a) ⊕ Fin (L.eventAt a).event.src.length ≃ L.Across p :=
  Equiv.ofBijective
    (Sum.elim (fun k => ⟨k.1, (h.crossing_bounds k).1,
        h.lt_height.trans_le (h.height_lt.le.trans (h.crossing_bounds k).2)⟩)
      fun j => ⟨(L.eventAt a).below j,
        ((L.reaches_iff (h.reaches_below hL j (left_mem_Icc.2 h.lt_height.le)).2).1
            (h.reaches_below hL j (left_mem_Icc.2 h.lt_height.le))).1,
        by rw [(hL.mem_below_iff (h.isSloped hL) _).1 ⟨j, rfl⟩, ← L.height_eq]; exact h.lt_height⟩)
    (by
      refine ⟨?_, fun k => ?_⟩
      · rintro (k | i) (k' | j) e <;> simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at e
        · exact congrArg Sum.inl (Subtype.ext e)
        · have := (L.crossing_iff (L.reaches_of_crossing k).2).1 k.2
          rw [e, (hL.mem_below_iff (h.isSloped hL) _).1 ⟨j, rfl⟩, ← L.height_eq] at this
          exact absurd this.2 (lt_irrefl _)
        · have := (L.crossing_iff (L.reaches_of_crossing k').2).1 k'.2
          rw [← e, (hL.mem_below_iff (h.isSloped hL) _).1 ⟨i, rfl⟩, ← L.height_eq] at this
          exact absurd this.2 (lt_irrefl _)
        · exact congrArg Sum.inr (hL.below_injective a e)
      · by_cases e : L.highNode k.1 = Shape.eventNode a
        · obtain ⟨j, hj⟩ := (hL.mem_below_iff (h.isSloped hL) _).2 e
          exact ⟨.inr j, Subtype.ext hj⟩
        · refine ⟨.inl ⟨k.1, (L.crossing_iff (dir_ne_zero_across k)).2
              ⟨k.2.1.trans_lt h.lt_height, ?_⟩⟩, rfl⟩
          exact h.height_lt.trans_le ((h.node_outside e).resolve_left k.2.2.not_ge))

/-- The segments at the end of a slab: those through the height of the event and the legs
above. -/
def aboveEquiv (hq : q < 1) :
    L.Crossing (L.height a) ⊕ Fin (L.eventAt a).event.tgt.length ≃ L.Across q :=
  have upper : ∀ k, L.Reaches k q → L.pos (L.lowNode k) 1 ≤ q ∧ q < L.pos (L.highNode k) 1 :=
    fun k hk => by
      obtain ⟨hl, hg⟩ := (L.reaches_iff hk.2).1 hk
      refine ⟨hl, hg.lt_of_ne fun e => ?_⟩
      obtain ⟨b, hb⟩ | ⟨i, hi⟩ := S.exists_eventNode_or_end (L.highNode k)
      · rw [← hb, ← L.height_eq] at e
        exact h.height_ne (right_mem_Icc.2 (h.lt_height.le.trans h.height_lt.le))
          h.height_lt.ne' b e.symm
      · rcases i with i | i
        · simp [hi, pos] at e
          linarith [h.neg_one_le, h.lt_height, h.height_lt]
        · simp [hi, pos] at e
          linarith
  Equiv.ofBijective
    (Sum.elim
      (fun k => ⟨k.1, upper _ (h.reaches_crossing k
        (right_mem_Icc.2 (h.lt_height.le.trans h.height_lt.le)))⟩)
      fun j => ⟨(L.eventAt a).above j,
        upper _ (h.reaches_above hL j (right_mem_Icc.2 h.height_lt.le))⟩)
    (by
      refine ⟨?_, fun k => ?_⟩
      · rintro (k | i) (k' | j) e <;> simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at e
        · exact congrArg Sum.inl (Subtype.ext e)
        · have := (L.crossing_iff (L.reaches_of_crossing k).2).1 k.2
          rw [e, (hL.mem_above_iff (h.isSloped hL) _).1 ⟨j, rfl⟩, ← L.height_eq] at this
          exact absurd this.1 (lt_irrefl _)
        · have := (L.crossing_iff (L.reaches_of_crossing k').2).1 k'.2
          rw [← e, (hL.mem_above_iff (h.isSloped hL) _).1 ⟨i, rfl⟩, ← L.height_eq] at this
          exact absurd this.1 (lt_irrefl _)
        · exact congrArg Sum.inr (hL.above_injective a e)
      · by_cases e : L.lowNode k.1 = Shape.eventNode a
        · obtain ⟨j, hj⟩ := (hL.mem_above_iff (h.isSloped hL) _).2 e
          exact ⟨.inr j, Subtype.ext hj⟩
        · refine ⟨.inl
              ⟨k.1, (L.crossing_iff (dir_ne_zero_across k)).2 ⟨?_, h.height_lt.trans k.2.2⟩⟩, rfl⟩
          rcases (h.node_outside e) with hl | hl
          · exact hl.trans_lt h.lt_height
          · have he : L.pos (L.lowNode k.1) 1 = q := le_antisymm k.2.1 hl
            obtain ⟨b, hb⟩ | ⟨i, hi⟩ := S.exists_eventNode_or_end (L.lowNode k.1)
            · rw [← hb, ← L.height_eq] at he
              exact absurd he (h.height_ne (right_mem_Icc.2 (h.lt_height.le.trans h.height_lt.le))
                h.height_lt.ne' b)
            · rcases i with i | i <;> simp [hi, pos] at he <;>
                linarith [h.neg_one_le, h.lt_height, h.height_lt])

theorem coe_belowEquiv (i : L.Crossing (L.height a) ⊕ Fin (L.eventAt a).event.src.length) :
    (belowEquiv hL h i).1 = Sum.elim Subtype.val (L.eventAt a).below i := by
  rcases i with k | j <;> rfl

theorem coe_aboveEquiv (hq : q < 1)
    (i : L.Crossing (L.height a) ⊕ Fin (L.eventAt a).event.tgt.length) :
    (aboveEquiv hL h hq i).1 = Sum.elim Subtype.val (L.eventAt a).above i := by
  rcases i with k | j <;> rfl

/-- The ends below a slab, read through the equivalence. -/
theorem acrossEnd_belowEquiv (i : L.Crossing (L.height a) ⊕ Fin (L.eventAt a).event.src.length) :
    L.acrossEnd p (belowEquiv hL h i) =
      Cluster.belowEnd (L.crossingEnd (L.height a)) (L.eventAt a).event i := by
  rw [acrossEnd, coe_belowEquiv]
  rcases i with k | j
  exacts [rfl, hL.segmentEnd_below a j]

/-- The ends above a slab, read through the equivalence. -/
theorem acrossEnd_aboveEquiv (hq : q < 1)
    (i : L.Crossing (L.height a) ⊕ Fin (L.eventAt a).event.tgt.length) :
    L.acrossEnd q (aboveEquiv hL h hq i) =
      Cluster.aboveEnd (L.crossingEnd (L.height a)) (L.eventAt a).event i := by
  rw [acrossEnd, coe_aboveEquiv]
  rcases i with k | j
  exacts [rfl, hL.segmentEnd_above a j]

/-- At its start the path to the event is the level there. -/
theorem belowPath_start {δ : ℝ} (hδ : δ < L.height a - p)
    (i : L.Crossing (L.height a) ⊕ Fin (L.eventAt a).event.src.length) :
    L.belowPath a (L.eventAt a) δ p i = L.acrossLevel p (belowEquiv hL h i) := by
  rw [acrossLevel, coe_belowEquiv]
  rcases i with k | j
  · rfl
  · simp [belowPath, min_eq_left (by linarith : p ≤ L.height a - δ)]

/-- At its end the path from the event is the level there. -/
theorem abovePath_end (hq : q < 1) {δ : ℝ} (hδ : δ < q - L.height a)
    (i : L.Crossing (L.height a) ⊕ Fin (L.eventAt a).event.tgt.length) :
    L.abovePath a (L.eventAt a) δ q i = L.acrossLevel q (aboveEquiv hL h hq i) := by
  rw [acrossLevel, coe_aboveEquiv]
  rcases i with k | j
  · rfl
  · simp [abovePath, max_eq_left (by linarith : L.height a + δ ≤ q)]

end Slab

/-- The ends of the level above the bottom are those of the bottom. -/
theorem IsAdmissible.endsAt_neg_one : L.endsAt (-1) = levelEnds S.bottom L.bottom := by
  have hlow : ∀ i, L.lowNode (S.segmentAtStop (.inr (.inl i))) = .inr (.inr (.inl i)) := fun i => by
    have ho := hL.outward_start i
    have hn := S.node_segmentAtStop (.inr (.inl i))
    rw [L.outward_eq] at ho
    have hd : L.dir (S.segmentAtStop (.inr (.inl i))) 1 ≠ 0 := fun e => by
      split_ifs at ho <;> simp [e] at ho
    rw [L.lowNode_eq_iff hd]
    cases hb : stopArrives S.bottom S.top (.inr (.inl i) : Stop S.label _ _) <;> rw [hb] at hn ho
    · exact .inl ⟨by simpa using ho, hn⟩
    · exact .inr ⟨by simpa using ho, hn⟩
  have hd : ∀ i, L.dir (S.segmentAtStop (.inr (.inl i))) 1 ≠ 0 := fun i e => by
    have := hL.outward_start i
    rw [L.outward_eq] at this
    split_ifs at this <;> simp [e] at this
  let f : Fin S.numBottom → L.Across (-1) := fun i => ⟨S.segmentAtStop (.inr (.inl i)), by
    have hlt := L.pos_lowNode_lt_highNode (hd i)
    rw [hlow] at hlt ⊢
    simp [pos] at hlt ⊢
    exact hlt⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j e => ?_, fun k => ?_⟩
    · have e' := congrArg (fun k : L.Across (-1) => L.lowNode k.1) e
      simpa [f, hlow] using e'
    · obtain ⟨b, hb⟩ | ⟨i, hi⟩ := S.exists_eventNode_or_end (L.lowNode k.1)
      · exact absurd (by rw [L.height_eq, hb]; exact k.2.1) (hL.height_mem b).1.not_ge
      rcases i with i | j
      · refine ⟨i, Subtype.ext ?_⟩
        exact (S.node_eq_end (b := decide (L.dir (f i).1 1 < 0)) (hlow i) hi).1
      · have := k.2.1
        simp [hi, pos] at this
        norm_num at this
  have hlev := hL.isLevel_acrossLevel fun a => (hL.height_mem a).1.ne'
  rw [endsAt, ← levelEnds_comp (L.acrossEnd (-1)) (Equiv.ofBijective f hf) hlev]
  congr 1
  · funext i
    have ho := hL.outward_start i
    rw [L.outward_eq] at ho
    rw [show stopArrives S.bottom S.top (.inr (.inl i) : Stop S.label _ _) = !(S.bottom i).2
      from rfl] at ho
    refine Prod.ext ?_ ?_
    · change S.colour (S.segmentAtStop (.inr (.inl i))) = _
      unfold Shape.segmentAtStop
      split_ifs
      exacts [S.colour_head _, S.colour_tail _]
    · change decide (0 < L.dir (S.segmentAtStop (.inr (.inl i))) 1) = _
      cases hb : (S.bottom i).2 <;> rw [hb] at ho <;> simp at ho ⊢ <;> linarith
  · funext i
    have e₁ := L.levelPoint_fst_node (hd i)
      (stopArrives S.bottom S.top (.inr (.inl i) : Stop S.label _ _)) (-1)
    have e₂ := L.levelPoint_snd_node (hd i)
      (stopArrives S.bottom S.top (.inr (.inl i) : Stop S.label _ _)) (-1)
    rw [S.node_segmentAtStop] at e₁ e₂
    rw [Shape.frame_segmentAtStop] at e₂
    simp [Shape.stopNode, pos, planeCoords, stopFrame, horizontalPart] at e₁ e₂
    exact Prod.ext e₁ e₂

end Layout

end Canon.Skein.RibbonLevel

end

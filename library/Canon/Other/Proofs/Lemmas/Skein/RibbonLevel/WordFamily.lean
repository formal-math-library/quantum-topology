import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.CutFamily

/-!
# The word of a layout: ends, cuts and families

The word from a level up to the top leads from the ends there to the ends at the top, may be cut
at any level without a vertex or coupon, and slides along the edge when the layout and the level
move without two vertices or coupons passing in height. So the word of a regular layout is the same
all along a continuous family of regular layouts.

## Main definitions

* `Canon.Skein.RibbonLevel.Layout.IsStart`: a level with given vertices and coupons above it.

## Main results

* `Canon.Skein.RibbonLevel.Layout.IsAdmissible.isPath_word`: the ends of the word.
* `Canon.Skein.RibbonLevel.Layout.IsStart.wordIsotopic_wordFrom_cons`: cutting at another level.
* `Canon.Skein.RibbonLevel.Layout.IsStart.wordIsotopic_wordFrom_move`: raising the start.
* `Canon.Skein.RibbonLevel.Layout.IsStart.eventOrder_eq`: the list of a start at the bottom is
  that of all vertices and coupons.
* `Canon.Skein.RibbonLevel.Layout.IsFamily.wordIsotopic_word`: invariance in regular families.
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

namespace Layout

variable (L : Layout S)

/-- A level from which the vertices and coupons above are those of the list, from the lowest to
the highest, none lying on it. -/
structure IsStart (p : ℝ) (l : List S.EventNode) : Prop where
  neg_one_le : -1 ≤ p
  lt_one : p < 1
  sorted : l.Pairwise fun a b => L.height a < L.height b
  lt_height : ∀ a ∈ l, p < L.height a
  height_lt : ∀ a, a ∉ l → L.height a < p

/-- The cut after an event that is half way to the next one, or to the top. -/
def midCut (a : S.EventNode) (l : List S.EventNode) : ℝ :=
  (L.height a + (l.head?.map L.height).getD 1) / 2

theorem wordFrom_cons (p : ℝ) (a : S.EventNode) (l : List S.EventNode) :
    L.wordFrom p (a :: l) = L.slabWord p (L.midCut a l) a ++ L.wordFrom (L.midCut a l) l := rfl

/-- At the height of an end of the graph a segment has the place and the framing of the end. -/
theorem levelPoint_end {k : Fin S.numSegments} (hd : L.dir k 1 ≠ 0) {b : Bool}
    {i : Fin S.numBottom ⊕ Fin S.numTop} (hn : S.node k b = .inr (.inr i)) :
    L.levelPoint k (L.pos (S.node k b) 1) (L.pos (S.node k b) 1) =
      Sum.elim L.bottom L.top i := by
  obtain ⟨a, ha, hk, hb⟩ := S.exists_stop_of_node (k := k) (b := b) (by simp [hn])
  have e₁ := L.levelPoint_fst_node hd b (L.pos (S.node k b) 1)
  have e₂ := L.levelPoint_snd_node hd b (L.pos (S.node k b) 1)
  rw [← hk, ← hb, Shape.frame_segmentAtStop] at e₂
  rw [← hk, ← hb]
  rw [← hk, ← hb] at e₁ hn
  rw [hn] at e₁ e₂ ⊢
  rw [← hk, ← hb, hn] at ha
  rcases a with p | j
  · simp [Shape.stopNode] at ha
  · obtain rfl : j = i := by simpa [Shape.stopNode] using ha
    rcases j with j | j <;>
      · simp [pos, planeCoords, stopFrame, horizontalPart] at e₁ e₂
        simp [pos]
        exact Prod.ext e₁ e₂

variable {L}

namespace IsStart

variable {p : ℝ} {l : List S.EventNode}

theorem height_ne (h : L.IsStart p l) (a : S.EventNode) : L.height a ≠ p := fun e => by
  by_cases ha : a ∈ l
  exacts [(h.lt_height a ha).ne e.symm, (h.height_lt a ha).ne e]

/-- The nodes below a start are those of the events not in the list and the ends at the bottom. -/
theorem pos_le_iff (h : L.IsStart p l) (n : S.Node) :
    L.pos n 1 ≤ p ↔ (∀ a ∈ l, Shape.eventNode a ≠ n) ∧ ∀ j, n ≠ .inr (.inr (.inr j)) := by
  obtain ⟨a, rfl⟩ | ⟨i, rfl⟩ := S.exists_eventNode_or_end n
  · rw [← L.height_eq]
    refine ⟨fun hp => ⟨fun b hb e => ?_, fun j => ?_⟩, fun ⟨hp, _⟩ => ?_⟩
    · have := h.lt_height b hb
      rw [L.height_eq, e, ← L.height_eq] at this
      exact this.not_ge hp
    · rcases a with v | c <;> simp [Shape.eventNode]
    · exact (h.height_lt a fun ha => hp a ha rfl).le
  · have ne : ∀ a, Shape.eventNode (S := S) a ≠ .inr (.inr i) := fun a => by
      rcases a with v | c <;> simp [Shape.eventNode]
    rcases i with i | j
    · simp [pos, h.neg_one_le, ne]
    · simp [pos, h.lt_one]

theorem across_iff (h : L.IsStart p l) {L' : Layout S} {p' : ℝ} (h' : L'.IsStart p' l)
    (k : Fin S.numSegments) :
    (L.pos (L.lowNode k) 1 ≤ p ∧ p < L.pos (L.highNode k) 1) ↔
      (L'.pos (L'.lowNode k) 1 ≤ p' ∧ p' < L'.pos (L'.highNode k) 1) := by
  rw [across_iff_mem_Ico, across_iff_mem_Ico]
  simp only [← not_le, h.pos_le_iff, h'.pos_le_iff]

variable {a : S.EventNode} (hL : L.IsAdmissible)
include hL

theorem lt_midCut (h : L.IsStart p (a :: l)) : L.height a < L.midCut a l := by
  cases l with
  | nil => simp [midCut]; linarith [(hL.height_mem a).2]
  | cons b l =>
    have := (List.pairwise_cons.1 h.sorted).1 b List.mem_cons_self
    simp [midCut]
    linarith

/-- The cut after the first event starts the rest. -/
theorem tail (h : L.IsStart p (a :: l)) : L.IsStart (L.midCut a l) l := by
  have hp := h.lt_height a List.mem_cons_self
  have hlt := h.lt_midCut hL
  obtain ⟨ha, hl⟩ := List.pairwise_cons.1 h.sorted
  have hbelow : ∀ b ∈ l, L.midCut a l < L.height b := by
    cases l with
    | nil => simp
    | cons c l =>
      intro b hb
      have hc : L.height c ≤ L.height b := by
        rcases List.mem_cons.1 hb with rfl | hb
        exacts [le_rfl, ((List.pairwise_cons.1 hl).1 b hb).le]
      have := ha c List.mem_cons_self
      simp [midCut]
      linarith
  refine ⟨by linarith [h.neg_one_le], ?_, hl, hbelow, fun b hb => ?_⟩
  · have := (hL.height_mem a).2
    cases l with
    | nil => simp [midCut]; linarith
    | cons c l =>
      have := (hL.height_mem c).2
      simp [midCut]
      linarith
  · by_cases hba : b = a
    · exact hba ▸ hlt
    · linarith [h.height_lt b (by simp [hba, hb])]

omit hL

/-- Up to a later start there is one slab. -/
theorem isSlab (h : L.IsStart p (a :: l)) {c : ℝ} (hc : L.IsStart c l) (hlt : L.height a < c) :
    L.IsSlab a p c := by
  refine ⟨h.neg_one_le, hc.lt_one.le, h.lt_height a List.mem_cons_self, hlt, fun b hb => ?_⟩
  by_contra hne
  by_cases hl : b ∈ l
  · exact (hc.lt_height b hl).not_ge hb.2
  · exact (h.height_lt b (by simp [hne, hl])).not_ge hb.1

/-- Above the last event the segments across a level end at the top. -/
theorem exists_top (h : L.IsStart p []) (k : L.Across p) :
    ∃ j, L.highNode k.1 = .inr (.inr (.inr j)) := by
  have := k.2.2
  rw [← not_le, h.pos_le_iff] at this
  simpa using this

end IsStart

section Above

variable (hL : L.IsAdmissible)
include hL

theorem IsAdmissible.highNode_segmentAtStop_top (j : Fin S.numTop) :
    L.highNode (S.segmentAtStop (.inr (.inr j))) = .inr (.inr (.inr j)) := by
  have ho := hL.outward_finish j
  have hn := S.node_segmentAtStop (.inr (.inr j))
  rw [L.outward_eq] at ho
  have hd : L.dir (S.segmentAtStop (.inr (.inr j))) 1 ≠ 0 := fun e => by
    split_ifs at ho <;> simp [e] at ho
  rw [L.highNode_eq_iff hd]
  cases hb : stopArrives S.bottom S.top (.inr (.inr j) : Stop S.label _ _) <;> rw [hb] at hn ho
  · exact .inr ⟨by simpa using ho, hn⟩
  · exact .inl ⟨by simpa using ho, hn⟩

/-- Above the last event the level has the ends of the top. -/
theorem IsStart.levelEnds_top {p : ℝ} (h : L.IsStart p []) :
    IsLevel (fun k : L.Across p => L.levelPoint k.1 1 1) ∧
      levelEnds (L.acrossEnd p) (fun k : L.Across p => L.levelPoint k.1 1 1) =
        levelEnds S.top L.top := by
  have hmem : ∀ j, L.pos (L.lowNode (S.segmentAtStop (.inr (.inr j)))) 1 ≤ p ∧
      p < L.pos (L.highNode (S.segmentAtStop (.inr (.inr j)))) 1 := fun j => by
    rw [hL.highNode_segmentAtStop_top, ← not_le, h.pos_le_iff, h.pos_le_iff]
    refine ⟨⟨by simp, fun j' e => ?_⟩, by simp⟩
    have := hL.outward_finish j
    have hd : L.dir (S.segmentAtStop (.inr (.inr j))) 1 ≠ 0 := fun e => by
      rw [L.outward_eq] at this
      split_ifs at this <;> simp [e] at this
    replace this := L.pos_lowNode_lt_highNode hd
    rw [e, hL.highNode_segmentAtStop_top] at this
    simp [pos] at this
  let f : Fin S.numTop → L.Across p := fun j => ⟨_, hmem j⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j e => ?_, fun k => ?_⟩
    · have e' := congrArg (fun k : L.Across p => L.highNode k.1) e
      simpa [f, hL.highNode_segmentAtStop_top] using e'
    · obtain ⟨j, hj⟩ := h.exists_top k
      exact ⟨j, Subtype.ext (S.node_eq_end (b := decide (0 < L.dir (f j).1 1))
        (hL.highNode_segmentAtStop_top j) hj).1⟩
  have hval : ∀ j, L.levelPoint (f j).1 1 1 = L.top j := fun j => by
    have hn := hL.highNode_segmentAtStop_top j
    rw [highNode] at hn
    have := L.levelPoint_end (dir_ne_zero_across (f j)) hn
    rw [hn] at this
    simpa [pos] using this
  have hlev : IsLevel fun k : L.Across p => L.levelPoint k.1 1 1 := by
    refine ⟨fun k k' e => ?_, fun k => ?_⟩
    · obtain ⟨i, rfl⟩ := hf.2 k
      obtain ⟨j, rfl⟩ := hf.2 k'
      simp only [hval] at e
      exact congrArg f (hL.isLevel_top.1 e)
    · obtain ⟨i, rfl⟩ := hf.2 k
      change (L.levelPoint (f i).1 1 1).2 ≠ 0
      rw [hval]
      exact hL.isLevel_top.2 i
  refine ⟨hlev, ?_⟩
  rw [← levelEnds_comp _ (Equiv.ofBijective f hf) hlev]
  congr 1
  · funext j
    have ho := hL.outward_finish j
    rw [L.outward_eq, show stopArrives S.bottom S.top (.inr (.inr j) : Stop S.label _ _) =
      (S.top j).2 from rfl] at ho
    refine Prod.ext ?_ ?_
    · change S.colour (S.segmentAtStop (.inr (.inr j))) = _
      unfold Shape.segmentAtStop
      split_ifs
      exacts [S.colour_head _, S.colour_tail _]
    · change decide (0 < L.dir (S.segmentAtStop (.inr (.inr j))) 1) = _
      cases hb : (S.top j).2 <;> rw [hb] at ho <;> simp at ho ⊢ <;> linarith
  · funext j
    exact hval j

/-- Above the last event the segments across a level reach all the heights up to the top, and
their levels are levels. -/
theorem IsStart.isLevel_above {p : ℝ} (h : L.IsStart p []) {s : ℝ} (hm : s ∈ Icc p 1) :
    IsLevel fun k : L.Across p => L.levelPoint k.1 s s := by
  rcases hm.2.eq_or_lt with rfl | hlt
  · exact (h.levelEnds_top hL).1
  have hfree : ∀ b, L.height b ≠ s := fun b =>
    ((h.height_lt b List.not_mem_nil).trans_le hm.1).ne
  have hr : ∀ k : L.Across p, L.Reaches k.1 s := fun k => by
    obtain ⟨j, hj⟩ := h.exists_top k
    exact (L.reaches_iff (dir_ne_zero_across k)).2 ⟨k.2.1.trans hm.1,
        by rw [hj]; simpa [pos] using hm.2⟩
  exact ⟨fun k k' e => Subtype.ext (hL.levelPoint_injective (hr k) (hr k') hfree e),
    fun k => hL.levelPoint_snd_ne_zero (hr k) s⟩

/-- The word above the last event, read on the segments across its start. -/
theorem IsStart.wordIsotopic_wordFrom_nil {p : ℝ} (h : L.IsStart p []) :
    WordIsotopic (L.endsAt p) (levelEnds S.top L.top)
      (levelWord (L.acrossEnd p) (fun u (k : L.Across p) =>
        L.levelPoint k.1 (p + u * (1 - p)) (p + u * (1 - p))) 0 1)
      (L.wordFrom p []) := by
  have mid : ∀ k : Fin S.numSegments,
      (L.pos (L.lowNode k) 1 ≤ p ∧ p < L.pos (L.highNode k) 1) ↔
        ((L.pos (S.node k false) 1 - (p + 1) / 2) *
          (L.pos (S.node k true) 1 - (p + 1) / 2) < 0) := fun k => by
    have hlo : ∀ n : S.Node, L.pos n 1 ≤ p ↔ L.pos n 1 < (p + 1) / 2 := fun n => by
      refine ⟨fun hn => by linarith [h.lt_one], fun hn => ?_⟩
      obtain ⟨b, rfl⟩ | ⟨i, rfl⟩ := S.exists_eventNode_or_end n
      · rw [← L.height_eq]; exact (h.height_lt b List.not_mem_nil).le
      · rcases i with i | i
        · simp [pos, h.neg_one_le]
        · simp [pos] at hn; linarith [h.lt_one]
    by_cases hd : L.dir k 1 = 0
    · rw [show L.pos (S.node k true) 1 = L.pos (S.node k false) 1 by
        rw [dir_apply_one] at hd; linarith]
      simp [lowNode, highNode, hd, (mul_self_nonneg _).not_gt]
    rw [L.crossing_iff hd, ← hlo]
    refine and_congr_right fun _ => ⟨fun hg => ?_, fun hg => by linarith [h.lt_one]⟩
    have := mt (hlo (L.highNode k)).2 hg.not_ge
    rcases (not_lt.1 this).eq_or_lt with he | hlt
    · obtain ⟨j, hj⟩ := h.exists_top ⟨k, ‹_›, hg⟩
      simp [hj, pos] at he
      linarith [h.lt_one]
    · exact hlt
  let σ : L.Across p ≃ L.Crossing ((p + 1) / 2) := Equiv.subtypeEquivRight mid
  have hc : Continuous fun s (k : L.Crossing ((p + 1) / 2)) => L.levelPoint k.1 s s :=
    continuous_pi fun k =>
      (isFamily_const L).continuous_levelPoint (fun _ => (L.reaches_of_crossing k).2)
      (continuous_const (y := (0 : ℝ))) continuous_id continuous_id
  have hl : ∀ s ∈ Icc p 1, IsLevel fun k : L.Crossing ((p + 1) / 2) => L.levelPoint k.1 s s :=
    fun s hm => ⟨fun k k' e => σ.symm.injective ((h.isLevel_above hL hm).1 e),
      fun k => (h.isLevel_above hL hm).2 (σ.symm k)⟩
  have key := (wordIsotopic_levelWord_relabel (Coupon := Coupon) (L.crossingEnd ((p + 1) / 2)) σ
    zero_le_one (hc.comp (by fun_prop : Continuous fun u : ℝ => p + u * (1 - p))).continuousOn
    fun u hu => hl _ ⟨by nlinarith [hu.1, h.lt_one], by nlinarith [hu.2, h.lt_one]⟩).trans
    (wordIsotopic_levelWord_comp (φ := fun u : ℝ => p + u * (1 - p)) zero_le_one (by fun_prop)
      (fun x _ y _ hxy => by simp only; nlinarith [h.lt_one]) hc.continuousOn
      fun s hm => hl s (by simpa using hm))
  simp only [Function.comp_def, zero_mul, add_zero, one_mul, add_sub_cancel] at key
  refine WordIsotopic.cast (key.trans (.of_eq key.isPath_right ?_)) ?_ ?_
  · simp [wordFrom]
  · rw [← levelEnds_comp _ σ (hl p (left_mem_Icc.2 h.lt_one.le))]
    rfl
  · rw [← levelEnds_comp _ σ (hl 1 (right_mem_Icc.2 h.lt_one.le))]
    exact (h.levelEnds_top hL).2

/-- The word from a start leads from the ends there to those at the top. -/
theorem IsStart.isPath_wordFrom : ∀ {p : ℝ} {l : List S.EventNode}, L.IsStart p l →
    IsPath (L.endsAt p) (L.wordFrom p l) (levelEnds S.top L.top)
  | _, [], h => (h.wordIsotopic_wordFrom_nil hL).isPath_right
  | _, _ :: _, h =>
    (hL.isPath_slabWord (h.isSlab (h.tail hL) (h.lt_midCut hL))
      (h.tail hL).lt_one).append (isPath_wordFrom (h.tail hL))

end Above

section Family

variable {L : ℝ → Layout S} (hF : IsFamily L)
  (hL : ∀ t, (L t).IsAdmissible)
include hF hL

/-- The word from a moving start slides along the edge there. -/
theorem IsFamily.wordIsotopic_wordFrom : ∀ {l : List S.EventNode} {p : ℝ → ℝ}, Continuous p →
    (∀ t, (L t).IsStart (p t) l) →
    WordIsotopic ((L 0).endsAt (p 0)) (levelEnds S.top (L 0).top)
      ((L 0).wordFrom (p 0) l) (edgeWord L p ++ (L 1).wordFrom (p 1) l)
  | [], p, hp, h => by
    have hset : ∀ k t,
        ((L 0).pos ((L 0).lowNode k) 1 ≤ p 0 ∧ p 0 < (L 0).pos ((L 0).highNode k) 1) ↔
          ((L t).pos ((L t).lowNode k) 1 ≤ p t ∧ p t < (L t).pos ((L t).highNode k) 1) :=
      fun k t => (h 0).across_iff (h t) k
    have hk : ∀ (k : (L 0).Across (p 0)) t, (L t).dir k.1 1 ≠ 0 := fun k t =>
      dir_ne_zero_across (L := L t) ⟨k.1, (hset k.1 t).1 k.2⟩
    let H : ℝ × ℝ → Level ((L 0).Across (p 0)) := fun x k =>
      (L x.1).levelPoint k.1 (p x.1 + x.2 * (1 - p x.1)) (p x.1 + x.2 * (1 - p x.1))
    have hs' : Continuous fun x : ℝ × ℝ => p x.1 + x.2 * (1 - p x.1) := by fun_prop
    have hH : Continuous H :=
      continuous_pi fun k => hF.continuous_levelPoint (hk k) continuous_fst hs' hs'
    let τ : ∀ t, (L 0).Across (p 0) ≃ (L t).Across (p t) := fun t =>
      Equiv.subtypeEquivRight fun k => hset k t
    have hHl : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, IsLevel (H x) := fun x hx =>
      have hl := (h x.1).isLevel_above (hL x.1) (s := p x.1 + x.2 * (1 - p x.1))
        ⟨by nlinarith [hx.2.1, (h x.1).lt_one], by nlinarith [hx.2.2, (h x.1).lt_one]⟩
      ⟨fun k k' e => (τ x.1).injective (hl.1 e), fun k => hl.2 (τ x.1 k)⟩
    have o : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have i : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have word : ∀ {φ : ℝ → ℝ × ℝ}, Continuous φ →
        MapsTo φ (Icc 0 1) (Icc 0 1 ×ˢ Icc 0 1) →
        IsLevelWord ((L 0).acrossEnd (p 0)) (fun s => H (φ s)) 0 1
          (levelWord (Coupon := Coupon) ((L 0).acrossEnd (p 0)) (fun s => H (φ s)) 0 1) :=
      fun hφ hm => isLevelWord_levelWord zero_le_one (hH.comp hφ).continuousOn
        fun s hs => hHl _ (hm hs)
    have key := wordIsotopic_square zero_le_one zero_le_one hH.continuousOn hHl
      (word (φ := fun t => (t, 0)) (by fun_prop) fun t ht => ⟨ht, o⟩)
      (word (φ := fun u => (1, u)) (by fun_prop) fun u hu => ⟨i, hu⟩)
      (word (φ := fun u => (0, u)) (by fun_prop) fun u hu => ⟨o, hu⟩)
      (word (φ := fun t => (t, 1)) (by fun_prop) fun t ht => ⟨ht, i⟩)
    -- the top does not move
    have htop : ∀ t ∈ Icc (0 : ℝ) 1, H (t, 1) = H (0, 1) := fun t _ => by
      funext k
      obtain ⟨j, hj⟩ := (h 0).exists_top k
      have val : ∀ t, (L t).levelPoint k.1 1 1 = (L 0).top j := fun t => by
        have hj' : (L t).highNode k.1 = .inr (.inr (.inr j)) := by
          rw [← hj]
          simp only [highNode, hF.dir_pos_iff (hk k) t]
        rw [highNode] at hj'
        have := (L t).levelPoint_end (hk k t) hj'
        rw [hj'] at this
        simpa [pos, hF.top_eq t] using this
      simp [H, val]
    have wt := wordIsotopic_nil_of_const (word (φ := fun t => (t, 1)) (by fun_prop)
      fun t ht => ⟨ht, i⟩) (hHl _ ⟨o, i⟩) htop
    have ends : ∀ t, levelEnds ((L 0).acrossEnd (p 0)) (H (t, 0)) = (L t).endsAt (p t) :=
        fun t => by
      rw [endsAt, ← levelEnds_comp ((L t).acrossEnd (p t)) (τ t)
        ((hL t).isLevel_acrossLevel (h t).height_ne)]
      congr 1
      · funext k; exact (hF.segmentEnd_eq (hk k) t).symm
      · funext k; simp [H, acrossLevel, τ]
    have top0 : levelEnds ((L 0).acrossEnd (p 0)) (H (0, 1)) = levelEnds S.top (L 0).top := by
      simpa [H] using ((h 0).levelEnds_top (hL 0)).2
    have k₀ := (h 0).wordIsotopic_wordFrom_nil (hL 0)
    have k₁ := (h 1).wordIsotopic_wordFrom_nil (hL 1)
    have r := wordIsotopic_levelWord_relabel (Coupon := Coupon) ((L 1).acrossEnd (p 1)) (τ 1)
      zero_le_one (γ := fun u (k : (L 1).Across (p 1)) =>
        (L 1).levelPoint k.1 (p 1 + u * (1 - p 1)) (p 1 + u * (1 - p 1)))
      ((continuous_pi fun k : (L 1).Across (p 1) =>
        (isFamily_const (L 1)).continuous_levelPoint (fun _ => dir_ne_zero_across k)
          (continuous_const (y := (0 : ℝ))) (by fun_prop) (by fun_prop))).continuousOn
      fun u hu => (h 1).isLevel_above (hL 1)
        ⟨by nlinarith [hu.1, (h 1).lt_one], by nlinarith [hu.2, (h 1).lt_one]⟩
    rw [show (fun k => (L 1).acrossEnd (p 1) (τ 1 k)) = (L 0).acrossEnd (p 0) from
      funext fun k => hF.segmentEnd_eq (hk k) 1] at r
    -- the right side is the word from the start at time one
    have right : WordIsotopic ((L 1).endsAt (p 1)) (levelEnds S.top (L 0).top)
        (levelWord ((L 0).acrossEnd (p 0)) (fun u => H (1, u)) 0 1)
        ((L 1).wordFrom (p 1) []) :=
      (r.cast (by simp [endsAt]; rfl) (by
        simpa [hF.top_eq 1] using ((h 1).levelEnds_top (hL 1)).2)).trans
        (k₁.cast rfl (by rw [hF.top_eq 1]))
    have hb : edgeWord L p = levelWord (Coupon := Coupon) ((L 0).acrossEnd (p 0))
        (fun t => H (t, 0)) 0 1 :=
      levelWord_congr fun t _ => by simp [H]
    have pl := (word (φ := fun u => (0, u)) (by fun_prop) fun u hu => ⟨o, hu⟩).isPath
    have pb := (word (φ := fun t => (t, 0)) (by fun_prop) fun t ht => ⟨ht, o⟩).isPath
    have left := ((key.trans (wt.appendLeft pl)).cast (ends 0) (by rw [htop 1 i, top0]))
    rw [List.append_nil] at left
    rw [ends 0, ends 1] at pb
    rw [hb]
    exact (k₀.symm.trans left.symm).trans (right.appendLeft pb)
  | a :: l, p, hp, h => by
    have hc : Continuous fun t => (L t).midCut a l := by
      have ha := hF.continuous_height a
      cases l with
      | nil => simp only [midCut, List.head?_nil, Option.map_none, Option.getD_none]; fun_prop
      | cons b l =>
        have hb := hF.continuous_height b
        simp only [midCut, List.head?_cons, Option.map_some, Option.getD_some]
        fun_prop
    have hS : ∀ t, (L t).IsSlab a (p t) ((L t).midCut a l) := fun t =>
      (h t).isSlab ((h t).tail (hL t)) ((h t).lt_midCut (hL t))
    have ih := IsFamily.wordIsotopic_wordFrom hc fun t => (h t).tail (hL t)
    have sl := hF.wordIsotopic_slabWord hL hS hp hc fun t => ((h t).tail (hL t)).lt_one
    have p₀ := (hL 0).isPath_slabWord (hS 0) ((h 0).tail (hL 0)).lt_one
    have p₁ := ((h 1).tail (hL 1)).isPath_wordFrom (hL 1)
    rw [hF.top_eq 1] at p₁
    rw [wordFrom_cons, wordFrom_cons]
    have := (ih.appendLeft p₀)
    have := this.trans (.of_eq this.isPath_right (List.append_assoc _ _ _).symm)
    have := this.trans (sl.appendRight p₁)
    exact this.trans (.of_eq this.isPath_right (List.append_assoc _ _ _))

omit hL in
/-- Regular admissible layouts in a family list their vertices and coupons in one order. -/
theorem IsFamily.height_lt_iff (hR : ∀ t, (L t).IsRegular) (a b : S.EventNode) (t : ℝ) :
    (L t).height a < (L t).height b ↔ (L 0).height a < (L 0).height b := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  have hc : Continuous fun t => (L t).height b - (L t).height a :=
    (hF.continuous_height b).sub (hF.continuous_height a)
  constructor <;> intro h <;> by_contra hn <;> push Not at hn
  · obtain ⟨s, -, hs'⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := t) hc.continuousOn
      (Icc_subset_uIcc ⟨sub_nonpos.2 hn, (sub_pos.2 h).le⟩ : (0 : ℝ) ∈ _)
    exact hab (hR s (sub_eq_zero.1 hs').symm)
  · obtain ⟨s, -, hs'⟩ := intermediate_value_uIcc (a := t) (b := (0 : ℝ)) hc.continuousOn
      (Icc_subset_uIcc ⟨sub_nonpos.2 hn, (sub_pos.2 h).le⟩ : (0 : ℝ) ∈ _)
    exact hab (hR s (sub_eq_zero.1 hs').symm)

end Family

section Single

variable {L : Layout S} (hL : L.IsAdmissible)
include hL

/-- The events in their order start at the bottom. -/
theorem IsAdmissible.isStart_eventOrder (hR : L.IsRegular) :
    L.IsStart (-1) L.eventOrder := by
  have hp : L.eventOrder.Perm Finset.univ.toList := List.mergeSort_perm _ _
  refine ⟨le_rfl, by norm_num, ?_, fun a _ => (hL.height_mem a).1, fun a ha => ?_⟩
  · have h := List.pairwise_mergeSort (le := fun a b => decide (L.height a ≤ L.height b))
      (fun a b c => by simpa using le_trans) (fun a b => by simpa using le_total _ _)
      (Finset.univ (α := S.EventNode)).toList
    exact (h.and (hp.nodup_iff.2 (Finset.nodup_toList _))).imp fun hab =>
      (by simpa using hab.1 : L.height _ ≤ L.height _).lt_of_ne (hR.ne hab.2)
  · exact absurd (hp.mem_iff.2 (Finset.mem_toList.2 (Finset.mem_univ a))) ha

/-- The word of a regular layout leads from the ends at the bottom to those at the top. -/
theorem IsAdmissible.isPath_word (hR : L.IsRegular) :
    IsPath (levelEnds S.bottom L.bottom) L.word (levelEnds S.top L.top) := by
  rw [← hL.endsAt_neg_one]
  exact (hL.isStart_eventOrder hR).isPath_wordFrom hL

/-- Cutting after the first event at any level there. -/
theorem IsStart.wordIsotopic_wordFrom_cons {p c : ℝ} {a : S.EventNode} {l : List S.EventNode}
    (h : L.IsStart p (a :: l)) (hc : L.IsStart c l) (hlt : L.height a < c) :
    WordIsotopic (L.endsAt p) (levelEnds S.top L.top) (L.wordFrom p (a :: l))
      (L.slabWord p c a ++ L.wordFrom c l) := by
  let q : ℝ → ℝ := fun t => L.midCut a l + max 0 (min t 1) * (c - L.midCut a l)
  have h₀ := h.tail hL
  have hm := h.lt_midCut hL
  have hq : ∀ t, L.IsStart (q t) l ∧ L.height a < q t := fun t => by
    have t₀ : 0 ≤ max 0 (min t 1) := le_max_left _ _
    have t₁ : max 0 (min t 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
    have hu : q t ∈ uIcc (L.midCut a l) c := by
      rcases le_total (L.midCut a l) c with hle | hle
      · rw [uIcc_of_le hle]
        constructor <;> simp only [q] <;> nlinarith
      · rw [uIcc_of_ge hle]
        constructor <;> simp only [q] <;> nlinarith
    rw [mem_uIcc] at hu
    refine ⟨⟨?_, ?_, h₀.sorted, fun b hb => ?_, fun b hb => ?_⟩, ?_⟩
    · rcases hu with hu | hu <;> linarith [h₀.neg_one_le, hc.neg_one_le]
    · rcases hu with hu | hu <;> linarith [h₀.lt_one, hc.lt_one]
    · rcases hu with hu | hu <;> linarith [h₀.lt_height b hb, hc.lt_height b hb]
    · rcases hu with hu | hu <;> linarith [h₀.height_lt b hb, hc.height_lt b hb]
    · rcases hu with hu | hu <;> linarith
  have hF := isFamily_const L
  have sl := hF.wordIsotopic_slabWord (fun _ => hL) (p := fun _ => p) (q := q)
    (fun t => h.isSlab (hq t).1 (hq t).2) continuous_const (by fun_prop) fun t => (hq t).1.lt_one
  have wf := hF.wordIsotopic_wordFrom (fun _ => hL) (p := q) (by fun_prop)
    fun t => (hq t).1
  have he := hL.wordIsotopic_edgeWord_const h.height_ne
  have pc := hL.isPath_slabWord (h.isSlab hc hlt) hc.lt_one
  simp [q] at sl wf
  rw [wordFrom_cons]
  have k₁ := wf.appendLeft (hL.isPath_slabWord (h.isSlab h₀ hm) h₀.lt_one)
  have k₂ := (sl.trans (he.appendRight pc)).appendRight (hc.isPath_wordFrom hL)
  simp only [List.nil_append, List.append_assoc] at k₁ k₂
  exact k₁.trans k₂

/-- Raising the start above no event puts the word of the levels between in front. -/
theorem IsStart.wordIsotopic_wordFrom_move {p p' : ℝ} {l : List S.EventNode}
    (h : L.IsStart p l) (h' : L.IsStart p' l) (hle : p ≤ p') :
    WordIsotopic (L.endsAt p) (levelEnds S.top L.top) (L.wordFrom p l)
      (levelWord (L.acrossEnd p) (fun s (k : L.Across p) => L.levelPoint k.1 s s) p p' ++
        L.wordFrom p' l) := by
  let q : ℝ → ℝ := fun t => p + max 0 (min t 1) * (p' - p)
  have hq : ∀ t, L.IsStart (q t) l := fun t => by
    have t₀ : 0 ≤ max 0 (min t 1) := le_max_left _ _
    have t₁ : max 0 (min t 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
    refine ⟨?_, ?_, h.sorted, fun b hb => ?_, fun b hb => ?_⟩
    · nlinarith [h.neg_one_le]
    · nlinarith [h'.lt_one]
    · nlinarith [h'.lt_height b hb]
    · nlinarith [h.height_lt b hb]
  have hF := isFamily_const L
  have wf := hF.wordIsotopic_wordFrom (fun _ => hL) (p := q) (by fun_prop) hq
  have hc : Continuous fun s (k : L.Across p) => L.levelPoint k.1 s s :=
    continuous_pi fun k => hF.continuous_levelPoint (fun _ => dir_ne_zero_across k)
      (continuous_const (y := (0 : ℝ))) continuous_id continuous_id
  have hl : ∀ s ∈ Icc p p', IsLevel fun k : L.Across p => L.levelPoint k.1 s s := fun s hm => by
    have hsS : L.IsStart s l := ⟨h.neg_one_le.trans hm.1, hm.2.trans_lt h'.lt_one, h.sorted,
      fun b hb => hm.2.trans_lt (h'.lt_height b hb),
      fun b hb => (h.height_lt b hb).trans_le hm.1⟩
    have hlev := hL.isLevel_acrossLevel hsS.height_ne
    exact ⟨fun k k' e => Subtype.ext (Subtype.mk.inj (hlev.1
      (a₁ := ⟨k.1, (h.across_iff hsS _).1 k.2⟩)
      (a₂ := ⟨k'.1, (h.across_iff hsS _).1 k'.2⟩) e)),
      fun k => hlev.2 ⟨k.1, (h.across_iff hsS _).1 k.2⟩⟩
  have k := (wordIsotopic_levelWord_comp (Coupon := Coupon) (e := L.acrossEnd p)
    (φ := fun t : ℝ => p + t * (p' - p)) zero_le_one (by fun_prop)
    (fun x _ y _ hxy => by simp only; nlinarith) hc.continuousOn
      fun s hm => hl s (by simpa using hm))
  rw [levelWord_congr (Coupon := Coupon)
      (γ' := fun t (k : L.Across p) => L.levelPoint k.1 (q t) (q t))
    fun t ht => by simp [q, ht.1, ht.2]] at k
  have e : ∀ x, x = p → levelWord (Coupon := Coupon) (L.acrossEnd x)
      (fun t (k : L.Across x) => L.levelPoint k.1 (q t) (q t)) 0 1 =
        levelWord (L.acrossEnd p) (fun t (k : L.Across p) => L.levelPoint k.1 (q t) (q t)) 0 1 := by
    rintro x rfl
    rfl
  rw [edgeWord, e (q 0) (by simp [q]), show q 0 = p by simp [q], show q 1 = p' by simp [q]] at wf
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at k
  refine wf.trans ((k.cast rfl ?_).appendRight (h'.isPath_wordFrom hL))
  rw [endsAt, ← levelEnds_comp _ (Equiv.subtypeEquivRight fun k => h.across_iff h' k)
    (hL.isLevel_acrossLevel h'.height_ne)]
  rfl

end Single

/-- A list of a start at the bottom is that of the vertices and coupons in their order. -/
theorem IsStart.eventOrder_eq {L : Layout S} (hL : L.IsAdmissible) {l : List S.EventNode}
    (h : L.IsStart (-1) l) : L.eventOrder = l := by
  have hnd : l.Nodup := h.sorted.imp fun hlt e => (e ▸ hlt).false
  have hmem : ∀ a, a ∈ l := fun a => by
    by_contra ha
    exact (h.height_lt a ha).not_gt (hL.height_mem a).1
  have hp : L.eventOrder.Perm l := (List.mergeSort_perm _ _).trans
    ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnd).2 fun a => by simp [hmem a])
  have hR : L.IsRegular := fun a b e => by
    by_contra hne
    have : Std.Symm fun x y => L.height x ≠ L.height y := ⟨fun _ _ => Ne.symm⟩
    exact (h.sorted.imp (S := fun x y => L.height x ≠ L.height y) ne_of_lt).forall
      (hmem a) (hmem b) hne e
  exact List.Perm.eq_of_pairwise (le := fun a b => L.height a < L.height b)
    (fun a b _ _ hab hba => absurd hba hab.not_gt) (hL.isStart_eventOrder hR).sorted h.sorted hp

section Free

variable {L : ℝ → Layout S} (hF : IsFamily L) {q p : ℝ}
  (hq : -1 ≤ q) (hp : p < 1) (hfree : ∀ t c, (L t).height c ∉ Icc q p)
include hF hq hp hfree

/-- In a band without vertices and coupons the segments across a level stay. -/
theorem IsFamily.across_iff_of_free {s : ℝ} (hs : s ∈ Icc q p) (k : Fin S.numSegments) (t : ℝ) :
    ((L 0).pos ((L 0).lowNode k) 1 ≤ q ∧ q < (L 0).pos ((L 0).highNode k) 1) ↔
      ((L t).pos ((L t).lowNode k) 1 ≤ s ∧ s < (L t).pos ((L t).highNode k) 1) := by
  have key : ∀ n, (L 0).pos n 1 ≤ q ↔ (L t).pos n 1 ≤ s := fun n => by
    obtain ⟨a, rfl⟩ | ⟨i, rfl⟩ := S.exists_eventNode_or_end n
    · simp only [← height_eq]
      constructor <;> intro h <;> by_contra! hn
      · obtain ⟨z, -, hz⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := t)
          (hF.continuous_height a).continuousOn
          (Icc_subset_uIcc ⟨h, (hs.1.trans_lt hn).le⟩ : q ∈ _)
        exact hfree z a ⟨hz.ge, hz.trans_le (hs.1.trans hs.2)⟩
      · obtain ⟨z, -, hz⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := t)
          (hF.continuous_height a).continuousOn
          (Icc_subset_uIcc' ⟨(h.trans hs.2), not_lt.1 fun h' => hfree 0 a ⟨hn.le, h'.le⟩⟩ : p ∈ _)
        exact hfree z a ⟨(hs.1.trans hs.2).trans hz.ge, hz.le⟩
    · rcases i with i | j
      · simp [pos, hq, hq.trans hs.1]
      · simp [pos, (hs.1.trans hs.2).trans_lt hp |>.not_ge, (hs.2.trans_lt hp).not_ge]
  rw [across_iff_mem_Ico, across_iff_mem_Ico]
  simp only [← not_le, key]

end Free

/-- The edge at the bottom has a trivial word. -/
theorem IsFamily.wordIsotopic_edgeWord_bottom {L : ℝ → Layout S} (hF : IsFamily L)
    (hL : ∀ t, (L t).IsAdmissible) :
    WordIsotopic ((L 0).endsAt (-1)) ((L 0).endsAt (-1)) (edgeWord L fun _ => -1)
      ([] : List (Slice κ Coupon)) := by
  have hset := fun k t => hF.across_iff_of_free (p := -1) le_rfl (by norm_num)
    (fun t c h => ((hL t).height_mem c).1.not_ge h.2) ⟨le_rfl, le_rfl⟩ k t
  have const : ∀ t, (fun k : (L 0).Across (-1) => (L t).levelPoint k.1 (-1) (-1)) =
      fun k => (L 0).levelPoint k.1 (-1) (-1) := fun t => by
    funext k
    obtain ⟨i, hi⟩ : ∃ i, (L 0).lowNode k.1 = .inr (.inr (.inl i)) := by
      obtain ⟨a, ha⟩ | ⟨i, hi⟩ := S.exists_eventNode_or_end ((L 0).lowNode k.1)
      · exact absurd (by rw [height_eq, ha]; exact k.2.1) ((hL 0).height_mem a).1.not_ge
      rcases i with i | j
      · exact ⟨i, hi⟩
      · have := k.2.1
        simp [hi, pos] at this
        norm_num at this
    have hk : ∀ t, (L t).dir k.1 1 ≠ 0 := fun t =>
      dir_ne_zero_across (L := L t) ⟨k.1, (hset k.1 t).1 k.2⟩
    have val : ∀ t, (L t).levelPoint k.1 (-1) (-1) = (L 0).bottom i := fun t => by
      have hi' : (L t).lowNode k.1 = .inr (.inr (.inl i)) := by
        rw [← hi]
        have := not_congr (hF.dir_pos_iff hk t)
        simp only [not_lt, le_iff_lt_or_eq, hk t, hk 0, or_false] at this
        simp only [lowNode, this]
      rw [lowNode] at hi'
      have := (L t).levelPoint_end (hk t) hi'
      rw [hi'] at this
      simpa [pos, hF.bottom_eq t] using this
    rw [val, val]
  have hne : ∀ a, (L 0).height a ≠ -1 := fun a => ((hL 0).height_mem a).1.ne'
  refine ((hL 0).wordIsotopic_edgeWord_const hne).symm.trans ?_ |>.symm
  refine .of_eq ?_ (levelWord_congr fun t _ => (const t).symm)
  exact ((hL 0).wordIsotopic_edgeWord_const hne).isPath_left

/-- The word is the same all along a continuous family of regular layouts. -/
theorem IsFamily.wordIsotopic_word {L : ℝ → Layout S} (hF : IsFamily L)
    (hL : ∀ t, (L t).IsAdmissible) (hR : ∀ t, (L t).IsRegular) :
    WordIsotopic (levelEnds S.bottom (L 0).bottom) (levelEnds S.top (L 0).top)
      (L 0).word (L 1).word := by
  set l := (L 0).eventOrder with hl
  have h₀ := (hL 0).isStart_eventOrder (hR 0)
  have hall : ∀ t, (L t).IsStart (-1) l := fun t =>
    ⟨le_rfl, by norm_num, h₀.sorted.imp fun h => (hF.height_lt_iff hR _ _ t).2 h,
      fun a _ => ((hL t).height_mem a).1,
      fun a ha => absurd ((List.mergeSort_perm _ _).mem_iff.2
        (Finset.mem_toList.2 (Finset.mem_univ a))) ha⟩
  have horder : (L 1).eventOrder = l := (hall 1).eventOrder_eq (hL 1)
  have wf := hF.wordIsotopic_wordFrom hL (p := fun _ => -1) continuous_const hall
  have he := hF.wordIsotopic_edgeWord_bottom hL
  have e1 : (L 1).endsAt (-1) = (L 0).endsAt (-1) := by
    rw [(hL 0).endsAt_neg_one, (hL 1).endsAt_neg_one, hF.bottom_eq 1]
  have := wf.trans (he.appendRight
    (hF.top_eq 1 ▸ e1 ▸ (hall 1).isPath_wordFrom (hL 1)))
  rw [(hL 0).endsAt_neg_one] at this
  simpa [word, horder] using this

end Layout

end Canon.Skein.RibbonLevel

end

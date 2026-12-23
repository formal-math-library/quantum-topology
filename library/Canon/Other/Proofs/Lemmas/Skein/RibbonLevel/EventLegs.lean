import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.SegmentLevel

/-!
# The legs of the events of a polygonal ribbon graph

When no segment is horizontal, every segment has a lower and an upper node. The legs below a
vertex or coupon are the segments with that upper node, those above the ones with that lower node,
and a segment passes a height exactly when that height lies between those of its nodes.

## Main definitions

* `Canon.Skein.RibbonLevel.Layout.HasSlopes`, `Canon.Skein.RibbonLevel.Layout.IsSloped`: no
  segment, or none at one vertex or coupon, is horizontal.
* `Canon.Skein.RibbonLevel.Layout.lowNode`, `Canon.Skein.RibbonLevel.Layout.highNode`: the lower
  and the upper node of a segment.
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

namespace Layout

variable (L : Layout S)

/-- No segment is horizontal. -/
def HasSlopes : Prop := ∀ k, L.dir k 1 ≠ 0

/-- No segment at the vertex or coupon is horizontal. -/
def IsSloped (a : S.EventNode) : Prop :=
  ∀ k b, S.node k b = Shape.eventNode a → L.dir k 1 ≠ 0

/-- The lower node of a segment. -/
def lowNode (k : Fin S.numSegments) : S.Node := S.node k (decide (L.dir k 1 < 0))

/-- The upper node of a segment. -/
def highNode (k : Fin S.numSegments) : S.Node := S.node k (decide (0 < L.dir k 1))

theorem eventAt_pass_up {v : Fin S.numVertices} (p₀ : 0 < L.dir (S.segmentAt v true) 1)
    (p₁ : 0 < L.dir (S.segmentAt v false) 1) : L.eventAt (.inl v) =
      ⟨.pass (S.colour (S.segmentAt v true), true), fun _ => S.segmentAt v true,
        fun _ => S.segmentAt v false⟩ := by
  simp [eventAt, p₀, p₁]

theorem eventAt_maximum {v : Fin S.numVertices} (p₀ : 0 < L.dir (S.segmentAt v true) 1)
    (p₁ : ¬0 < L.dir (S.segmentAt v false) 1) : L.eventAt (.inl v) =
      ⟨.maximum (S.colour (S.segmentAt v true), true),
        fun j => if j.1 = 0 then S.segmentAt v true else S.segmentAt v false,
        fun j => j.elim0⟩ := by
  simp [eventAt, p₀, p₁]

theorem eventAt_minimum {v : Fin S.numVertices} (p₀ : ¬0 < L.dir (S.segmentAt v true) 1)
    (p₁ : 0 < L.dir (S.segmentAt v false) 1) : L.eventAt (.inl v) =
      ⟨.minimum (S.colour (S.segmentAt v true), false), fun j => j.elim0,
        fun j => if j.1 = 0 then S.segmentAt v true else S.segmentAt v false⟩ := by
  simp [eventAt, p₀, p₁]

theorem eventAt_pass_down {v : Fin S.numVertices} (p₀ : ¬0 < L.dir (S.segmentAt v true) 1)
    (p₁ : ¬0 < L.dir (S.segmentAt v false) 1) : L.eventAt (.inl v) =
      ⟨.pass (S.colour (S.segmentAt v true), false), fun _ => S.segmentAt v false,
        fun _ => S.segmentAt v true⟩ := by
  simp [eventAt, p₀, p₁]

theorem highNode_eq_iff {k : Fin S.numSegments} (hd : L.dir k 1 ≠ 0) {n : S.Node} :
    L.highNode k = n ↔ (0 < L.dir k 1 ∧ S.node k true = n) ∨
      (L.dir k 1 < 0 ∧ S.node k false = n) := by
  rcases hd.lt_or_gt with h | h <;> simp [highNode, h, h.not_gt]

theorem lowNode_eq_iff {k : Fin S.numSegments} (hd : L.dir k 1 ≠ 0) {n : S.Node} :
    L.lowNode k = n ↔ (0 < L.dir k 1 ∧ S.node k false = n) ∨
      (L.dir k 1 < 0 ∧ S.node k true = n) := by
  rcases hd.lt_or_gt with h | h <;> simp [lowNode, h, h.not_gt]

theorem pos_lowNode_lt_highNode {k : Fin S.numSegments} (hd : L.dir k 1 ≠ 0) :
    L.pos (L.lowNode k) 1 < L.pos (L.highNode k) 1 := by
  have := L.dir_apply_one k
  rcases hd.lt_or_gt with h | h <;> simp [lowNode, highNode, h, h.not_gt] <;> linarith

theorem nodes_cases (k : Fin S.numSegments) (hd : L.dir k 1 ≠ 0) :
    (S.node k false = L.lowNode k ∧ S.node k true = L.highNode k) ∨
      (S.node k false = L.highNode k ∧ S.node k true = L.lowNode k) := by
  rcases hd.lt_or_gt with h | h <;> simp [lowNode, highNode, h, h.not_gt]

/-- A segment passes a height exactly when the height is strictly between those of its nodes. -/
theorem crossing_iff {k : Fin S.numSegments} (hd : L.dir k 1 ≠ 0) {h : ℝ} :
    (L.pos (S.node k false) 1 - h) * (L.pos (S.node k true) 1 - h) < 0 ↔
      L.pos (L.lowNode k) 1 < h ∧ h < L.pos (L.highNode k) 1 := by
  have := L.pos_lowNode_lt_highNode hd
  rw [mul_neg_iff]
  rcases L.nodes_cases k hd with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;> rw [h₀, h₁] <;>
    refine ⟨fun e => ?_, fun e => ?_⟩
  · rcases e with ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;> linarith
  · exact .inr ⟨by linarith [e.1], by linarith [e.2]⟩
  · rcases e with ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;> linarith
  · exact .inl ⟨by linarith [e.2], by linarith [e.1]⟩

/-- A segment reaches exactly the heights from that of its lower node to that of its upper one. -/
theorem reaches_iff {k : Fin S.numSegments} (hd : L.dir k 1 ≠ 0) {h : ℝ} :
    L.Reaches k h ↔ L.pos (L.lowNode k) 1 ≤ h ∧ h ≤ L.pos (L.highNode k) 1 := by
  have := L.pos_lowNode_lt_highNode hd
  rw [Reaches, and_iff_left hd, mul_nonpos_iff]
  rcases L.nodes_cases k hd with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;> rw [h₀, h₁] <;>
    refine ⟨fun e => ?_, fun e => ?_⟩
  · rcases e with ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;> linarith
  · exact .inr ⟨by linarith [e.1], by linarith [e.2]⟩
  · rcases e with ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;> linarith
  · exact .inl ⟨by linarith [e.2], by linarith [e.1]⟩

/-- The direction of a segment at a stop points away from it. -/
theorem outward_eq (a : Stop S.label S.numBottom S.numTop) :
    L.outward a = if stopArrives S.bottom S.top a then -L.dir (S.segmentAtStop a)
      else L.dir (S.segmentAtStop a) := by
  unfold outward Shape.segmentAtStop
  by_cases h : stopArrives S.bottom S.top a = true
  · simp [h]
  · rw [dif_neg h, dif_neg h, if_neg h]

/-- The segments of the legs below an event are attached there. -/
theorem exists_end_below (a : S.EventNode) :
    ∀ j, ∃ b, S.node ((L.eventAt a).below j) b = Shape.eventNode a := by
  rcases a with v | c
  · by_cases p₀ : 0 < L.dir (S.segmentAt v true) 1 <;>
      by_cases p₁ : 0 < L.dir (S.segmentAt v false) 1 <;>
      (first
        | rw [L.eventAt_pass_up p₀ p₁] | rw [L.eventAt_maximum p₀ p₁]
        | rw [L.eventAt_minimum p₀ p₁] | rw [L.eventAt_pass_down p₀ p₁])
    · exact fun _ => ⟨true, S.node_segmentAt v true⟩
    · intro j
      by_cases hj : j.1 = 0
      exacts [⟨true, by simp [hj, Shape.eventNode, S.node_segmentAt]⟩,
        ⟨false, by simp [hj, Shape.eventNode, S.node_segmentAt]⟩]
    · exact fun j => j.elim0
    · exact fun _ => ⟨false, S.node_segmentAt v false⟩
  · exact fun i => ⟨_, S.node_segmentAtStop (.inl ⟨c, .inl i⟩)⟩

/-- The segments of the legs above an event are attached there. -/
theorem exists_end_above (a : S.EventNode) :
    ∀ j, ∃ b, S.node ((L.eventAt a).above j) b = Shape.eventNode a := by
  rcases a with v | c
  · by_cases p₀ : 0 < L.dir (S.segmentAt v true) 1 <;>
      by_cases p₁ : 0 < L.dir (S.segmentAt v false) 1 <;>
      (first
        | rw [L.eventAt_pass_up p₀ p₁] | rw [L.eventAt_maximum p₀ p₁]
        | rw [L.eventAt_minimum p₀ p₁] | rw [L.eventAt_pass_down p₀ p₁])
    · exact fun _ => ⟨false, S.node_segmentAt v false⟩
    · exact fun j => j.elim0
    · intro j
      by_cases hj : j.1 = 0
      exacts [⟨true, by simp [hj, Shape.eventNode, S.node_segmentAt]⟩,
        ⟨false, by simp [hj, Shape.eventNode, S.node_segmentAt]⟩]
    · exact fun _ => ⟨true, S.node_segmentAt v true⟩
  · exact fun j => ⟨_, S.node_segmentAtStop (.inl ⟨c, .inr j⟩)⟩

variable {L} (hL : L.IsAdmissible)
include hL

/-- The heights of all nodes are at most one in absolute value. -/
theorem IsAdmissible.pos_mem_Icc (n : S.Node) : L.pos n 1 ∈ Icc (-1 : ℝ) 1 := by
  match n with
  | .inl v => exact Ioo_subset_Icc_self (hL.vertex_mem v)
  | .inr (.inl c) => exact Ioo_subset_Icc_self (hL.coupon_mem c)
  | .inr (.inr (.inl i)) => simp [pos]
  | .inr (.inr (.inr j)) => simp [pos]

theorem IsAdmissible.height_mem (a : S.EventNode) : L.height a ∈ Ioo (-1 : ℝ) 1 := by
  rcases a with v | c
  exacts [hL.vertex_mem v, hL.coupon_mem c]

/-- A regular layout has no horizontal segment. -/
theorem IsAdmissible.hasSlopes (hR : L.IsRegular) : L.HasSlopes := by
  intro k h₀
  rw [dir_apply_one, sub_eq_zero] at h₀
  have hne : S.node k true ≠ S.node k false := fun e => hL.dir_ne_zero k (by simp [dir, e])
  obtain ⟨a, ha⟩ | ⟨i, hi⟩ := S.exists_eventNode_or_end (S.node k true)
  · obtain ⟨a', ha'⟩ | ⟨i, hi⟩ := S.exists_eventNode_or_end (S.node k false)
    · rw [← ha, ← ha', ← L.height_eq, ← L.height_eq] at h₀
      exact hne (by rw [← ha, ← ha', hR h₀])
    · have := hL.height_mem a
      rw [L.height_eq, ha, h₀, hi] at this
      rcases i with i | j <;> simp [pos] at this
  · obtain ⟨a, ha⟩ | ⟨i', hi'⟩ := S.exists_eventNode_or_end (S.node k false)
    · have := hL.height_mem a
      rw [L.height_eq, ha, ← h₀, hi] at this
      rcases i with i | j <;> simp [pos] at this
    · obtain ⟨a, ha, hs, hb⟩ := S.exists_stop_of_node (k := k) (b := true) (by simp [hi])
      have hd : L.dir k 1 = 0 := by rw [dir_apply_one, h₀, sub_self]
      have ho : L.outward a 1 = 0 := by rw [outward_eq, hb, if_pos rfl, hs]; simp [hd]
      rcases a with p | j
      · simp [Shape.stopNode, hi] at ha
      · rcases j with i₀ | j₀
        exacts [(hL.outward_start i₀).ne' ho, (hL.outward_finish j₀).ne ho]


/-- Two segments at one node are two, unless they are one at one end. -/
theorem IsAdmissible.end_unique {k : Fin S.numSegments} {b b' : Bool}
    (h : S.node k b = S.node k b') : b = b' := by
  cases b <;> cases b' <;> try rfl
  all_goals exact absurd (by simp [dir, h]) (hL.dir_ne_zero k)

/-- The legs below an event are the segments whose upper node is there. -/
theorem IsAdmissible.mem_below_iff {a : S.EventNode} (ha : L.IsSloped a)
    (k : Fin S.numSegments) :
    (∃ j, (L.eventAt a).below j = k) ↔ L.highNode k = Shape.eventNode a := by
  by_cases hd : L.dir k 1 = 0
  · refine iff_of_false (fun ⟨j, hj⟩ => ?_) fun e => ha k _ e hd
    obtain ⟨b, hb⟩ := L.exists_end_below a j
    exact ha _ b hb (hj ▸ hd)
  rcases a with v | c
  · rw [L.highNode_eq_iff hd, Shape.eventNode, Sum.elim_inl, S.node_eq_inl_iff,
      S.node_eq_inl_iff]
    have h₀ := ha _ true (S.node_segmentAt v true)
    have h₁ := ha _ false (S.node_segmentAt v false)
    by_cases p₀ : 0 < L.dir (S.segmentAt v true) 1 <;>
      by_cases p₁ : 0 < L.dir (S.segmentAt v false) 1 <;>
      (first
        | rw [L.eventAt_pass_up p₀ p₁] | rw [L.eventAt_maximum p₀ p₁]
        | rw [L.eventAt_minimum p₀ p₁] | rw [L.eventAt_pass_down p₀ p₁]) <;>
      constructor
    · rintro ⟨j, rfl⟩; exact .inl ⟨p₀, rfl⟩
    · rintro (⟨-, rfl⟩ | ⟨h, rfl⟩)
      exacts [⟨⟨0, Nat.one_pos⟩, rfl⟩, absurd h p₁.not_gt]
    · rintro ⟨⟨_ | _, hj⟩, rfl⟩
      exacts [.inl ⟨p₀, rfl⟩, .inr ⟨h₁.lt_of_le (not_lt.1 p₁), rfl⟩]
    · rintro (⟨-, rfl⟩ | ⟨-, rfl⟩)
      exacts [⟨⟨0, Nat.two_pos⟩, rfl⟩, ⟨⟨1, Nat.one_lt_two⟩, rfl⟩]
    · rintro ⟨j, -⟩; exact j.elim0
    · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
      exacts [absurd h p₀, absurd h p₁.not_gt]
    · rintro ⟨j, rfl⟩; exact .inr ⟨h₁.lt_of_le (not_lt.1 p₁), rfl⟩
    · rintro (⟨h, rfl⟩ | ⟨-, rfl⟩)
      exacts [absurd h p₀, ⟨⟨0, Nat.one_pos⟩, rfl⟩]
  · refine ⟨?_, fun h => ?_⟩
    · rintro ⟨j, rfl⟩
      have ho := hL.outward_bottom c j
      have hn := S.node_segmentAtStop (.inl ⟨c, .inl j⟩)
      rw [L.outward_eq] at ho
      rw [L.highNode_eq_iff (ha _ _ (S.node_segmentAtStop _))]
      cases hb : stopArrives S.bottom S.top (.inl ⟨c, .inl j⟩ : Stop S.label _ _) <;>
        rw [hb] at hn ho
      · exact .inr ⟨by simpa [eventAt] using ho, hn⟩
      · exact .inl ⟨by simpa [eventAt] using ho, hn⟩
    · obtain ⟨a, ha, hk, hb⟩ := S.exists_stop_of_node (k := k)
        (b := decide (0 < L.dir k 1)) (fun v e => by
          rw [highNode] at h; rw [h] at e; cases e)
      rw [highNode] at h
      rw [h] at ha
      rcases a with ⟨c', i | j⟩ | a
      · obtain rfl : c' = c := by simpa [Shape.stopNode, Shape.eventNode] using ha
        exact ⟨i, hk⟩
      · obtain rfl : c' = c := by simpa [Shape.stopNode, Shape.eventNode] using ha
        have ho := hL.outward_top c' j
        rw [L.outward_eq, hk, hb] at ho
        rcases lt_or_gt_of_ne hd with hd | hd
        · simp [hd.not_gt] at ho
        · simp [hd] at ho; linarith
      · simp [Shape.stopNode, Shape.eventNode] at ha

/-- The legs above an event are the segments whose lower node is there. -/
theorem IsAdmissible.mem_above_iff {a : S.EventNode} (ha : L.IsSloped a)
    (k : Fin S.numSegments) :
    (∃ j, (L.eventAt a).above j = k) ↔ L.lowNode k = Shape.eventNode a := by
  by_cases hd : L.dir k 1 = 0
  · refine iff_of_false (fun ⟨j, hj⟩ => ?_) fun e => ha k _ e hd
    obtain ⟨b, hb⟩ := L.exists_end_above a j
    exact ha _ b hb (hj ▸ hd)
  rcases a with v | c
  · rw [L.lowNode_eq_iff hd, Shape.eventNode, Sum.elim_inl, S.node_eq_inl_iff,
      S.node_eq_inl_iff]
    have h₀ := ha _ true (S.node_segmentAt v true)
    have h₁ := ha _ false (S.node_segmentAt v false)
    by_cases p₀ : 0 < L.dir (S.segmentAt v true) 1 <;>
      by_cases p₁ : 0 < L.dir (S.segmentAt v false) 1 <;>
      (first
        | rw [L.eventAt_pass_up p₀ p₁] | rw [L.eventAt_maximum p₀ p₁]
        | rw [L.eventAt_minimum p₀ p₁] | rw [L.eventAt_pass_down p₀ p₁]) <;>
      constructor
    · rintro ⟨j, rfl⟩; exact .inl ⟨p₁, rfl⟩
    · rintro (⟨-, rfl⟩ | ⟨h, rfl⟩)
      exacts [⟨⟨0, Nat.one_pos⟩, rfl⟩, absurd h p₀.not_gt]
    · rintro ⟨j, -⟩; exact j.elim0
    · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
      exacts [absurd h p₁, absurd h p₀.not_gt]
    · rintro ⟨⟨_ | _, hj⟩, rfl⟩
      exacts [.inr ⟨h₀.lt_of_le (not_lt.1 p₀), rfl⟩, .inl ⟨p₁, rfl⟩]
    · rintro (⟨-, rfl⟩ | ⟨-, rfl⟩)
      exacts [⟨⟨1, Nat.one_lt_two⟩, rfl⟩, ⟨⟨0, Nat.two_pos⟩, rfl⟩]
    · rintro ⟨j, rfl⟩; exact .inr ⟨h₀.lt_of_le (not_lt.1 p₀), rfl⟩
    · rintro (⟨h, rfl⟩ | ⟨-, rfl⟩)
      exacts [absurd h p₁, ⟨⟨0, Nat.one_pos⟩, rfl⟩]
  · refine ⟨?_, fun h => ?_⟩
    · rintro ⟨j, rfl⟩
      have ho := hL.outward_top c j
      have hn := S.node_segmentAtStop (.inl ⟨c, .inr j⟩)
      rw [L.outward_eq] at ho
      rw [L.lowNode_eq_iff (ha _ _ (S.node_segmentAtStop _))]
      cases hb : stopArrives S.bottom S.top (.inl ⟨c, .inr j⟩ : Stop S.label _ _) <;>
        rw [hb] at hn ho
      · exact .inl ⟨by simpa [eventAt] using ho, hn⟩
      · exact .inr ⟨by simpa [eventAt] using ho, hn⟩
    · obtain ⟨a, ha, hk, hb⟩ := S.exists_stop_of_node (k := k)
        (b := decide (L.dir k 1 < 0)) (fun v e => by
          rw [lowNode] at h; rw [h] at e; cases e)
      rw [lowNode] at h
      rw [h] at ha
      rcases a with ⟨c', i | j⟩ | a
      · obtain rfl : c' = c := by simpa [Shape.stopNode, Shape.eventNode] using ha
        have ho := hL.outward_bottom c' i
        rw [L.outward_eq, hk, hb] at ho
        rcases lt_or_gt_of_ne hd with hd | hd
        · simp [hd] at ho; linarith
        · simp [hd.not_gt] at ho
      · obtain rfl : c' = c := by simpa [Shape.stopNode, Shape.eventNode] using ha
        exact ⟨j, hk⟩
      · simp [Shape.stopNode, Shape.eventNode] at ha


/-- Different legs below an event are different segments. -/
theorem IsAdmissible.below_injective (a : S.EventNode) :
    Function.Injective (L.eventAt a).below := by
  rcases a with v | c
  · have hne : S.segmentAt v true ≠ S.segmentAt v false := fun e => by
      have h₀ := S.node_segmentAt v false
      rw [← e] at h₀
      exact absurd (hL.end_unique (h₀.trans (S.node_segmentAt v true).symm)) (by simp)
    by_cases p₀ : 0 < L.dir (S.segmentAt v true) 1 <;>
      by_cases p₁ : 0 < L.dir (S.segmentAt v false) 1 <;>
      (first
        | rw [L.eventAt_pass_up p₀ p₁] | rw [L.eventAt_maximum p₀ p₁]
        | rw [L.eventAt_minimum p₀ p₁] | rw [L.eventAt_pass_down p₀ p₁]) <;>
      rintro ⟨_ | _ | _, hi⟩ ⟨_ | _ | _, hj⟩ h <;>
      first
      | rfl | (simp only [Event.src, List.length] at hi hj; omega)
      | (exfalso; simp [hne, hne.symm] at h)
  · intro i j h
    simp only [eventAt] at h
    have hi := S.node_segmentAtStop (.inl ⟨c, .inl i⟩)
    have hj := S.node_segmentAtStop (.inl ⟨c, .inl j⟩)
    rw [h] at hi
    have hb := hL.end_unique (hi.trans (show S.stopNode _ = _ from rfl) |>.trans hj.symm)
    have := S.segmentAtStop_injective hb h
    exact Sum.inl_injective (eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl_injective this)).2)

/-- Different legs above an event are different segments. -/
theorem IsAdmissible.above_injective (a : S.EventNode) :
    Function.Injective (L.eventAt a).above := by
  rcases a with v | c
  · have hne : S.segmentAt v true ≠ S.segmentAt v false := fun e => by
      have h₀ := S.node_segmentAt v false
      rw [← e] at h₀
      exact absurd (hL.end_unique (h₀.trans (S.node_segmentAt v true).symm)) (by simp)
    by_cases p₀ : 0 < L.dir (S.segmentAt v true) 1 <;>
      by_cases p₁ : 0 < L.dir (S.segmentAt v false) 1 <;>
      (first
        | rw [L.eventAt_pass_up p₀ p₁] | rw [L.eventAt_maximum p₀ p₁]
        | rw [L.eventAt_minimum p₀ p₁] | rw [L.eventAt_pass_down p₀ p₁]) <;>
      rintro ⟨_ | _ | _, hi⟩ ⟨_ | _ | _, hj⟩ h <;>
      first
      | rfl | (simp only [Event.tgt, List.length] at hi hj; omega)
      | (exfalso; simp [hne, hne.symm] at h)
  · intro i j h
    simp only [eventAt] at h
    have hi := S.node_segmentAtStop (.inl ⟨c, .inr i⟩)
    have hj := S.node_segmentAtStop (.inl ⟨c, .inr j⟩)
    rw [h] at hi
    have hb := hL.end_unique (hi.trans (show S.stopNode _ = _ from rfl) |>.trans hj.symm)
    have := S.segmentAtStop_injective hb h
    exact Sum.inr_injective (eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl_injective this)).2)

end Layout

end Canon.Skein.RibbonLevel

end

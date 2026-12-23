import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.StraightWindow

/-!
# The plans in a window round two adjacent vertices

In a window round two adjacent vertices the plans of the models follow the layout at both
vertices, on both sides of the height half way between them and on the edges of the window. At a
flat model they are in the position of a drawing with the two vertices on one line.

## Main results

* `Canon.Skein.RibbonLevel.Layout.IsStraightWindow.isPairPlan_first`,
  `Canon.Skein.RibbonLevel.Layout.IsStraightWindow.isPairPlan_last`: the plans at the vertices.
* `Canon.Skein.RibbonLevel.Layout.IsStraightWindow.isLevel_pairPlan`: the plans on the edges.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

namespace Shape

theorem eventNode_injective : Function.Injective (eventNode (S := S)) := by
  rintro (a | a) (b | b) e <;> simp_all [eventNode]

theorem colour_segmentAt_eq (v : Fin S.numVertices) :
    S.colour (S.segmentAt v false) = S.colour (S.segmentAt v true) := S.colour_vertex v

namespace IsMiddle

variable {u v : Fin S.numVertices} (H : S.IsMiddle u v) {m : Fin S.numSegments}
include H

theorem node_middle : S.node (S.segmentAt u false) true = .inl v :=
  H.segmentAt_eq ▸ S.node_segmentAt v true

/-- A segment other than the three at the pair has both nodes elsewhere. -/
theorem node_ne_both (h₁ : m ≠ S.segmentAt u true) (h₂ : m ≠ S.segmentAt u false)
    (h₃ : m ≠ S.segmentAt v false) (b : Bool) : S.node m b ≠ .inl u ∧ S.node m b ≠ .inl v :=
  ⟨node_ne h₁ h₂ b, node_ne (H.segmentAt_eq ▸ h₂) h₃ b⟩

theorem dir_middle (L : Layout S) :
    L.dir (S.segmentAt u false) 1 = L.height (.inl v) - L.height (.inl u) := by
  rw [Layout.dir_apply_one, H.node_middle, S.node_segmentAt]
  rfl

end IsMiddle

end Shape

namespace Layout

/-- Two numbers of the sign of a third have one sign. -/
private theorem mul_pos_of_same {s x z : ℝ} (h₁ : 0 < s * x) (h₂ : 0 < s * z) : 0 < x * z :=
  pos_of_mul_pos_right (a := s * s) (by rw [mul_mul_mul_comm]; exact mul_pos h₁ h₂)
    (mul_self_nonneg s)

variable {L₀ L : Layout S} {u v : Fin S.numVertices} {h w : ℝ}
  {M : ℝ → PairModel (L₀.Crossing h)}

/-- The word of the path of levels at the height `y` read on the plans of the models. -/
def pairEdge (L : Layout S) (u v : Fin S.numVertices) (M : ℝ → PairModel (L₀.Crossing h)) (y : ℝ) :
    List (Slice κ Coupon) :=
  levelWord (L.acrossEnd y) (fun r k => pairPlan u v h (M r) (L.height (.inl u))
    (L.height (.inl v)) k.1 y y) 0 1

namespace IsStraightWindow

variable (T : IsStraightWindow L₀ L u v h w M) (H : S.IsMiddle u v)
include T

theorem pos_first : L.pos (.inl u) 1 ∈ Ioo (h - w) (h + w) := T.first_mem

theorem pos_last : L.pos (.inl v) 1 ∈ Ioo (h - w) (h + w) := T.last_mem

theorem le_iff_far {n : S.Node} (hu : n ≠ .inl u) (hv : n ≠ .inl v) {x : ℝ}
    (hx : x ∈ Icc (h - w) (h + w)) :
    (L.pos n 1 ≤ x ↔ L₀.pos n 1 < h) ∧ (L.pos n 1 < x ↔ L₀.pos n 1 < h) := by
  rcases T.far n hu hv with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨iff_of_true (by linarith [hx.1]) h₁, iff_of_true (by linarith [hx.1]) h₁⟩
  · exact ⟨iff_of_false (by linarith [hx.2]) h₁.not_gt,
      iff_of_false (by linarith [hx.2]) h₁.not_gt⟩

theorem height_ne_edge {y : ℝ} (hy : y = h - w ∨ y = h + w) (c : S.EventNode) :
    L.height c ≠ y := fun e => by
  rw [height_eq] at e
  by_cases hn : Shape.eventNode c ≠ .inl u ∧ Shape.eventNode c ≠ .inl v
  · rcases T.far _ hn.1 hn.2 with ⟨_, h₂⟩ | ⟨_, h₂⟩ <;>
      rcases hy with rfl | rfl <;> linarith [T.pos_first.1, T.pos_first.2]
  · rcases not_and_or.1 hn with hn | hn <;> rw [not_not] at hn <;> rw [hn] at e <;>
      rcases hy with rfl | rfl <;>
      linarith [T.pos_first.1, T.pos_first.2, T.pos_last.1, T.pos_last.2]

/-- In a window of the same kind the same segments go on upwards from an edge. -/
theorem across_iff {L' : Layout S} {M' : ℝ → PairModel (L₀.Crossing h)}
    (T' : IsStraightWindow L₀ L' u v h w M') {y : ℝ} (hy : y = h - w ∨ y = h + w)
    (m : Fin S.numSegments) :
    (L.pos (L.lowNode m) 1 ≤ y ∧ y < L.pos (L.highNode m) 1) ↔
      (L'.pos (L'.lowNode m) 1 ≤ y ∧ y < L'.pos (L'.highNode m) 1) := by
  have key : ∀ n, L.pos n 1 ≤ y ↔ L'.pos n 1 ≤ y := fun n => by
    have hmem : y ∈ Icc (h - w) (h + w) := by
      rcases hy with rfl | rfl <;> constructor <;>
        linarith [T.first_mem.1, T.first_mem.2]
    by_cases hu : n = .inl u
    · subst hu
      rcases hy with rfl | rfl
      exacts [iff_of_false T.pos_first.1.not_ge T'.pos_first.1.not_ge,
        iff_of_true T.pos_first.2.le T'.pos_first.2.le]
    by_cases hv : n = .inl v
    · subst hv
      rcases hy with rfl | rfl
      exacts [iff_of_false T.pos_last.1.not_ge T'.pos_last.1.not_ge,
        iff_of_true T.pos_last.2.le T'.pos_last.2.le]
    exact (T.le_iff_far hu hv hmem).1.trans (T'.le_iff_far hu hv hmem).1.symm
  rw [across_iff_mem_Ico, across_iff_mem_Ico]
  simp only [← not_le, key]

theorem segmentEnd_rest (m : L₀.Crossing h) : L.segmentEnd m.1 = L₀.segmentEnd m.1 := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos (T.rest_sign m) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    simp [segmentEnd, h₁, h₂, h₁.not_gt, h₂.not_gt]

/-- The slab of one of the pair, up to or from the height half way. -/
theorem isSlab {a b : Fin S.numVertices} (hab : (a = u ∧ b = v) ∨ (a = v ∧ b = u)) :
    (L.height (.inl a) < L.height (.inl b) →
        L.IsSlab (.inl a) (h - w) ((L.height (.inl u) + L.height (.inl v)) / 2)) ∧
      (L.height (.inl b) < L.height (.inl a) →
        L.IsSlab (.inl a) ((L.height (.inl u) + L.height (.inl v)) / 2) (h + w)) := by
  have other : ∀ c : S.EventNode, c ≠ .inl u → c ≠ .inl v →
      L.height c ∉ Icc (h - w) (h + w) := fun c cu cv hc => by
    have hu : Shape.eventNode c ≠ .inl u := Shape.eventNode_injective.ne (a₂ := .inl u) cu
    have hv : Shape.eventNode c ≠ .inl v := Shape.eventNode_injective.ne (a₂ := .inl v) cv
    rw [height_eq] at hc
    rcases T.far _ hu hv with ⟨_, h₂⟩ | ⟨_, h₂⟩ <;> linarith [hc.1, hc.2]
  have k₁ := T.first_mem
  have k₂ := T.last_mem
  have l₁ := T.neg_one_lt
  have l₂ := T.lt_one
  constructor <;> intro hlt
  · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine ⟨l₁.le, by linarith [k₁.2, k₂.2], by linarith [k₁.1, k₂.1], by linarith,
        fun c hc => ?_⟩ <;>
      by_contra hne <;> refine other c (fun e => ?_) (fun e => ?_)
        ⟨hc.1, by linarith [hc.2, k₁.2, k₂.2]⟩ <;>
      first
      | exact hne e
      | (subst e; linarith [hc.2])
  · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine ⟨by linarith [k₁.1, k₂.1], l₂.le, by linarith, by linarith [k₁.2, k₂.2],
        fun c hc => ?_⟩ <;>
      by_contra hne <;> refine other c (fun e => ?_) (fun e => ?_)
        ⟨by linarith [hc.1, k₁.1, k₂.1], hc.2⟩ <;>
      first
      | exact hne e
      | (subst e; linarith [hc.1])

include H

/-- Inside the window the segments through a height other than the three are those through the
common height. -/
theorem crossing_iff_rest {m : Fin S.numSegments} (h₁ : m ≠ S.segmentAt u true)
    (h₂ : m ≠ S.segmentAt u false) (h₃ : m ≠ S.segmentAt v false) {x : ℝ}
    (hx : x ∈ Icc (h - w) (h + w)) :
    ((L.pos (S.node m false) 1 - x) * (L.pos (S.node m true) 1 - x) < 0 ↔
        (L₀.pos (S.node m false) 1 - h) * (L₀.pos (S.node m true) 1 - h) < 0) ∧
      ((L.pos (L.lowNode m) 1 ≤ x ∧ x < L.pos (L.highNode m) 1) →
        (L₀.pos (S.node m false) 1 - h) * (L₀.pos (S.node m true) 1 - h) < 0) := by
  obtain ⟨a₁, a₂⟩ := H.node_ne_both h₁ h₂ h₃ false
  obtain ⟨b₁, b₂⟩ := H.node_ne_both h₁ h₂ h₃ true
  rw [across_iff_mem_Ico]
  rcases T.far _ a₁ a₂ with ⟨p, p'⟩ | ⟨p, p'⟩ <;> rcases T.far _ b₁ b₂ with ⟨r, r'⟩ | ⟨r, r'⟩ <;>
    refine ⟨?_, ?_⟩
  · exact iff_of_false (mul_pos_of_neg_of_neg (by linarith [hx.1]) (by linarith [hx.1])).not_gt
      (mul_pos_of_neg_of_neg (by linarith) (by linarith)).not_gt
  · rintro (⟨e, e'⟩ | ⟨e, e'⟩) <;> linarith [hx.1]
  · exact iff_of_true (mul_neg_of_neg_of_pos (by linarith [hx.1]) (by linarith [hx.2]))
      (mul_neg_of_neg_of_pos (by linarith) (by linarith))
  · exact fun _ => mul_neg_of_neg_of_pos (by linarith) (by linarith)
  · exact iff_of_true (mul_neg_of_pos_of_neg (by linarith [hx.2]) (by linarith [hx.1]))
      (mul_neg_of_pos_of_neg (by linarith) (by linarith))
  · exact fun _ => mul_neg_of_pos_of_neg (by linarith) (by linarith)
  · exact iff_of_false (mul_pos (by linarith [hx.2]) (by linarith [hx.2])).not_gt
      (mul_pos (by linarith) (by linarith)).not_gt
  · rintro (⟨e, e'⟩ | ⟨e, e'⟩) <;> linarith [hx.2]

omit H in
/-- The three segments of the pair do not pass the common height. -/
theorem crossing_ne (i : L₀.Crossing h) :
    i.1 ≠ S.segmentAt u true ∧ i.1 ≠ S.segmentAt u false ∧ i.1 ≠ S.segmentAt v false := by
  have hu : L₀.pos (.inl u) 1 = h := T.heights_eq.1
  have hv : L₀.pos (.inl v) 1 = h := T.heights_eq.2
  have := i.2
  refine ⟨?_, ?_, ?_⟩ <;> intro e <;> rw [e] at this
  · simp [S.node_segmentAt, hu] at this
  · simp [S.node_segmentAt, hu] at this
  · simp [S.node_segmentAt, hv] at this

/-- A segment through a height of the window at the vertex `u` is the outer one of `v` or one
through the common height. -/
theorem crossing_first {m : Fin S.numSegments}
    (hm : (L.pos (S.node m false) 1 - L.height (.inl u)) *
      (L.pos (S.node m true) 1 - L.height (.inl u)) < 0) :
    m = S.segmentAt v false ∨
      (L₀.pos (S.node m false) 1 - h) * (L₀.pos (S.node m true) 1 - h) < 0 := by
  refine or_iff_not_imp_left.2 fun h₃ => ?_
  have off : ∀ b, S.node m b ≠ .inl u := fun b e => by
    cases b <;> simp [e, height, pos] at hm
  refine (T.crossing_iff_rest H (fun e => ?_) (fun e => ?_) h₃
    (Ioo_subset_Icc_self T.first_mem)).1.1 hm
  · exact off true (e ▸ S.node_segmentAt u true)
  · exact off false (e ▸ S.node_segmentAt u false)

/-- A segment through a height of the window at the vertex `v` is the outer one of `u` or one
through the common height. -/
theorem crossing_last {m : Fin S.numSegments}
    (hm : (L.pos (S.node m false) 1 - L.height (.inl v)) *
      (L.pos (S.node m true) 1 - L.height (.inl v)) < 0) :
    m = S.segmentAt u true ∨
      (L₀.pos (S.node m false) 1 - h) * (L₀.pos (S.node m true) 1 - h) < 0 := by
  refine or_iff_not_imp_left.2 fun h₁ => ?_
  have off : ∀ b, S.node m b ≠ .inl v := fun b e => by
    cases b <;> simp [e, height, pos] at hm
  refine (T.crossing_iff_rest H h₁ (fun e => ?_) (fun e => ?_)
    (Ioo_subset_Icc_self T.last_mem)).1.1 hm
  · exact off true (e ▸ H.node_middle)
  · exact off false (e ▸ S.node_segmentAt v false)

/-- The plan of a model follows it at the first vertex. -/
theorem isPairPlan_first (hne : L.height (.inl u) ≠ L.height (.inl v)) (r : ℝ) :
    L.IsPairPlan u true (S.segmentAt u true) (S.segmentAt u false) (S.segmentAt v false) h (M r)
      (L.height (.inl u)) (L.height (.inl v))
      (pairPlan u v h (M r) (L.height (.inl u)) (L.height (.inl v))) where
  height_eq := rfl
  ne := hne
  segmentAt_eq e := by cases e <;> rfl
  crossing m := T.crossing_first H m.2
  sign_arm := by
    have h₁ := T.first_sign
    have h₂ := (T.tight r).sign_armA
    exact mul_pos_of_same h₁ h₂
  sign_middle := by
    simp only [cond_true, H.dir_middle L]
    exact mul_self_pos.2 (sub_ne_zero.2 hne.symm)
  sign_other := by
    have h₁ := T.last_sign
    have h₂ := (T.tight r).sign_armB
    simp only [cond_true]
    exact mul_pos_of_same h₁ (by rwa [mul_neg, ← neg_mul])
  plan_arm := pairPlan_first
  plan_middle := pairPlan_middle H
  plan_other := pairPlan_last H
  plan_rest i := by
    obtain ⟨h₁, h₂, h₃⟩ := T.crossing_ne i
    exact pairPlan_rest h₁ h₂ h₃

/-- The plan of a model follows it at the second vertex. -/
theorem isPairPlan_last (hne : L.height (.inl u) ≠ L.height (.inl v)) (r : ℝ) :
    L.IsPairPlan v false (S.segmentAt v false) (S.segmentAt u false) (S.segmentAt u true) h
      (M r).swap (L.height (.inl v)) (L.height (.inl u))
      (pairPlan u v h (M r) (L.height (.inl u)) (L.height (.inl v))) where
  height_eq := rfl
  ne := hne.symm
  segmentAt_eq e := by
    cases e
    · rfl
    · exact H.segmentAt_eq
  crossing m := T.crossing_last H m.2
  sign_arm := by
    have h₁ := T.last_sign
    have h₂ := (T.tight r).sign_armB
    simp only [cond_false, PairModel.swap]
    exact mul_pos_of_same h₁ (by rwa [mul_neg, ← neg_mul])
  sign_middle := by
    simp only [cond_false, H.dir_middle L]
    exact mul_self_pos.2 (sub_ne_zero.2 hne.symm)
  sign_other := by
    have h₁ := T.first_sign
    have h₂ := (T.tight r).sign_armA
    exact mul_pos_of_same h₁ h₂
  plan_arm := pairPlan_last H
  plan_middle := by rw [pairPlan_middle H]; exact middleLine_swap hne
  plan_other := pairPlan_first
  plan_rest i := by
    obtain ⟨h₁, h₂, h₃⟩ := T.crossing_ne i
    exact pairPlan_rest h₁ h₂ h₃

/-- A segment going on upwards from a height in the window is one of the pair or one through the
common height. -/
theorem across_cases {x : ℝ} (hx : x ∈ Icc (h - w) (h + w)) (m : L.Across x) :
    m.1 = S.segmentAt u true ∨ m.1 = S.segmentAt u false ∨ m.1 = S.segmentAt v false ∨
      (L₀.pos (S.node m.1 false) 1 - h) * (L₀.pos (S.node m.1 true) 1 - h) < 0 := by
  by_cases h₁ : m.1 = S.segmentAt u true
  · exact .inl h₁
  by_cases h₂ : m.1 = S.segmentAt u false
  · exact .inr (.inl h₂)
  by_cases h₃ : m.1 = S.segmentAt v false
  · exact .inr (.inr (.inl h₃))
  exact .inr (.inr (.inr ((T.crossing_iff_rest H h₁ h₂ h₃ hx).2 m.2)))

/-- The plan of the first model is the layout. -/
theorem pairPlan_zero {x : ℝ} (hx : x ∈ Icc (h - w) (h + w)) (m : L.Across x) :
    pairPlan u v h (M 0) (L.height (.inl u)) (L.height (.inl v)) m.1 = L.levelPoint m.1 := by
  rw [T.model_zero]
  exact pairPlan_pairModel H (dir_ne_zero_across m) (T.across_cases H hx m)

/-- The middle segment stays away from the edges. -/
theorem ne_middle_of_edge {y : ℝ} (hy : y = h - w ∨ y = h + w) (m : L.Across y) :
    m.1 ≠ S.segmentAt u false := fun e => by
  have hm := m.2
  rw [across_iff_mem_Ico, e, H.node_middle, S.node_segmentAt] at hm
  rcases hy with rfl | rfl <;> rcases hm with ⟨_, _⟩ | ⟨_, _⟩ <;>
    linarith [T.pos_first.1, T.pos_first.2, T.pos_last.1, T.pos_last.2]

/-- On the edges of the window the plans keep the segments apart. -/
theorem isLevel_pairPlan {y : ℝ} (hy : y = h - w ∨ y = h + w) (r : ℝ) :
    IsLevel fun m : L.Across y =>
      pairPlan u v h (M r) (L.height (.inl u)) (L.height (.inl v)) m.1 y y := by
  have hmem : y ∈ Icc (h - w) (h + w) := by
    rcases hy with rfl | rfl <;> constructor <;> linarith [T.first_mem.1, T.first_mem.2]
  have K := T.tight r
  set a := L.height (.inl u)
  set b := L.height (.inl v)
  have val : ∀ m : L.Across y,
      (m.1 = S.segmentAt u true ∧ pairPlan u v h (M r) a b m.1 y y = (M r).armA.line a y y) ∨
      (m.1 = S.segmentAt v false ∧ pairPlan u v h (M r) a b m.1 y y = (M r).armB.line b y y) ∨
      ∃ i : L₀.Crossing h, m.1 = i.1 ∧
        pairPlan u v h (M r) a b m.1 y y = otherLine h ((M r).others i) y y := fun m => by
    rcases T.across_cases H hmem m with e | e | e | e
    · exact .inl ⟨e, by rw [e, pairPlan_first]⟩
    · exact absurd e (T.ne_middle_of_edge H hy m)
    · exact .inr (.inl ⟨e, by rw [e, pairPlan_last H]⟩)
    · obtain ⟨h₁, h₂, h₃⟩ := T.crossing_ne ⟨m.1, e⟩
      exact .inr (.inr ⟨⟨m.1, e⟩, rfl,
        congrFun (congrFun (pairPlan_rest (i := ⟨m.1, e⟩) h₁ h₂ h₃) y) y⟩)
  constructor
  · intro m n e
    dsimp only at e
    rcases val m with ⟨em, vm⟩ | ⟨em, vm⟩ | ⟨i, em, vm⟩ <;>
      rcases val n with ⟨en, vn⟩ | ⟨en, vn⟩ | ⟨j, en, vn⟩ <;> rw [vm, vn] at e
    · exact Subtype.ext (em.trans en.symm)
    · exact absurd e (K.arms_ne y hmem y hmem)
    · exact absurd e.symm (K.others_ne_arm y hmem y hmem j).1
    · exact absurd e.symm (K.arms_ne y hmem y hmem)
    · exact Subtype.ext (em.trans en.symm)
    · exact absurd e.symm (K.others_ne_arm y hmem y hmem j).2
    · exact absurd e (K.others_ne_arm y hmem y hmem i).1
    · exact absurd e (K.others_ne_arm y hmem y hmem i).2
    · exact Subtype.ext (em.trans ((congrArg Subtype.val ((K.isLevel_others y hmem).1 e)).trans
        en.symm))
  · intro m
    show (pairPlan u v h (M r) a b m.1 y y).2 ≠ 0
    rcases val m with ⟨_, vm⟩ | ⟨_, vm⟩ | ⟨i, _, vm⟩ <;> rw [vm]
    · exact horizontalPart_ne_zero (K.independent_arm y hmem).1
        (right_ne_zero_of_mul K.sign_armA.ne')
    · exact horizontalPart_ne_zero (K.independent_arm y hmem).2
        (right_ne_zero_of_mul K.sign_armB.ne')
    · exact (K.isLevel_others y hmem).2 i

end IsStraightWindow

end Layout

end Canon.Skein.RibbonLevel

end

/-
Tests for the segments of a curve diagram.
-/
import Canon.Skein.Diagram.Segment
import Canon.Skein.Diagram.Taut
import Canon.Lemmas.CurveDiagram.CrossedArcs
import Canon.Lemmas.CurveDiagram.PuncturedPlane

/-!
# Tests for `Canon.Skein.Diagram.Segment`

* Properties: a segment is determined by its component and its two parameters; its endpoints are
  sent to crossings or to marked points, and no crossing lies over a marked point; on an arc it
  is a subinterval of `[0, 1]`; the reversed segment is a segment; on a circle the parameters of
  a segment are normalised, so that two segments whose parameters differ by one integer are
  equal.
* The notion through `CurveDiagram.WeakSegment`: the segments are the weak segments that satisfy
  `CurveDiagram.WeakSegment.IsSegment`, up to the integer by which the two parameters on a circle
  are moved.
* Values: a diagram without crossings has twice as many segments as arcs; the two crossed arcs
  have `12` segments, the kinked loop has `4`, and both lists are complete.
* Real examples: the halves of the crossed arcs and the whole arcs, in both directions; the kink
  of the kinked loop and the rest of the circle, in both directions.
* Non-examples: an interval that ends at a point which is neither an end of an arc nor over a
  crossing; a single point; the whole circle run once round from the crossing to itself; a
  simple closed curve has no segment at all.
-/

namespace CurveDiagram.SegmentSanity

open Set
open scoped Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} {D : CurveDiagram I S P}

/-- A segment is determined by its component and the parameters of its two endpoints. -/
theorem segment_ext {σ τ : D.Segment} (hc : σ.comp = τ.comp) (hs : σ.src = τ.src)
    (ht : σ.tgt = τ.tgt) : σ = τ := by
  cases σ
  cases τ
  simp only at hc hs ht
  subst hc hs ht
  rfl

/-- No crossing lies over a marked point. -/
theorem path_notMem_cross_of_isLeft (D : CurveDiagram I S P) (i : Fin D.nA) {s : ℝ}
    (hs : s = 0 ∨ s = 1) : D.path (.inl i) s ∉ D.cross := by
  rintro ⟨a, b, -, ha, -, hxa, -⟩
  have h1 : D.path (.inl i) s ∈ (P : Set S) := by
    rcases hs with rfl | rfl
    · exact (D.end_mem i).1
    · exact (D.end_mem i).2
  exact D.notMem a.1 a.2 ha (Or.inr (hxa ▸ h1))

/-- The initial endpoint of a segment is sent to a crossing of the diagram or to a marked
point. -/
theorem path_src_mem (σ : D.Segment) : D.path σ.comp σ.src ∈ D.cross ∪ ↑P := by
  rcases σ.isSegmentNode_src with ⟨hc, h⟩ | h
  · right
    rcases hσ : σ.comp with i | j
    · rcases h with h | h <;> rw [h]
      · exact (D.end_mem i).1
      · exact (D.end_mem i).2
    · simp [hσ] at hc
  · exact Or.inl h

/-- The final endpoint of a segment is sent to a crossing of the diagram or to a marked point. -/
theorem path_tgt_mem (σ : D.Segment) : D.path σ.comp σ.tgt ∈ D.cross ∪ ↑P := by
  rcases σ.isSegmentNode_tgt with ⟨hc, h⟩ | h
  · right
    rcases hσ : σ.comp with i | j
    · rcases h with h | h <;> rw [h]
      · exact (D.end_mem i).1
      · exact (D.end_mem i).2
    · simp [hσ] at hc
  · exact Or.inl h

/-- A segment on an arc is a subinterval of the arc `[0, 1]`. -/
theorem uIcc_subset_Icc_of_isLeft (σ : D.Segment) (h : σ.comp.isLeft) :
    uIcc σ.src σ.tgt ⊆ Icc (0 : ℝ) 1 := by
  have hs := σ.src_mem
  have ht := σ.tgt_mem
  rcases hσ : σ.comp with i | j
  · rw [hσ] at hs ht
    exact OrdConnected.uIcc_subset ordConnected_Icc hs ht
  · simp [hσ] at h

/-- A circle of a diagram is run with period `1`. -/
theorem path_add_intCast (D : CurveDiagram I S P) (j : Fin D.nL) (s : ℝ) (n : ℤ) :
    D.path (.inr j) (s + n) = D.path (.inr j) s := by
  have h := (D.periodic j).int_mul n s
  simpa using h

/-- On a circle the points at which a segment may end are given by their parameters up to
integers. -/
theorem isSegmentNode_add_intCast (D : CurveDiagram I S P) (j : Fin D.nL) (s : ℝ) (n : ℤ) :
    D.IsSegmentNode (.inr j) (s + n) ↔ D.IsSegmentNode (.inr j) s := by
  simp [IsSegmentNode, path_add_intCast]

/-- The orientation of a segment can be reversed: the same subinterval of `X`, run from the final
endpoint to the initial one, is a segment.  On a circle the parameters of the reversed segment
are those of the segment up to one integer. -/
theorem exists_reverse (σ : D.Segment) :
    ∃ τ : D.Segment, τ.comp = σ.comp ∧
      ∃ n : ℤ, (σ.comp.isLeft → n = 0) ∧ τ.src = σ.tgt + n ∧ τ.tgt = σ.src + n := by
  obtain ⟨c, s, t, hne, hlt, hs, ht, hns, hnt⟩ := σ
  rcases c with i | j
  · exact ⟨⟨.inl i, t, s, hne.symm, by simp, ht, hs, hnt, hns⟩, rfl, 0, fun _ => rfl, by simp,
      by simp⟩
  · have h1 := hlt rfl
    refine ⟨⟨.inr j, t + (-⌊t⌋ : ℤ), s + (-⌊t⌋ : ℤ), fun h => hne (add_right_cancel h).symm,
      fun _ => ⟨⟨?_, ?_⟩, ?_⟩, trivial, trivial,
      (isSegmentNode_add_intCast D j t _).2 hnt, (isSegmentNode_add_intCast D j s _).2 hns⟩,
      rfl, -⌊t⌋, by simp, rfl, rfl⟩
    · push_cast
      linarith [Int.floor_le t]
    · push_cast
      linarith [Int.lt_floor_add_one t]
    · rw [add_sub_add_right_eq_sub, abs_sub_comm]
      exact h1.2

/-- Every oriented subinterval of `X` is given once: two segments on the same component whose
parameters differ by one integer are equal. -/
theorem eq_of_add_intCast {σ τ : D.Segment} (hc : σ.comp = τ.comp) (n : ℤ)
    (hs : τ.src = σ.src + n) (ht : τ.tgt = σ.tgt + n) : σ = τ := by
  suffices h : n = 0 by
    subst h
    exact segment_ext hc (by simp [hs]) (by simp [ht])
  have h1 := σ.src_mem
  have h2 := σ.tgt_mem
  have h3 := τ.src_mem
  have h4 := τ.tgt_mem
  have h5 := σ.lt_one
  have h6 := τ.lt_one
  have h7 := σ.src_ne_tgt
  rw [← hc] at h3 h4 h6
  rcases hσ : σ.comp with i | j
  · rw [hσ] at h1 h2 h3 h4
    rw [hs] at h3
    rw [ht] at h4
    by_contra hn
    rcases lt_or_gt_of_ne hn with hn | hn
    · have h8 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
      exact h7 (by linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h4.1])
    · have h8 : (1 : ℝ) ≤ n := by exact_mod_cast Int.add_one_le_of_lt hn
      exact h7 (by linarith [h1.1, h1.2, h2.1, h2.2, h3.2, h4.2])
  · have h8 := (h5 (by simp [hσ])).1
    have h9 := (h6 (by simp [hσ])).1
    rw [hs] at h9
    have h10 : (n : ℝ) < 1 := by linarith [h8.1, h9.2]
    have h11 : (-1 : ℝ) < n := by linarith [h8.2, h9.1]
    have h12 : n < 1 := by exact_mod_cast h10
    have h13 : -1 < n := by exact_mod_cast h11
    omega

/-- The segments are the segments of `CurveDiagram.WeakSegment.IsSegment`: every segment is a
weak segment that runs less than once round a circle, with the same component and the same
parameters. -/
theorem exists_weakSegment (σ : D.Segment) :
    ∃ w : D.WeakSegment, w.comp = σ.comp ∧ w.src = σ.src ∧ w.tgt = σ.tgt ∧ w.IsSegment := by
  refine ⟨⟨σ.comp, σ.src, σ.tgt, σ.src_mem, σ.tgt_mem, σ.src_ne_tgt, σ.isSegmentNode_src.symm,
    σ.isSegmentNode_tgt.symm⟩, rfl, rfl, rfl, ?_⟩
  change σ.comp.isLeft = true ∨ |σ.tgt - σ.src| < 1
  rcases hσ : σ.comp with i | j
  · exact Or.inl (by simp)
  · exact Or.inr (σ.lt_one (by simp [hσ])).2

/-- Conversely every weak segment that runs less than once round a circle is a segment, after
its two parameters on a circle have been moved by one integer. -/
theorem exists_segment_of_isSegment (w : D.WeakSegment) (h : w.IsSegment) :
    ∃ (σ : D.Segment) (n : ℤ), (w.comp.isLeft → n = 0) ∧ σ.comp = w.comp ∧
      σ.src = w.src + n ∧ σ.tgt = w.tgt + n := by
  obtain ⟨c, s, t, hs, ht, hne, hns, hnt⟩ := w
  rcases c with i | j
  · exact ⟨⟨.inl i, s, t, hne, by simp, hs, ht, hns.symm, hnt.symm⟩, 0, fun _ => rfl, rfl,
      by simp, by simp⟩
  · have h1 : |t - s| < 1 := by
      rcases h with h | h
      · simp at h
      · exact h
    refine ⟨⟨.inr j, s + (-⌊s⌋ : ℤ), t + (-⌊s⌋ : ℤ), fun h => hne (add_right_cancel h),
      fun _ => ⟨⟨?_, ?_⟩, ?_⟩, trivial, trivial,
      (isSegmentNode_add_intCast D j s _).2 hns.symm,
      (isSegmentNode_add_intCast D j t _).2 hnt.symm⟩, -⌊s⌋, by simp, rfl, rfl, rfl⟩
    · push_cast
      linarith [Int.floor_le s]
    · push_cast
      linarith [Int.lt_floor_add_one s]
    · rw [add_sub_add_right_eq_sub]
      exact h1

/-- In a diagram without crossings the segments are the arcs, each with its two orientations:
there are twice as many segments as arcs, and none on a circle. -/
theorem card_segment_of_cross_eq_empty (h : D.cross = ∅) : Nat.card D.Segment = 2 * D.nA := by
  have hnode : ∀ (c : Fin D.nA ⊕ Fin D.nL) (s : ℝ), D.IsSegmentNode c s →
      c.isLeft ∧ (s = 0 ∨ s = 1) := by
    rintro c s (h1 | h1)
    · exact h1
    · rw [h] at h1
      exact absurd h1 (notMem_empty _)
  let f : Fin D.nA × Bool → D.Segment := fun p =>
    ⟨.inl p.1, if p.2 then 0 else 1, if p.2 then 1 else 0, by cases p.2 <;> simp, by simp,
      by cases p.2 <;> simp [dom], by cases p.2 <;> simp [dom],
      Or.inl ⟨rfl, by cases p.2 <;> simp⟩, Or.inl ⟨rfl, by cases p.2 <;> simp⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i, b⟩ ⟨i', b'⟩ hii
      have h1 : (Sum.inl i : Fin D.nA ⊕ Fin D.nL) = Sum.inl i' := congrArg Segment.comp hii
      have h2 : (if b then (0 : ℝ) else 1) = if b' then 0 else 1 := congrArg Segment.src hii
      rw [Sum.inl.injEq] at h1
      subst h1
      cases b <;> cases b' <;> simp at h2 ⊢
    · intro σ
      obtain ⟨hc, hs⟩ := hnode _ _ σ.isSegmentNode_src
      obtain ⟨-, ht⟩ := hnode _ _ σ.isSegmentNode_tgt
      have hne := σ.src_ne_tgt
      rcases hσ : σ.comp with i | j
      · rcases hs with hs | hs <;> rcases ht with ht | ht
        · exact absurd (hs.trans ht.symm) hne
        · exact ⟨(i, true), segment_ext hσ.symm (by simp [f, hs]) (by simp [f, ht])⟩
        · exact ⟨(i, false), segment_ext hσ.symm (by simp [f, hs]) (by simp [f, ht])⟩
        · exact absurd (hs.trans ht.symm) hne
      · simp [hσ] at hc
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  simp [mul_comm]

end General

/-! ### The two crossed arcs -/

/-- On each of the two crossed arcs a segment may end at three points: the two ends of the arc
and its middle, which lies over the crossing. -/
theorem isSegmentNode_crossedArcs_iff (j : Fin 2) (s : ℝ) :
    crossedArcs.IsSegmentNode (.inl j) s ↔ s = 0 ∨ s = 1 / 2 ∨ s = 1 := by
  have h1 : crossedArcs.path (.inl j) s ∈ crossedArcs.cross ↔ s = 1 / 2 := by
    rw [cross_crossedArcs, mem_singleton_iff]
    change (2 * s - 1) • crossedDir j = 0 ↔ _
    rw [smul_eq_zero, or_iff_left (crossedDir_ne_zero j)]
    constructor <;> intro h <;> linarith
  simp only [IsSegmentNode, h1]
  tauto

/-- The three points of an arc at which a segment may end, by increasing parameter. -/
noncomputable def node : Fin 3 → ℝ := ![0, 1 / 2, 1]

theorem node_injective : Function.Injective node := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [node] at h ⊢

/-- Real examples: on each of the two crossed arcs, any two different points among the two ends
and the middle are the endpoints of a segment, in each direction: the two halves of the arc and
the whole arc, each with its two orientations. -/
theorem exists_segment_crossedArcs (j : Fin 2) {a b : Fin 3} (hab : a ≠ b) :
    ∃ σ : crossedArcs.Segment, σ.comp = .inl j ∧ σ.src = node a ∧ σ.tgt = node b := by
  have hmem : ∀ a : Fin 3, node a ∈ Icc (0 : ℝ) 1 := by
    intro a
    fin_cases a <;> norm_num [node]
  have hnode : ∀ a : Fin 3, crossedArcs.IsSegmentNode (.inl j) (node a) := by
    intro a
    rw [isSegmentNode_crossedArcs_iff]
    fin_cases a <;> simp [node]
  exact ⟨⟨.inl j, node a, node b, fun h => hab (node_injective h), fun h => Bool.noConfusion h,
    hmem a, hmem b,
    hnode a, hnode b⟩, rfl, rfl, rfl⟩

/-- The first half of the horizontal arc, from its end `-1` to the crossing, is a segment. -/
theorem exists_segment_crossedArcs_half :
    ∃ σ : crossedArcs.Segment, σ.comp = .inl (0 : Fin 2) ∧ σ.src = 0 ∧ σ.tgt = 1 / 2 := by
  obtain ⟨σ, h1, h2, h3⟩ := exists_segment_crossedArcs 0 (a := 0) (b := 1) (by decide)
  exact ⟨σ, h1, by simpa [node] using h2, by simpa [node] using h3⟩

/-- The same half run backwards, from the crossing to the end `-1`, is another segment: a
segment carries an orientation. -/
theorem exists_segment_crossedArcs_half_reversed :
    ∃ σ : crossedArcs.Segment, σ.comp = .inl (0 : Fin 2) ∧ σ.src = 1 / 2 ∧ σ.tgt = 0 := by
  obtain ⟨σ, h1, h2, h3⟩ := exists_segment_crossedArcs 0 (a := 1) (b := 0) (by decide)
  exact ⟨σ, h1, by simpa [node] using h2, by simpa [node] using h3⟩

/-- Every segment of the crossed arcs lies on one of the two arcs and joins two different points
among the two ends of the arc and its middle. -/
theorem exists_node_eq_crossedArcs (σ : crossedArcs.Segment) :
    ∃ (j : Fin 2) (a b : Fin 3), a ≠ b ∧ σ.comp = .inl j ∧ σ.src = node a ∧ σ.tgt = node b := by
  have hs := σ.isSegmentNode_src
  have ht := σ.isSegmentNode_tgt
  have hne := σ.src_ne_tgt
  rcases hσ : σ.comp with j | j
  swap
  · exact j.elim0
  rw [hσ] at hs ht
  replace hs := (isSegmentNode_crossedArcs_iff j _).1 hs
  replace ht := (isSegmentNode_crossedArcs_iff j _).1 ht
  have key : ∀ s : ℝ, s = 0 ∨ s = 1 / 2 ∨ s = 1 → ∃ a : Fin 3, s = node a := by
    rintro s (rfl | rfl | rfl)
    · exact ⟨0, by simp [node]⟩
    · exact ⟨1, by simp [node]⟩
    · exact ⟨2, by simp [node]⟩
  obtain ⟨a, ha⟩ := key _ hs
  obtain ⟨b, hb⟩ := key _ ht
  exact ⟨j, a, b, fun h => hne (by rw [ha, hb, h]), rfl, ha, hb⟩

/-- The complete list of the oriented subintervals that are segments of the crossed arcs. -/
theorem src_tgt_mem_crossedArcs (σ : crossedArcs.Segment) :
    (σ.src, σ.tgt) ∈ ({(0, 1 / 2), (1 / 2, 0), (1 / 2, 1), (1, 1 / 2), (0, 1), (1, 0)} :
      Set (ℝ × ℝ)) := by
  obtain ⟨j, a, b, hab, -, ha, hb⟩ := exists_node_eq_crossedArcs σ
  rw [ha, hb]
  fin_cases a <;> fin_cases b <;> simp [node] at hab ⊢

/-- The crossed arcs have twelve segments: on each of the two arcs the two halves and the whole
arc, each with its two orientations. -/
theorem card_segment_crossedArcs : Nat.card crossedArcs.Segment = 12 := by
  let f : Fin 2 × {p : Fin 3 × Fin 3 // p.1 ≠ p.2} → crossedArcs.Segment := fun q =>
    (exists_segment_crossedArcs q.1 q.2.2).choose
  have hf : ∀ q, (f q).comp = .inl q.1 ∧ (f q).src = node q.2.1.1 ∧ (f q).tgt = node q.2.1.2 :=
    fun q => (exists_segment_crossedArcs q.1 q.2.2).choose_spec
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨j, ⟨⟨a, b⟩, hab⟩⟩ ⟨j', ⟨⟨a', b'⟩, hab'⟩⟩ h
      have h1 := (hf ⟨j, ⟨⟨a, b⟩, hab⟩⟩)
      have h2 := (hf ⟨j', ⟨⟨a', b'⟩, hab'⟩⟩)
      rw [h] at h1
      have e1 : j = j' := Sum.inl_injective (h1.1.symm.trans h2.1)
      have e2 : a = a' := node_injective (h1.2.1.symm.trans h2.2.1)
      have e3 : b = b' := node_injective (h1.2.2.symm.trans h2.2.2)
      subst e1 e2 e3
      rfl
    · intro σ
      obtain ⟨j, a, b, hab, hc, ha, hb⟩ := exists_node_eq_crossedArcs σ
      have h1 := hf ⟨j, ⟨⟨a, b⟩, hab⟩⟩
      exact ⟨⟨j, ⟨⟨a, b⟩, hab⟩⟩, segment_ext (h1.1.trans hc.symm) (h1.2.1.trans ha.symm)
        (h1.2.2.trans hb.symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card]
  rfl

/-- Non-example: the interval from an end of an arc to a point that is neither an end nor over
the crossing is not a segment; no segment of the crossed arcs ends at the parameter `1 / 4`. -/
theorem tgt_ne_quarter_crossedArcs (σ : crossedArcs.Segment) : σ.tgt ≠ 1 / 4 := by
  intro h
  have h1 := src_tgt_mem_crossedArcs σ
  rw [h] at h1
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at h1
  norm_num at h1

/-- Non-example: a point is not a segment, even the point over the crossing. -/
theorem not_exists_segment_crossedArcs_point :
    ¬ ∃ σ : crossedArcs.Segment, σ.src = 1 / 2 ∧ σ.tgt = 1 / 2 := by
  rintro ⟨σ, h1, h2⟩
  exact σ.src_ne_tgt (h1.trans h2.symm)

/-! ### The kinked loop -/

/-- On the kinked loop a segment may end at the two points over the crossing: the parameters
`1 / 3` and `2 / 3` up to integers. -/
theorem isSegmentNode_kinkedLoop_iff (c : Fin kinkedLoop.nA ⊕ Fin kinkedLoop.nL) (s : ℝ) :
    kinkedLoop.IsSegmentNode c s ↔ Int.fract s = 1 / 3 ∨ Int.fract s = 2 / 3 := by
  rcases c with i | j
  · exact i.elim0
  have h1 : kinkedLoop.path (.inr j) s = kinkedLoop.path (.inr j) (Int.fract s) := by
    have h := path_add_intCast kinkedLoop j (Int.fract s) ⌊s⌋
    rw [Int.fract_add_floor] at h
    exact h
  have h2 : kinkedLoop.path (.inr j) (Int.fract s) ∈ kinkedLoop.cross ↔
      Int.fract s = 1 / 3 ∨ Int.fract s = 2 / 3 := by
    rw [cross_kinkedLoop, mem_singleton_iff, path_kinkedLoop]
    constructor
    · intro h
      have h3 := kinkedCurve.simple (1 / 3) ⟨by norm_num, by norm_num⟩ (2 / 3)
        ⟨by norm_num, by norm_num⟩ (Int.fract s) ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
        (exp_add_exp_sq_one_third.trans exp_add_exp_sq_two_thirds.symm)
        (exp_add_exp_sq_one_third.trans h.symm)
      rcases h3 with h3 | h3 | h3
      · norm_num at h3
      · exact Or.inl h3.symm
      · exact Or.inr h3.symm
    · rintro (h | h) <;> rw [h]
      · exact exp_add_exp_sq_one_third
      · exact exp_add_exp_sq_two_thirds
  simp only [IsSegmentNode, h1, h2]
  simp

/-- The four oriented subintervals of the circle with both endpoints over the crossing of the
kinked loop: the kink from `1 / 3` to `2 / 3`, the rest of the circle from `2 / 3` to `4 / 3`,
and these two run backwards. -/
noncomputable def kinkedPair : Fin 4 → ℝ × ℝ :=
  ![(1 / 3, 2 / 3), (2 / 3, 4 / 3), (2 / 3, 1 / 3), (1 / 3, -1 / 3)]

theorem kinkedPair_injective : Function.Injective kinkedPair := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [kinkedPair] at h ⊢ <;> norm_num at h

/-- Real examples: the kink and the rest of the circle, each with its two orientations, are
segments of the kinked loop. -/
theorem exists_segment_kinkedLoop (k : Fin 4) :
    ∃ σ : kinkedLoop.Segment, σ.src = (kinkedPair k).1 ∧ σ.tgt = (kinkedPair k).2 := by
  have h1 : Int.fract (1 / 3 : ℝ) = 1 / 3 := Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩
  have h2 : Int.fract (2 / 3 : ℝ) = 2 / 3 := Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩
  have h3 : Int.fract (4 / 3 : ℝ) = 1 / 3 :=
    Int.fract_eq_iff.2 ⟨by norm_num, by norm_num, 1, by norm_num⟩
  have h4 : Int.fract (-1 / 3 : ℝ) = 2 / 3 :=
    Int.fract_eq_iff.2 ⟨by norm_num, by norm_num, -1, by norm_num⟩
  have hnode : ∀ s : ℝ, Int.fract s = 1 / 3 ∨ Int.fract s = 2 / 3 →
      kinkedLoop.IsSegmentNode (.inr (0 : Fin 1)) s :=
    fun s hs => (isSegmentNode_kinkedLoop_iff _ s).2 hs
  fin_cases k
  · exact ⟨⟨.inr (0 : Fin 1), 1 / 3, 2 / 3, by norm_num,
      fun _ => ⟨⟨by norm_num, by norm_num⟩, by rw [abs_lt]; constructor <;> norm_num⟩,
      trivial, trivial, hnode _ (Or.inl h1), hnode _ (Or.inr h2)⟩, rfl, rfl⟩
  · exact ⟨⟨.inr (0 : Fin 1), 2 / 3, 4 / 3, by norm_num,
      fun _ => ⟨⟨by norm_num, by norm_num⟩, by rw [abs_lt]; constructor <;> norm_num⟩,
      trivial, trivial, hnode _ (Or.inr h2), hnode _ (Or.inl h3)⟩, rfl, rfl⟩
  · exact ⟨⟨.inr (0 : Fin 1), 2 / 3, 1 / 3, by norm_num,
      fun _ => ⟨⟨by norm_num, by norm_num⟩, by rw [abs_lt]; constructor <;> norm_num⟩,
      trivial, trivial, hnode _ (Or.inr h2), hnode _ (Or.inl h1)⟩, rfl, rfl⟩
  · exact ⟨⟨.inr (0 : Fin 1), 1 / 3, -1 / 3, by norm_num,
      fun _ => ⟨⟨by norm_num, by norm_num⟩, by rw [abs_lt]; constructor <;> norm_num⟩,
      trivial, trivial, hnode _ (Or.inl h1), hnode _ (Or.inr h4)⟩, rfl, rfl⟩

/-- The kink of the kinked loop, from the parameter `1 / 3` to the parameter `2 / 3`, is a
segment: it starts and ends over the crossing. -/
theorem exists_segment_kinkedLoop_kink :
    ∃ σ : kinkedLoop.Segment, σ.src = 1 / 3 ∧ σ.tgt = 2 / 3 := by
  obtain ⟨σ, h1, h2⟩ := exists_segment_kinkedLoop 0
  exact ⟨σ, by simpa [kinkedPair] using h1, by simpa [kinkedPair] using h2⟩

/-- The complete list of the segments of the kinked loop: every segment is one of the four. -/
theorem exists_kinkedPair_eq (σ : kinkedLoop.Segment) :
    ∃ k : Fin 4, σ.src = (kinkedPair k).1 ∧ σ.tgt = (kinkedPair k).2 := by
  have hs := (isSegmentNode_kinkedLoop_iff _ _).1 σ.isSegmentNode_src
  have ht := (isSegmentNode_kinkedLoop_iff _ _).1 σ.isSegmentNode_tgt
  have hne := σ.src_ne_tgt
  have hlt : σ.src ∈ Ico (0 : ℝ) 1 ∧ |σ.tgt - σ.src| < 1 := by
    rcases hσ : σ.comp with i | j
    · exact i.elim0
    · exact σ.lt_one (by simp [hσ])
  obtain ⟨h0, h1⟩ := hlt
  rw [Int.fract_eq_self.2 ⟨h0.1, h0.2⟩] at hs
  rw [abs_lt] at h1
  have h2 : σ.tgt = ⌊σ.tgt⌋ + Int.fract σ.tgt := (Int.floor_add_fract _).symm
  have h3 : (-2 : ℝ) < ⌊σ.tgt⌋ := by
    rcases hs with hs | hs <;> rcases ht with ht | ht <;> linarith
  have h4 : ((⌊σ.tgt⌋ : ℤ) : ℝ) < 2 := by
    rcases hs with hs | hs <;> rcases ht with ht | ht <;> linarith
  have h5 : -2 < ⌊σ.tgt⌋ := by exact_mod_cast h3
  have h6 : ⌊σ.tgt⌋ < 2 := by exact_mod_cast h4
  generalize ⌊σ.tgt⌋ = n at h2 h5 h6
  have hn : n = -1 ∨ n = 0 ∨ n = 1 := by omega
  rcases hs with hs | hs <;> rcases ht with ht | ht <;> rcases hn with rfl | rfl | rfl <;>
    rw [ht] at h2 <;> push_cast at h2
  · linarith
  · exact absurd (hs.trans (by linarith)) hne
  · linarith
  · exact ⟨3, by simp [kinkedPair, hs], by simp [kinkedPair]; linarith⟩
  · exact ⟨0, by simp [kinkedPair, hs], by simp [kinkedPair]; linarith⟩
  · linarith
  · linarith
  · exact ⟨2, by simp [kinkedPair, hs], by simp [kinkedPair]; linarith⟩
  · exact ⟨1, by simp [kinkedPair, hs], by simp [kinkedPair]; linarith⟩
  · linarith
  · exact absurd (hs.trans (by linarith)) hne
  · linarith

/-- The kinked loop has four segments. -/
theorem card_segment_kinkedLoop : Nat.card kinkedLoop.Segment = 4 := by
  let f : Fin 4 → kinkedLoop.Segment := fun k => (exists_segment_kinkedLoop k).choose
  have hf : ∀ k, (f k).src = (kinkedPair k).1 ∧ (f k).tgt = (kinkedPair k).2 :=
    fun k => (exists_segment_kinkedLoop k).choose_spec
  have hcomp : ∀ σ τ : kinkedLoop.Segment, σ.comp = τ.comp := by
    intro σ τ
    rcases hσ : σ.comp with i | j
    · exact i.elim0
    rcases hτ : τ.comp with i | j'
    · exact i.elim0
    rw [Subsingleton.elim (α := Fin 1) j j']
  have hbij : Function.Bijective f := by
    constructor
    · intro k k' h
      have h1 := hf k
      rw [h] at h1
      exact kinkedPair_injective (Prod.ext (h1.1.symm.trans (hf k').1) (h1.2.symm.trans (hf k').2))
    · intro σ
      obtain ⟨k, h1, h2⟩ := exists_kinkedPair_eq σ
      exact ⟨k, segment_ext (hcomp _ _) ((hf k).1.trans h1.symm) ((hf k).2.trans h2.symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij)]
  simp

/-- Non-example: the whole circle, run from the crossing once round back to the crossing, is not
a segment: it is not a subinterval of the circle. -/
theorem not_exists_segment_kinkedLoop_round :
    ¬ ∃ σ : kinkedLoop.Segment, σ.src = 1 / 3 ∧ σ.tgt = 4 / 3 := by
  rintro ⟨σ, h1, h2⟩
  obtain ⟨k, h3, h4⟩ := exists_kinkedPair_eq σ
  have h5 : ((1 / 3 : ℝ), (4 / 3 : ℝ)) = kinkedPair k := Prod.ext (h1.symm.trans h3) (h2.symm.trans h4)
  fin_cases k <;> norm_num [kinkedPair] at h5

/-! ### A circle without crossings -/

/-- Non-example: a diagram made of one simple closed curve, here the core loop of the
once-punctured plane, has no segment at all: its source has no boundary and it has no
crossing. -/
theorem isEmpty_segment_coreLoop : IsEmpty coreLoop.Segment := by
  refine ⟨fun σ => ?_⟩
  rcases σ.isSegmentNode_src with ⟨hc, -⟩ | h
  · rcases hσ : σ.comp with i | j
    · exact i.elim0
    · simp [hσ] at hc
  · rw [cross_coreLoop] at h
    exact h

end CurveDiagram.SegmentSanity

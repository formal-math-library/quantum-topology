/-
Tests for the words of slices that are read off string diagrams.
-/
import Canon.Autonomous.Diagram.Sanity
import Canon.Lemmas.Autonomous.Segment
import Canon.Lemmas.Autonomous.ZigZag
import Canon.Published3.Autonomous.SweepWord

namespace Published3.SweepWord

universe u

open Autonomous Autonomous.Diagram Autonomous.WordCat DiagramSanity

variable {S : Signature.{u}}

/-! ### The word is determined by the diagram -/

/-- Two lists with the same members that are ordered by an asymmetric relation are equal. -/
theorem eq_of_pairwise {α : Type*} {r : α → α → Prop} (hr : ∀ a b, r a b → ¬ r b a) {l l' : List α}
    (h : l.Pairwise r) (h' : l'.Pairwise r) (hm : ∀ a, a ∈ l ↔ a ∈ l') : l = l' := by
  induction l generalizing l' with
  | nil => exact (List.eq_nil_iff_forall_not_mem.2 fun a ha => by simpa using (hm a).2 ha).symm
  | cons x l ih =>
    obtain _ | ⟨y, l'⟩ := l'
    · exact absurd ((hm x).1 List.mem_cons_self) List.not_mem_nil
    · rw [List.pairwise_cons] at h h'
      have hxy : x = y := by
        rcases List.mem_cons.1 ((hm x).1 List.mem_cons_self) with hx | hx
        · exact hx
        · rcases List.mem_cons.1 ((hm y).2 List.mem_cons_self) with hy | hy
          · exact hy.symm
          · exact absurd (h.1 y hy) (hr _ _ (h'.1 x hx))
      subst hxy
      have hne : ∀ a, r x a → a ≠ x := fun a ha hax => hr _ _ ha (by rwa [hax] at ha ⊢)
      refine congrArg _ (ih h.2 h'.2 fun a => ⟨fun ha => ?_, fun ha => ?_⟩)
      · exact (List.mem_cons.1 ((hm a).1 (List.mem_cons_of_mem _ ha))).resolve_left
          (hne a (h.1 a ha))
      · exact (List.mem_cons.1 ((hm a).2 (List.mem_cons_of_mem _ ha))).resolve_left
          (hne a (h'.1 a ha))

theorem eq_of_isCrossSection {D : Diagram S} {x : ℝ} {T : Set ℝ} {ws ws' : List (S.Obj × ℤ)}
    (h : IsCrossSection D x T ws) (h' : IsCrossSection D x T ws') : ws = ws' := by
  obtain ⟨l, rfl, hl, hm⟩ := h
  obtain ⟨l', rfl, hl', hm'⟩ := h'
  rw [eq_of_pairwise (fun _ _ => lt_asymm) hl hl' fun a => (hm a).trans (hm' a).symm]

theorem eq_of_isFan {α : Type u} {edges : List (Edge α)} {p : ℝ × ℝ} {s : ℝ}
    {ws ws' : List (α × ℤ)} (h : IsFan edges p s ws) (h' : IsFan edges p s ws') : ws = ws' := by
  obtain ⟨l, rfl, hl, h1, h2⟩ := h
  obtain ⟨l', rfl, hl', h1', h2'⟩ := h'
  refine congrArg _ (eq_of_pairwise (fun a b h3 h4 => ?_) hl hl' fun a =>
    ⟨fun ha => ?_, fun ha => ?_⟩)
  · have h5 : cross (b.1 - p) (a.1 - p) = -cross (a.1 - p) (b.1 - p) := by
      unfold cross
      ring
    rw [h5] at h4
    linarith
  · obtain ⟨h3, e, he, h4, h5⟩ := h1 a ha
    have := h2' e he a.1 h4 h3
    rwa [h5] at this
  · obtain ⟨h3, e, he, h4, h5⟩ := h1' a ha
    have := h2 e he a.1 h4 h3
    rwa [h5] at this

/-- Only one slice is seen at a point. -/
theorem eq_of_isSliceAt {D : Diagram S} {p : ℝ × ℝ} {s s' : Slab (wireSig S)}
    (h : IsSliceAt D p s) (h' : IsSliceAt D p s') : s = s' := by
  obtain ⟨σ, g, τ⟩ := s
  obtain ⟨σ', g', τ'⟩ := s'
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨h1', h2', h3', h4', h5'⟩ := h'
  have e1 := eq_of_isCrossSection h1 h1'
  have e2 := eq_of_isCrossSection h2 h2'
  have e3 := eq_of_isFan h3 h3'
  have e4 := eq_of_isFan h4 h4'
  dsimp only at e1 e2 e3 e4 h5 h5'
  have e5 : g = g' := by
    obtain f | x | x := g
    · exact ((h5' f).1 ((h5 f).2 rfl)).symm
    · obtain f | y | y := g'
      · exact (h5 f).1 ((h5' f).2 rfl)
      · rw [(List.cons.inj e4).1]
      · exact absurd e3 (by simp [Gen.dom])
    · obtain f | y | y := g'
      · exact (h5 f).1 ((h5' f).2 rfl)
      · exact absurd e3 (by simp [Gen.dom])
      · rw [(List.cons.inj (List.cons.inj e3).2).1]
  rw [e1, e2, e5]

/-- The word that is read off a diagram is determined by the diagram. -/
theorem eq_of_isSweepWord {D : Diagram S} {w w' : List (Slab (wireSig S))} (h : IsSweepWord D w)
    (h' : IsSweepWord D w') : w = w' := by
  obtain ⟨ps, hs, hm, hw⟩ := h
  obtain ⟨ps', hs', hm', hw'⟩ := h'
  obtain rfl := eq_of_pairwise (fun _ _ => lt_asymm) hs hs' fun a => (hm a).trans (hm' a).symm
  clear hs hm hs' hm'
  induction hw generalizing w' with
  | nil => exact (List.forall₂_nil_left_iff.1 hw').symm
  | cons h _ ih =>
    obtain ⟨s, w', h1, h2, rfl⟩ := List.forall₂_cons_left_iff.1 hw'
    rw [eq_of_isSliceAt h h1, ih h2]

/-! ### Examples -/

/-- The point of a segment that is not vertical at a given abscissa. -/
theorem mem_segment_iff {p q : ℝ × ℝ} (h : p.1 ≠ q.1) {x y : ℝ} : (x, y) ∈ segment ℝ p q ↔
    0 ≤ (x - p.1) / (q.1 - p.1) ∧ (x - p.1) / (q.1 - p.1) ≤ 1 ∧
      p.2 + (x - p.1) / (q.1 - p.1) * (q.2 - p.2) = y := by
  have h' : q.1 - p.1 ≠ 0 := sub_ne_zero.2 h.symm
  rw [mem_segment_iff_exists]
  constructor
  · rintro ⟨t, h0, h1, hx, hy⟩
    have ht : (x - p.1) / (q.1 - p.1) = t := by
      rw [div_eq_iff h']
      dsimp only at hx
      linarith
    rw [ht]
    exact ⟨h0, h1, hy.symm⟩
  · rintro ⟨h0, h1, hy⟩
    exact ⟨_, h0, h1, by rw [div_mul_cancel₀ _ h']; ring, hy.symm⟩

/-- The wires on one side of a point, given by the list of the far ends of the edges. -/
theorem isFan_of_mem {α : Type u} {edges : List (Edge α)} {p : ℝ × ℝ} {s : ℝ}
    (l : List ((ℝ × ℝ) × α × ℤ))
    (h : l.Pairwise fun a b => s * cross (a.1 - p) (b.1 - p) < 0)
    (h' : ∀ q w, (q, w) ∈ l ↔ 0 < s * (q.1 - p.1) ∧ ∃ e ∈ edges, e.Joins p q ∧ e.label = w) :
    IsFan edges p s (l.map Prod.snd) :=
  ⟨l, rfl, h, fun x hx => (h' x.1 x.2).1 hx,
    fun e he q h1 h2 => (h' q e.label).2 ⟨h2, e, he, h1, rfl⟩⟩

/-- The wires that meet a vertical line, given by the list of their heights. -/
theorem isCrossSection_of_mem {D : Diagram S} {x : ℝ} {T : Set ℝ} (l : List (ℝ × S.Obj × ℤ))
    (h : l.Pairwise fun a b => b.1 < a.1)
    (h' : ∀ y w, (y, w) ∈ l ↔ y ∈ T ∧ ∃ e ∈ D.edges, e.label = w ∧ (x, y) ∈ segment ℝ e.src e.tgt) :
    IsCrossSection D x T (l.map Prod.snd) :=
  ⟨l, rfl, h, fun a => h' a.1 a.2⟩

theorem exists_mem_three {α : Type*} {a b c : α} (P : α → Prop) :
    (∃ e ∈ [a, b, c], P e) ↔ P a ∨ P b ∨ P c := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-- A wire that turns back at `(2, 0)` and again at `(1, 4)`. -/
theorem zigzag_edges (a : S.Obj) (hz : ZZOK 0 3 2 (2, 0) (1, 4)) :
    (zzD 0 3 (a, 0) 2 (2, 0) (1, 4) hz : Diagram S).edges =
      [((0, 2), (2, 0), a, 0), ((2, 0), (1, 4), a, 1), ((1, 4), (3, 2), a, 0)] := by
  have h1 : zzMid (S := S) (a, 0) (2, 0) (1, 4) = ((2, 0), (1, 4), a, 1) := by
    rw [zzMid, if_pos (Or.inl (by norm_num)), if_pos (by norm_num)]
    rfl
  exact congrArg (fun e => [((0, 2), (2, 0), a, 0), e, ((1, 4), (3, 2), a, 0)]) h1

/-- The zig-zag is read as a cup followed by a cap. -/
theorem isSweepWord_zigzag (a : S.Obj) (hz : ZZOK 0 3 2 (2, 0) (1, 4)) :
    IsSweepWord (zzD 0 3 (a, 0) 2 (2, 0) (1, 4) hz : Diagram S)
      [⟨[], .cup (a, 0), [(a, 0)]⟩, ⟨[(a, 0)], .cap (a, 0), []⟩] := by
  have he := exists_mem_three (a := ((0, 2), (2, 0), a, 0)) (b := ((2, 0), (1, 4), a, 1))
    (c := (((1, 4), (3, 2), a, 0) : Edge S.Obj))
  rw [← zigzag_edges a hz] at he
  refine ⟨[(1, 4), (2, 0)], by norm_num, fun p => ?_, ?_⟩
  · have hb : (zzD 0 3 (a, 0) 2 (2, 0) (1, 4) hz : Diagram S).boxes = [] := rfl
    simp only [Diagram.IsTurn, he, hb, Edge.src, Edge.tgt, Edge.num, List.mem_cons, List.map_nil,
      List.not_mem_nil, or_false, false_or, not_false_eq_true, true_and]
    constructor
    · rintro (rfl | rfl) <;> norm_num
    · rintro ((⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) | (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) |
        (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)) <;> first | (norm_num at h; done) | norm_num
  · refine .cons ⟨isCrossSection_of_mem [] .nil ?_,
        isCrossSection_of_mem [(1, a, 0)] (by simp) ?_, isFan_of_mem [] .nil ?_,
        isFan_of_mem [((3, 2), a, 0), ((2, 0), a, 1)] (by norm_num [cross]) ?_,
        fun f => by simp [zzD]⟩
      (.cons ⟨isCrossSection_of_mem [(3, a, 0)] (by simp) ?_, isCrossSection_of_mem [] .nil ?_,
        isFan_of_mem [((1, 4), a, 1), ((0, 2), a, 0)] (by norm_num [cross]) ?_,
        isFan_of_mem [] .nil ?_, fun f => by simp [zzD]⟩ .nil)
    all_goals
      intro y w
      rw [he]
      simp only [Edge.src, Edge.tgt, Edge.label, Edge.obj, Edge.num, Edge.Joins]
      try rw [mem_segment_iff (by norm_num), mem_segment_iff (by norm_num),
        mem_segment_iff (by norm_num)]
      norm_num
      grind

/-- A diagram with a single box is read as this box. -/
theorem isSweepWord_box : IsSweepWord boxDiagram [⟨[], .box (), []⟩] := by
  have he : ∀ P : Edge boxSig.Obj → Prop, (∃ e ∈ boxDiagram.edges, P e) ↔
      P ((1, 0), (0, 1), true, 1) ∨ P ((0, -1), (1, 0), false, 0) ∨ P ((1, 0), (2, 0), true, 0) :=
    exists_mem_three
  have hb : (boxDiagram.boxes.map Prod.fst : List (ℝ × ℝ)) = [(1, 0)] := rfl
  refine ⟨[(1, 0)], by norm_num, fun p => ?_, ?_⟩
  · have : ∀ e ∈ boxDiagram.edges, ∀ e' ∈ boxDiagram.edges, e.tgt = e'.src → e.tgt = (1, 0) := by
      intro e h e' h' heq
      simp only [boxDiagram, List.mem_cons, List.not_mem_nil, or_false] at h h'
      rcases h with rfl | rfl | rfl <;> rcases h' with rfl | rfl | rfl <;>
        first | rfl | (norm_num [Edge.src, Edge.tgt] at heq)
    rw [hb]
    constructor
    · exact Or.inl
    · rintro (h | ⟨-, e, h, e', h', rfl, h1, -⟩)
      · exact h
      · exact List.mem_singleton.2 (this e h e' h' h1.symm)
  · refine .cons ⟨isCrossSection_of_mem [] .nil ?_, isCrossSection_of_mem [] .nil ?_,
      boxDiagram.box_dom ((1, 0), ()) List.mem_cons_self,
      boxDiagram.box_cod ((1, 0), ()) List.mem_cons_self,
      fun _ => ⟨fun _ => rfl, fun _ => List.mem_cons_self⟩⟩ .nil
    all_goals
      intro y w
      rw [he]
      simp only [Edge.src, Edge.tgt, Edge.label, Edge.obj, Edge.num]
      rw [mem_segment_iff (by norm_num), mem_segment_iff (by norm_num),
        mem_segment_iff (by norm_num)]
      norm_num
      grind

/-- The diagram without wires and boxes is read as the empty word. -/
theorem isSweepWord_empty : IsSweepWord (emptyDiagram S) [] :=
  ⟨[], .nil, fun p => by simp [emptyDiagram, Diagram.IsTurn], .nil⟩

end Published3.SweepWord

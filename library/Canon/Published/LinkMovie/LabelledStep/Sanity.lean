import Canon.Published.LinkMovie.LabelledStep
import Canon.Published.LinkMovie.MoveEuler
import Canon.Published.LinkDiagram.Labelled.Sanity
import Canon.Diagram.Witnesses.Moves
import Mathlib.Tactic

/-!
# Tests for the steps of a movie of labelled link diagrams

* A step changes the set of labels as its kind says, and the number of components by the parity of
  the Euler characteristic of its elementary cobordism. It can be run backwards.
* The two strands at a saddle run in opposite directions.
* Only a component without crossings can die, and such a component can also merge with any other.
* The two components of the Hopf link merge into an unknotted circle with two crossings. Among the
  diagrams without crossings, the steps are determined by the labels. A torus has a movie with four
  steps.
-/

namespace Published.LinkMovie.LabelledStepSanity

open Diagram Diagram.Example Published.LinkDiagram Set

variable {ι : Type*} {X Y : Labelled ι} {i j : ι}

/-! ### Labels and components -/

/-- The labels of a diagram are those of the strands at its crossings and those of its components
without crossings. -/
theorem mem_range_label (X : Labelled ι) (x : ι) :
    x ∈ range X.label ↔ (∃ d, X.label (X.code.componentOf d) = x) ∨ x ∈ circleLabels X := by
  constructor
  · rintro ⟨c | l, rfl⟩
    · obtain ⟨d, rfl⟩ := Quotient.exists_rep c
      exact Or.inl ⟨d, rfl⟩
    · exact Or.inr ⟨l, rfl⟩
  · rintro (⟨d, rfl⟩ | ⟨l, rfl⟩)
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]

/-- A component with a crossing has another label than a component without crossings. -/
theorem label_componentOf_notMem_circleLabels (X : Labelled ι) (d : X.code.Dart) :
    X.label (X.code.componentOf d) ∉ circleLabels X := by
  rintro ⟨l, hl⟩
  exact Sum.inr_ne_inl (X.label_injective hl)

/-- The labels of a diagram with new arcs and new labels. -/
theorem range_label_of_redraws {edge : X.code.Dart → X.code.Dart} {f : ι → ι} {S : Set ι}
    (h : Redraws X Y edge f S) :
    range Y.label = (range fun d => f (X.label (X.code.componentOf d))) ∪ S := by
  obtain ⟨rfl, e, r, h⟩ := h
  ext x
  rw [mem_range_label, mem_union, mem_range]
  refine or_congr_left ⟨?_, ?_⟩
  · rintro ⟨d, rfl⟩
    refine ⟨(e.symm d.1, d.2 - r (e.symm d.1)), ?_⟩
    have := (h (e.symm d.1) (d.2 - r (e.symm d.1))).2.2.2
    rw [← this]
    simp
  · rintro ⟨d, rfl⟩
    exact ⟨_, (h d.1 d.2).2.2.2⟩

/-- The birth of a circle adds its label. -/
theorem range_label_birth (h : IsStep (.birth i) X Y) :
    range Y.label = insert i (range X.label) ∧ i ∉ range X.label := by
  refine ⟨?_, h.1⟩
  rw [range_label_of_redraws h.2]
  ext x
  rw [mem_insert_iff, mem_range_label, mem_union, mem_range, mem_insert_iff]
  simp only [id]
  tauto

/-- When two components merge, one of their labels remains. -/
theorem range_label_merge (h : IsStep (.merge i j) X Y) :
    range Y.label = range X.label \ {j} ∧ i ∈ range Y.label ∧ j ∈ range X.label := by
  classical
  obtain ⟨hij, hi, hj, h⟩ := h
  suffices H : range Y.label = range X.label \ {j} by
    exact ⟨H, H ▸ ⟨hi, hij⟩, hj⟩
  rcases h with ⟨a, b, ha, hb, h⟩ | ⟨k, hk, hk', h⟩
  · rw [range_label_of_redraws h]
    have hj' : j ∉ circleLabels X := hb ▸ label_componentOf_notMem_circleLabels X b
    ext x
    rw [mem_union, mem_sdiff, mem_range_label, mem_range, mem_singleton_iff]
    constructor
    · rintro (⟨d, rfl⟩ | hx)
      · by_cases hd : X.label (X.code.componentOf d) = j
        · rw [hd, Function.update_self]
          exact ⟨Or.inl ⟨a, ha⟩, hij⟩
        · rw [Function.update_of_ne hd]
          exact ⟨Or.inl ⟨d, rfl⟩, hd⟩
      · exact ⟨Or.inr hx, fun hxj => hj' (hxj ▸ hx)⟩
    · rintro ⟨⟨d, rfl⟩ | hx, hxj⟩
      · exact Or.inl ⟨d, by rw [Function.update_of_ne hxj, id]⟩
      · exact Or.inr hx
  · rw [range_label_of_redraws h]
    ext x
    rw [mem_union, mem_sdiff, mem_range, mem_singleton_iff, mem_image]
    have hj2 := (mem_range_label X j).1 hj
    constructor
    · rintro (⟨d, rfl⟩ | ⟨y, ⟨hy, hyk⟩, rfl⟩)
      · by_cases hd : X.label (X.code.componentOf d) = j
        · rw [hd, Function.update_self]
          exact ⟨hi, hij⟩
        · rw [Function.update_of_ne hd]
          exact ⟨⟨_, rfl⟩, hd⟩
      · by_cases hd : y = j
        · rw [hd, Function.update_self]
          exact ⟨hi, hij⟩
        · rw [Function.update_of_ne hd]
          exact ⟨(mem_range_label X y).2 (Or.inr hy), hd⟩
    · rintro ⟨hx, hxj⟩
      rcases (mem_range_label X x).1 hx with ⟨d, rfl⟩ | hx'
      · exact Or.inl ⟨d, by rw [Function.update_of_ne hxj, id]⟩
      · by_cases hxk : x = k
        · subst hxk
          obtain rfl : x = i := hk'.resolve_right hxj
          rcases hj2 with ⟨d, rfl⟩ | hj3
          · exact Or.inl ⟨d, by rw [Function.update_self]⟩
          · exact Or.inr ⟨j, ⟨hj3, fun h => hij h.symm⟩, by rw [Function.update_self]⟩
        · exact Or.inr ⟨x, ⟨hx', hxk⟩, by rw [Function.update_of_ne hxj, id]⟩

/-- Reidemeister moves keep the labels. -/
theorem range_label_moves (h : IsStep .moves X Y) : range Y.label = range X.label :=
  (Labelled.Sanity.range_label_eq h).symm

/-- Only a component without crossings can die. -/
theorem mem_circleLabels_of_death (h : IsStep (.death i) X Y) : i ∈ circleLabels X := by
  rw [h.2.1]
  exact mem_insert i _

/-- The kind of a step without its labels. -/
def moveKind : StepKind ι → Knot.MoveKind
  | .moves => .reidemeister
  | .birth _ => .birth
  | .death _ => .death
  | .merge _ _ => .saddle
  | .split _ _ => .saddle

/-- The number of components changes by the parity of the Euler characteristic of the elementary
cobordism: by one at a birth, a death and a saddle, and not at Reidemeister moves. -/
theorem ncard_range_label {k : StepKind ι} (h : IsStep k X Y) :
    ((range Y.label).ncard : ZMod 2) = (range X.label).ncard + (moveEuler (moveKind k) : ℤ) := by
  have two : (1 : ZMod 2) + 1 = 0 := rfl
  have birth : ∀ {X Y : Labelled ι} {i : ι}, IsBirth i X Y →
      (range Y.label).ncard = (range X.label).ncard + 1 := fun {X Y i} h => by
    have := range_label_birth (X := X) (Y := Y) (i := i) h
    rw [this.1, ncard_insert_of_notMem this.2 (toFinite _)]
  have merge : ∀ {X Y : Labelled ι} {i j : ι}, IsMerge i j X Y →
      (range X.label).ncard = (range Y.label).ncard + 1 := fun {X Y i j} h => by
    have := range_label_merge (X := X) (Y := Y) (i := i) (j := j) h
    rw [this.1, ncard_sdiff_singleton_add_one this.2.2 (toFinite _)]
  cases k with
  | moves => rw [range_label_moves h]; simp [moveKind, moveEuler]
  | birth i => rw [birth h]; simp [moveKind, moveEuler]
  | death i => rw [birth h]; simp [moveKind, moveEuler, add_assoc, two]
  | merge i j => rw [merge h]; simp [moveKind, moveEuler, add_assoc, two]
  | split i j => rw [merge h]; simp [moveKind, moveEuler]

/-- At a saddle between two strands with crossings the strands run in opposite directions. -/
theorem out_ne_of_redraws {a b : X.code.Dart} {f : ι → ι} {S : Set ι} (hab : a ≠ b)
    (h : Redraws X Y (detach X.code.edge a b) f S) :
    X.orientation.out a ≠ X.orientation.out b := by
  obtain ⟨-, e, r, h⟩ := h
  have hd : detach X.code.edge a b (a.1, a.2) = b := by
    rw [Prod.mk.eta, detach, Equiv.swap_apply_left, X.code.edge_edge,
      Equiv.swap_apply_of_ne_of_ne hab.symm fun h => X.code.edge_ne b h.symm]
  have h₁ := (h a.1 a.2).1
  rw [hd] at h₁
  have h₂ := Y.orientation.out_edge (e a.1, a.2 + r a.1)
  rw [h₁, (h b.1 b.2).2.2.1, (h a.1 a.2).2.2.1] at h₂
  simp only [Prod.mk.eta] at h₂
  intro h₃
  rw [h₃] at h₂
  revert h₂
  cases X.orientation.out b <;> decide

/-- A movie can be run backwards: births become deaths, and splitting components merge. -/
theorem exists_isStep_symm {k : StepKind ι} (h : IsStep k X Y) :
    ∃ k' : StepKind ι, IsStep k' Y X := by
  cases k with
  | moves => exact ⟨.moves, Relation.EqvGen.symm _ _ h⟩
  | birth i => exact ⟨.death i, h⟩
  | death i => exact ⟨.birth i, h⟩
  | merge i j => exact ⟨.split i j, h⟩
  | split i j => exact ⟨.merge i j, h⟩

/-- A diagram can be drawn anew without changes of its arcs in both directions. -/
theorem redraws_symm {S : Set ι} (h : Redraws X Y X.code.edge id S) :
    Redraws Y X Y.code.edge id (circleLabels X) := by
  obtain ⟨-, e, r, h⟩ := h
  refine ⟨rfl, e.symm, fun c => - r (e.symm c), fun c i => ?_⟩
  obtain ⟨c, rfl⟩ := e.surjective c
  have h' := h c (i - r c)
  simp only [sub_add_cancel, id] at h'
  simp only [Equiv.symm_apply_apply, id, ← sub_eq_add_neg, h', and_self, and_true]
  simp

/-- A circle without crossings can merge with any other component. It disappears, as if it had
died. -/
theorem isStep_merge_of_death (h : IsStep (.death j) X Y) (hi : i ∈ range Y.label) :
    IsStep (.merge i j) X Y := by
  classical
  have hX := range_label_birth (X := Y) (Y := X) h
  have hj := mem_circleLabels_of_death h
  have hj' : j ∉ circleLabels Y := fun hj' => h.1 ((mem_range_label Y j).2 (Or.inr hj'))
  obtain ⟨-, e, r, h'⟩ := redraws_symm h.2
  refine ⟨fun hij => h.1 (hij ▸ hi), hX.1 ▸ Or.inr hi, hX.1 ▸ Or.inl rfl,
    Or.inr ⟨j, hj, Or.inr rfl, ?_, e, r, fun c k => ?_⟩⟩
  · rw [h.2.1, insert_sdiff_self_of_notMem hj']
    refine (image_congr fun x hx => ?_).trans (image_id _) |>.symm
    exact Function.update_of_ne (fun hxj : x = j => hj' (hxj ▸ hx)) _ _
  · rw [Function.update_of_ne]
    · exact h' c k
    · exact fun hxj => label_componentOf_notMem_circleLabels X _ (hxj ▸ hj)

/-! ### Examples -/

/-- The arcs of the diagram that arises from the Hopf link by a saddle between its components. -/
def mergedEdge : Fin 2 × ZMod 4 → Fin 2 × ZMod 4
  | (0, 0) => (0, 1)
  | (0, 1) => (0, 0)
  | (0, 2) => (1, 1)
  | (0, 3) => (1, 0)
  | (1, 0) => (0, 3)
  | (1, 1) => (0, 2)
  | (1, 2) => (1, 3)
  | (1, 3) => (1, 2)

instance : Fact (IsPlanarPairing mergedEdge) := ⟨by decide⟩

/-- The diagram that arises from the Hopf link by a saddle between its components: a circle with two
curls. -/
def merged : PD :=
  ⟨2, mergedEdge, by decide, by decide, PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- It is the diagram of a knot, with the directions of the Hopf link. -/
def mergedKnot : Labelled (Fin 2) :=
  ⟨merged, ⟨hopfOrientation.out, by decide, by decide, fun i => i.elim0⟩, fun _ => 0,
    fun a b _ => (by decide : ∀ a b : merged.Component, a = b) a b⟩

/-- The components of the Hopf link merge into one component. -/
theorem isStep_merge_hopf :
    IsStep (.merge 0 1) (Labelled.Sanity.crossed (fun _ => true) 0 1 (by decide)) mergedKnot := by
  refine ⟨by decide, by decide, by decide, Or.inl ⟨((0 : Fin 2), 1), ((0 : Fin 2), 0), by decide,
    by decide, ?_, Equiv.refl _, fun _ => 0, fun c i => ⟨?_, ?_, ?_, ?_⟩⟩⟩
  · ext x
    exact ⟨fun ⟨l, _⟩ => l.elim0, fun ⟨l, _⟩ => l.elim0⟩
  · revert c i
    decide
  · revert c i
    decide
  · revert c i
    decide
  · have h : ∀ x : Fin 2, Function.update id 1 0 x = (0 : Fin 2) := by
      intro x
      fin_cases x <;> simp
    symm
    convert h _
    rfl

variable {m n : ℕ}

/-- Circles without crossings, with the labels `l`. -/
def circles (l : Fin n ↪ ι) : Labelled ι where
  code := unlink n
  orientation := unlinkOrientation n fun _ => true
  label := Labelled.Sanity.labelOf (D := unlink n) (fun d => d.1.elim0) (fun d => d.1.elim0) l
  label_injective := by
    rintro (a | a) (b | b) h
    · obtain ⟨d, rfl⟩ := Quotient.exists_rep a
      exact d.1.elim0
    · obtain ⟨d, rfl⟩ := Quotient.exists_rep a
      exact d.1.elim0
    · obtain ⟨d, rfl⟩ := Quotient.exists_rep b
      exact d.1.elim0
    · exact congrArg Sum.inr (l.injective h)

/-- All labels of such a diagram are labels of circles without crossings. -/
theorem circleLabels_circles (l : Fin n ↪ ι) : circleLabels (circles l) = range l := rfl

/-- All labels of such a diagram are labels of circles without crossings. -/
theorem range_label_circles (l : Fin n ↪ ι) : range (circles l).label = range l := by
  ext x
  rw [mem_range_label, circleLabels_circles]
  exact or_iff_right fun ⟨d, _⟩ => d.1.elim0

/-- Diagrams without crossings are only told apart by their labels. -/
theorem redraws_circles {l : Fin n ↪ ι} {l' : Fin m ↪ ι}
    {edge : (circles l).code.Dart → (circles l).code.Dart} {f : ι → ι} {S : Set ι} :
    Redraws (circles l) (circles l') edge f S ↔ range l' = S :=
  ⟨fun h => h.1, fun h => ⟨h, Equiv.refl (Fin 0), fun _ => 0, fun c => c.elim0⟩⟩

/-- The birth of a circle beside other circles. -/
theorem isStep_birth_circles {l : Fin n ↪ ι} {l' : Fin m ↪ ι} :
    IsStep (.birth i) (circles l) (circles l') ↔
      i ∉ range l ∧ range l' = insert i (range l) := by
  rw [IsStep, IsBirth, redraws_circles, range_label_circles, circleLabels_circles]

/-- Two circles merge into one circle. -/
theorem isStep_merge_circles {l : Fin n ↪ ι} {l' : Fin m ↪ ι} :
    IsStep (.merge i j) (circles l) (circles l') ↔
      i ≠ j ∧ i ∈ range l ∧ j ∈ range l ∧ range l' = range l \ {j} := by
  classical
  constructor
  · intro h
    have h' := range_label_merge h
    rw [range_label_circles, range_label_circles] at h'
    exact ⟨h.1, (h'.1 ▸ h'.2.1).1, h'.2.2, h'.1⟩
  · rintro ⟨hij, hi, hj, h⟩
    refine ⟨hij, by rwa [range_label_circles], by rwa [range_label_circles],
      Or.inr ⟨j, hj, Or.inr rfl, redraws_circles.2 ?_⟩⟩
    rw [h, circleLabels_circles]
    ext x
    constructor
    · exact fun hx => ⟨x, hx, Function.update_of_ne hx.2 _ _⟩
    · rintro ⟨y, hy, rfl⟩
      rwa [Function.update_of_ne hy.2]

/-- A torus: a circle is born and splits, and its two parts merge again and die. -/
theorem isStep_torus (hij : i ≠ j) : ∃ X Y Z : Labelled ι, IsStep (.birth i) X Y ∧
    IsStep (.split i j) Y Z ∧ IsStep (.merge i j) Z Y ∧ IsStep (.death i) Y X := by
  have h₀ : range (![] : Fin 0 → ι) = ∅ := range_eq_empty _
  have h₁ : range ![i] = {i} := by simp
  have h₂ : range ![i, j] = {i, j} := by simp [pair_comm]
  have h : Function.Injective ![i, j] := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [hij, hij.symm]
  have birth : i ∉ range (![] : Fin 0 → ι) ∧ range ![i] = insert i (range (![] : Fin 0 → ι)) := by
    simp [h₀]
  have merge : i ≠ j ∧ i ∈ range ![i, j] ∧ j ∈ range ![i, j] ∧ range ![i] = range ![i, j] \ {j} := by
    refine ⟨hij, by simp [h₂], by simp [h₂], ?_⟩
    rw [h₁, h₂, pair_sdiff_right hij]
  exact ⟨circles ⟨![], fun a => a.elim0⟩, circles ⟨![i], fun _ _ _ => Subsingleton.elim _ _⟩,
    circles ⟨![i, j], h⟩, isStep_birth_circles.2 birth, isStep_merge_circles.2 merge,
    isStep_merge_circles.2 merge, isStep_birth_circles.2 birth⟩

end Published.LinkMovie.LabelledStepSanity

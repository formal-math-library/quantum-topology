import Canon.Diagram.Presents
import Canon.Diagram.Reidemeister
import Canon.Lemmas.Diagram.MoveLink
import Canon.Lemmas.Diagram.MoveWrithe
import Canon.Lemmas.Diagram.PresentsMoves
import Canon.Lemmas.Diagram.WitnessMoves
import Canon.Lemmas.Links2.PlaneCurl.Kinds
import Canon.Published2.PlaneCurl

/-!
# Tests for curls in plane diagrams

* A curl adds one crossing, changes the writhe by its sign, and leaves the rest of the diagram.
* Two diagrams differ by a first Reidemeister move exactly if one of them is the other with a curl.
* The circle with one curl is the round circle with a curl added, and the round circle is no diagram
  with a curl added.
* A curl that is added to a certain circle with one curl turns clockwise, so that the kinds are
  different.
-/

namespace Published2.PlaneCurl.Sanity

open Diagram PlaneDiagram
open scoped Manifold

variable {n : ℕ} {D D' : PlaneDiagram n}

/-! ### Curls -/

/-- The diagrams agree outside the arc of the curl. -/
theorem apply_eq_of_adds {i : Fin n} {a b s t : ℝ} (h : Adds D D' i a b s t) {j : Fin n} {u : ℝ}
    (hu : ¬ InArc i a b j u) : D' j u = D j u ∧ (D'.IsOver j u ↔ D.IsOver j u) := by
  obtain ⟨c, r, h⟩ := h
  exact h.1.1 j u hu

/-- The new diagram has one crossing more than the old one, at the two parameters of the curl,
which lie inside the arc. -/
theorem crossings_eq_of_adds {i : Fin n} {a b s t : ℝ} (h : Adds D D' i a b s t) :
    a < s ∧ s < t ∧ t < b ∧ D' i s = D' i t ∧ D' i s ∉ D.crossings ∧
      D'.crossings = insert (D' i s) D.crossings := by
  obtain ⟨c, r, h⟩ := h
  exact ⟨h.mem_Ioo.1.1, h.lt, h.mem_Ioo.2.2, h.apply_eq, h.apply_notMem_crossings, h.crossings_eq⟩

/-- Two diagrams differ by a first Reidemeister move exactly if one of them is the other with a curl
added. -/
theorem isOmega1_iff : D.IsOmega1 D' ↔
    (∃ i a b s t, Adds D D' i a b s t) ∨ ∃ i a b s t, Adds D' D i a b s t := by
  have key : ∀ D D' : PlaneDiagram n, (∃ c r i a b s t, AddsKink D D' c r i a b s t) ↔
      ∃ i a b s t, Adds D D' i a b s t := fun D D' =>
    ⟨fun ⟨c, r, i, a, b, s, t, h⟩ => ⟨i, a, b, s, t, c, r, h⟩,
      fun ⟨i, a, b, s, t, c, r, h⟩ => ⟨c, r, i, a, b, s, t, h⟩⟩
  exact or_congr (key D D') (key D' D)

/-- The circle with a curl is the round circle with a curl added. -/
theorem adds_kinkDiagram (r₁ r₂ : Bool) :
    Adds (Witness.kinkDiagram false false r₁ r₂) (Witness.kinkDiagram true false r₁ r₂) 0
      (-Witness.kinkArc) Witness.kinkArc (Real.pi / 6) (5 * Real.pi / 6) :=
  ⟨Witness.kinkCentre, 197 / 100, Witness.kinkDiagram_changed true false r₁ r₂,
    Witness.kinkDiagram_doublePoints_false_false r₁ r₂,
    Witness.kinkDiagram_doublePoints_true_false r₁ r₂⟩

/-- A diagram without crossings, such as the round circle, is no diagram with a curl added. -/
theorem not_adds_of_crossings (h : D'.crossings = ∅) (i : Fin n) (a b s t : ℝ) :
    ¬ Adds D D' i a b s t := fun hD => by
  have := (crossings_eq_of_adds hD).2.2.2.2.2
  rw [h] at this
  exact (Set.insert_nonempty _ _).ne_empty this.symm

/-- The two diagrams are diagrams of the same links. -/
theorem isDiagramOf_iff_of_adds {i : Fin n} {a b s t : ℝ} (h : Adds D D' i a b s t)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    D.IsDiagramOf L ↔ D'.IsDiagramOf L := by
  obtain ⟨c, r, h⟩ := h
  exact h.isDiagramOf_iff L

/-! ### The kinds of curls -/

/-- A curl is of some kind. -/
theorem exists_addsOfKind {i : Fin n} {a b s t : ℝ} (h : Adds D D' i a b s t) :
    ∃ ccw positive, AddsOfKind ccw positive D D' := by
  classical
  exact ⟨decide (planeDet (deriv (D' i) s) (deriv (D' i) t) < 0),
    decide (D'.localWrithe (D' i s) = 1), i, a, b, s, t, h, decide_eq_true_iff, decide_eq_true_iff⟩

/-- A positive curl raises the writhe by one, and a negative curl lowers it by one. -/
theorem writhe_eq_of_addsOfKind {ccw positive : Bool} (h : AddsOfKind ccw positive D D') :
    D'.writhe = D.writhe + if positive then 1 else -1 := by
  obtain ⟨i, a, b, s, t, ⟨c, r, h⟩, -, h2⟩ := h
  rw [h.writhe_eq]
  have h3 := h.localWrithe_apply
  split_ifs at h3 with h4 <;> rw [h3] at h2 ⊢ <;> cases positive <;> simp at h2 ⊢

/-- The oriented forms of the first Reidemeister move are the kinds of curls: the strand passes over
first exactly if the loop turns clockwise at a positive crossing or counterclockwise at a negative
one. -/
theorem isOrientedMove_iff {ccw positive : Bool} :
    D.IsOrientedMove (.inl (ccw, ccw != positive)) D' ↔
      AddsOfKind ccw positive D D' ∨ AddsOfKind ccw positive D' D :=
  (or_congr addsOfKind_iff_isForwardMove addsOfKind_iff_isForwardMove).symm

/-- On the codes of the diagrams a curl of a given kind is a curl of the same sign. -/
theorem addsCurl_of_addsOfKind {ccw positive : Bool} (h : AddsOfKind ccw positive D D')
    {P P' : PD} {o : P.Orientation} {o' : P'.Orientation} (hP : P.Presents o D)
    (hP' : P'.Presents o' D') : PD.AddsCurl positive P P' := by
  obtain ⟨c, r, i, a, b, s, t, h, h1, h2⟩ := addsOfKind_iff_isForwardMove.1 h
  obtain ⟨d, h3, h4, h5, h6⟩ := h.addsOrientedCurl hP hP' h1 h2
  refine ⟨d, h3, ?_, h6.erases⟩
  rw [h4] at h5
  cases ccw
  · have h7 : P'.isOver (P'.rot d) = !P'.isOver d := P'.isOver_rot d.1 d.2
    rw [if_neg Bool.false_ne_true, Bool.false_bne] at h5
    rw [← h5]
    exact (h7 ▸ Bool.not_not _).symm
  · rw [if_pos rfl] at h5
    rw [h5, Bool.true_bne]

/-! ### An example -/

/-- To a certain circle with one positive or negative curl one can add a curl only of one kind to
get a certain circle with two curls: the loop turns clockwise, and the sign is that of the crossing.
-/
theorem addsOfKind_lobeDiagram_iff (r₁ r₂ ccw positive : Bool) :
    AddsOfKind ccw positive (Witness.lobeDiagram false true r₁ r₂)
      (Witness.lobeDiagram true true r₁ r₂) ↔ ccw = false ∧ positive = r₁ := by
  constructor
  · rintro ⟨i, a, b, s, t, ⟨c, r, h⟩, h1, h2⟩
    obtain ⟨h3, h4⟩ := kind_of_addsKink_lobeDiagram h
    rw [localWrithe_eq_one_iff h, h4] at h2
    have h5 := not_lt.2 h3.le
    exact ⟨by simpa [h5] using h1, by simpa [h5] using h2⟩
  · rintro ⟨rfl, rfl⟩
    have h := Witness.addsKink_lobeDiagram true positive r₂
    obtain ⟨h3, h4⟩ := kind_of_addsKink_lobeDiagram h
    have h5 := not_lt.2 h3.le
    refine ⟨_, _, _, _, _, ⟨_, _, h⟩, by simp [h5], ?_⟩
    rw [localWrithe_eq_one_iff h, h4]
    simp [h5]

end Published2.PlaneCurl.Sanity

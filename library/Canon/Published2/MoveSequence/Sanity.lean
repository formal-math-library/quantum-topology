import Canon.Lemmas.Diagram.MoveCrossings
import Canon.Lemmas.Diagram.PlaneMoveRelations
import Canon.Lemmas.Diagram.WitnessMoves
import Canon.Published2.MoveSequence

/-!
# Tests for sequences of Reidemeister moves

* Without moves only isotopic diagrams are joined; a longer sequence begins with one move.
* Sequences can be read backwards and put together.
* Two diagrams are joined by some number of moves exactly if they are Reidemeister equivalent.
* A move changes the number of crossings by at most two, so that `m` moves cannot remove more than
  `2 m` crossings.
* A circle with a curl becomes a round circle by one move, through diagrams with at most one
  crossing, but not by none, and not through diagrams without crossings. -/

namespace Published2.MoveSequence.Sanity

open Diagram PlaneDiagram

variable {n : ℕ} {D D' D'' : PlaneDiagram n} {B m m' : ℕ}

/-! ### Sequences -/

/-- Without moves the diagrams are the same up to isotopy. -/
theorem joinedBelow_zero :
    JoinedBelow B 0 D D' ↔ D.PlaneIsotopic D' ∧ D.crossingNumber ≤ B := by
  constructor
  · rintro ⟨s, hs, rfl, h, hB⟩
    have h0 : s.last = s.head := by
      have : Fin.last s.length = 0 := Fin.ext (by simpa using hs)
      rw [RelSeries.last, this, RelSeries.head]
    exact ⟨h0 ▸ h, hB _ s.head_mem⟩
  · rintro ⟨h, hB⟩
    refine ⟨.singleton _ D, le_rfl, rfl, h, ?_⟩
    rintro E ⟨i, rfl⟩
    exact hB

/-- A sequence of at most `m + 1` moves has at most `m` moves, or it begins with a move and goes on
with at most `m` moves. -/
theorem joinedBelow_succ : JoinedBelow B (m + 1) D D' ↔ JoinedBelow B m D D' ∨
    D.crossingNumber ≤ B ∧ ∃ E : PlaneDiagram n, D.ReidemeisterStep E ∧ JoinedBelow B m E D' := by
  constructor
  · rintro ⟨s, hs, rfl, h, hB⟩
    by_cases h0 : s.length = 0
    · exact Or.inl ⟨s, by omega, rfl, h, hB⟩
    · refine Or.inr ⟨hB _ s.head_mem, (s.tail h0).head, s.3 ⟨0, Nat.pos_of_ne_zero h0⟩, s.tail h0,
        ?_, rfl, ?_, ?_⟩
      · rw [RelSeries.tail_length]
        omega
      · rwa [RelSeries.last_tail]
      · rintro E ⟨i, rfl⟩
        exact hB _ ⟨_, rfl⟩
  · rintro (⟨s, hs, rfl, h, hB⟩ | ⟨hD, E, hE, s, hs, rfl, h, hB⟩)
    · exact ⟨s, by omega, rfl, h, hB⟩
    · refine ⟨s.cons D hE, ?_, rfl, ?_, ?_⟩
      · rw [RelSeries.cons_length]
        omega
      · rwa [RelSeries.last_cons]
      · intro F hF
        rw [← RelSeries.mem_toList, RelSeries.toList_cons, List.mem_cons] at hF
        obtain rfl | hF := hF
        · exact hD
        · exact hB F (RelSeries.mem_toList.1 hF)

/-- The bound on the crossings is no restriction if it may depend on the sequence. -/
theorem joinedWithin_iff_exists : JoinedWithin m D D' ↔ ∃ B, JoinedBelow B m D D' := by
  constructor
  · rintro ⟨s, hs, h1, h2⟩
    refine ⟨Finset.univ.sup fun i => (s i).crossingNumber, s, hs, h1, h2, ?_⟩
    rintro E ⟨i, rfl⟩
    exact Finset.le_sup (f := fun i => (s i).crossingNumber) (Finset.mem_univ i)
  · rintro ⟨B, s, hs, h1, h2, -⟩
    exact ⟨s, hs, h1, h2⟩

/-- More moves and more crossings may be allowed. -/
theorem joinedBelow_mono {B' : ℕ} (hB : B ≤ B') (hm : m ≤ m') (h : JoinedBelow B m D D') :
    JoinedBelow B' m' D D' := by
  obtain ⟨s, h1, h2, h3, h4⟩ := h
  exact ⟨s, h1.trans hm, h2, h3, fun E hE => (h4 E hE).trans hB⟩

/-- An isotopy before the sequence does not count. -/
private theorem joinedBelow_of_planeIsotopic (h : D.PlaneIsotopic D')
    (h' : JoinedBelow B m D' D'') : JoinedBelow B m D D'' := by
  induction m with
  | zero =>
    rw [joinedBelow_zero] at h' ⊢
    exact ⟨h.trans h'.1, h.crossingNumber_eq ▸ h'.2⟩
  | succ m ih =>
    rw [joinedBelow_succ] at h' ⊢
    refine h'.imp ih fun ⟨h1, E, ⟨E', E'', h2, h3, h4⟩, h5⟩ =>
      ⟨h.crossingNumber_eq ▸ h1, E, ⟨E', E'', h.trans h2, h3, h4⟩, h5⟩

/-- Sequences can be put together. -/
theorem joinedBelow_trans (h : JoinedBelow B m D D') (h' : JoinedBelow B m' D' D'') :
    JoinedBelow B (m + m') D D'' := by
  induction m generalizing D with
  | zero =>
    rw [zero_add]
    exact joinedBelow_of_planeIsotopic (joinedBelow_zero.1 h).1 h'
  | succ m ih =>
    rw [Nat.add_right_comm]
    rw [joinedBelow_succ] at h ⊢
    exact h.imp ih fun ⟨h1, E, h2, h3⟩ => ⟨h1, E, h2, ih h3⟩

/-- Sequences can be read backwards. -/
theorem joinedBelow_symm (h : JoinedBelow B m D D') : JoinedBelow B m D' D := by
  induction m generalizing D with
  | zero =>
    rw [joinedBelow_zero] at h ⊢
    exact ⟨h.1.symm, h.1.crossingNumber_eq ▸ h.2⟩
  | succ m ih =>
    obtain h | ⟨h1, E, ⟨E', E'', h2, h3, h4⟩, h5⟩ := joinedBelow_succ.1 h
    · exact joinedBelow_succ.2 (Or.inl (ih h))
    · have h6 : E.crossingNumber ≤ B := by
        obtain ⟨s, -, rfl, -, hB⟩ := h5
        exact hB _ s.head_mem
      exact joinedBelow_trans (ih h5) (joinedBelow_succ.2 (Or.inr ⟨h6, D,
        ⟨E'', E', h4.symm, h3.reverse, h2.symm⟩, joinedBelow_zero.2 ⟨.refl D, h1⟩⟩))

/-- Two diagrams are joined by some number of moves exactly if they are Reidemeister equivalent. -/
theorem exists_joinedWithin_iff : (∃ m, JoinedWithin m D D') ↔ D.ReidemeisterEquivalent D' := by
  simp only [joinedWithin_iff_exists]
  constructor
  · rintro ⟨m, B, h⟩
    rw [reidemeisterEquivalent_iff_reflTransGen]
    induction m generalizing D with
    | zero => exact .single (Or.inl (joinedBelow_zero.1 h).1)
    | succ m ih =>
      obtain h | ⟨-, E, ⟨E', E'', h2, h3, h4⟩, h5⟩ := joinedBelow_succ.1 h
      · exact ih h
      · exact .head (Or.inl h2) (.head (Or.inr h3) (.head (Or.inl h4) (ih h5)))
  · intro h
    rw [reidemeisterEquivalent_iff_reflTransGen] at h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, _, joinedBelow_zero.2 ⟨.refl D', le_rfl⟩⟩
    | @head D E h _ ih =>
      obtain ⟨m, B, h'⟩ := ih
      obtain h | h := h
      · exact ⟨m, B, joinedBelow_of_planeIsotopic h h'⟩
      · exact ⟨m + 1, max B D.crossingNumber, joinedBelow_succ.2 (Or.inr ⟨le_max_right _ _, E,
          ⟨D, E, .refl D, h, .refl E⟩, joinedBelow_mono (le_max_left _ _) le_rfl h'⟩)⟩

private theorem crossingNumber_le_of_isReidemeisterMove (h : D.IsReidemeisterMove D') :
    D.crossingNumber ≤ D'.crossingNumber + 2 := by
  rcases h with (⟨_, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, h⟩) |
    (⟨_, _, _, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h⟩) |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ <;>
  · have := h.crossingNumber_eq
    omega

/-- At most `m` moves remove at most `2 m` crossings. -/
theorem crossingNumber_le_of_joinedWithin (h : JoinedWithin m D D') :
    D.crossingNumber ≤ D'.crossingNumber + 2 * m := by
  obtain ⟨B, h⟩ := joinedWithin_iff_exists.1 h
  induction m generalizing D with
  | zero => exact (joinedBelow_zero.1 h).1.crossingNumber_eq.ge
  | succ m ih =>
    obtain h | ⟨-, E, ⟨E', E'', h2, h3, h4⟩, h5⟩ := joinedBelow_succ.1 h
    · have := ih (joinedWithin_iff_exists.2 ⟨B, h⟩) h
      omega
    · have h6 := ih (joinedWithin_iff_exists.2 ⟨B, h5⟩) h5
      have h7 := h2.crossingNumber_eq
      have h8 := h4.crossingNumber_eq
      have h9 := crossingNumber_le_of_isReidemeisterMove h3
      omega

/-! ### A circle with a curl -/

/-- One move removes the curl of a circle. -/
theorem joinedBelow_kinkDiagram (r₁ r₂ : Bool) : JoinedBelow 1 1
    (Witness.kinkDiagram true false r₁ r₂) (Witness.kinkDiagram false false r₁ r₂) := by
  refine joinedBelow_succ.2 (Or.inr ⟨(Witness.crossingNumber_kinkDiagram_true_false r₁ r₂).le, _,
    ⟨_, _, .refl _, Or.inl (Or.inr ⟨Witness.kinkCentre, 197 / 100, 0, _, _, _, _,
      Witness.kinkDiagram_changed true false r₁ r₂,
      Witness.kinkDiagram_doublePoints_false_false r₁ r₂,
      Witness.kinkDiagram_doublePoints_true_false r₁ r₂⟩), .refl _⟩,
    joinedBelow_zero.2 ⟨.refl _, ?_⟩⟩)
  rw [Witness.crossingNumber_kinkDiagram_false_false]
  exact zero_le_one

/-- The curl stays if no move is made, and it is not removed through diagrams without crossings. -/
theorem not_joinedBelow_kinkDiagram (r₁ r₂ : Bool) :
    (¬ JoinedWithin 0 (Witness.kinkDiagram true false r₁ r₂)
      (Witness.kinkDiagram false false r₁ r₂)) ∧
    ∀ m, ¬ JoinedBelow 0 m (Witness.kinkDiagram true false r₁ r₂)
      (Witness.kinkDiagram false false r₁ r₂) := by
  constructor
  · intro h
    have h1 := crossingNumber_le_of_joinedWithin h
    rw [Witness.crossingNumber_kinkDiagram_true_false,
      Witness.crossingNumber_kinkDiagram_false_false] at h1
    omega
  · rintro m ⟨s, -, h1, -, hB⟩
    have h2 := hB _ s.head_mem
    rw [h1, Witness.crossingNumber_kinkDiagram_true_false] at h2
    omega

end Published2.MoveSequence.Sanity

import Canon.Published2.NoncrossingChords
import Canon.Published2.ChordDiagram.IntersectionGraph
import Canon.Combinatorics.NoncrossingPartition
import Mathlib.Tactic

/-!
# Tests for noncrossing families of chords
-/

namespace Published2.NoncrossingChordsSanity

open NoncrossingChords

variable {ι : Type*} {n : ℕ}

/-! ### Chords over a row of points -/

/-- For points in a row, a family of chords is noncrossing exactly when no chord begins strictly
inside another one and ends strictly outside. -/
theorem isNoncrossing_iff_of_lt (f g : ι → Fin n) (h : ∀ i, f i < g i) :
    IsNoncrossing (fun i => s(f i, g i)) ↔ ∀ i j, f i < f j → f j < g i → g j ≤ g i := by
  refine ⟨fun H i j h1 h2 => not_lt.1 fun h3 => H i j _ _ _ _ rfl rfl (Or.inl ⟨h1, h2⟩)
    (Or.inr (Or.inr ⟨h i, h3⟩)), fun H i j a b x y h1 h2 h3 h4 => ?_⟩
  have hi := h i
  have hj := h j
  have H1 := H i j
  have H2 := H j i
  rw [Fin.sbtw_iff] at h3 h4
  rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- The two diagonals of a square cross. -/
theorem not_isNoncrossing_diagonals : ¬ IsNoncrossing ![s((0 : Fin 4), 2), s(1, 3)] := fun h =>
  h 0 1 0 2 1 3 rfl rfl (Or.inl (by decide)) (Or.inr (Or.inr (by decide)))

/-- Two opposite sides of a square do not cross, whichever pair of opposite sides is taken. -/
theorem isNoncrossing_opposite_sides :
    IsNoncrossing ![s((0 : Fin 4), 1), s(2, 3)] ∧ IsNoncrossing ![s((0 : Fin 4), 3), s(1, 2)] := by
  have h1 := (isNoncrossing_iff_of_lt ![(0 : Fin 4), 2] ![1, 3] (by decide)).2 (by decide)
  have h2 := (isNoncrossing_iff_of_lt ![(0 : Fin 4), 1] ![3, 2] (by decide)).2 (by decide)
  constructor
  · convert h1 using 2 with i
    fin_cases i <;> rfl
  · convert h2 using 2 with i
    fin_cases i <;> rfl

/-! ### Chords with a common end -/

/-- The chords from one point of a circle to all the others are noncrossing, such as the diagonals
of a polygon from one corner. -/
theorem isNoncrossing_fan {α : Type*} [CircularOrder α] (p : α) :
    IsNoncrossing (fun x : α => s(p, x)) := by
  intro i j a b x y h1 h2 h3 h4
  rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [sbtw_irrefl_left h3, sbtw_irrefl_right h4, sbtw_irrefl_right h3, sbtw_irrefl_left h4]

/-! ### Noncrossing partitions and chord diagrams -/

/-- **Kreweras.**  The blocks of a partition of the corners of a polygon have at most two elements,
and those with two elements are the chords of a family.  Then the partition is noncrossing exactly
when the family is. -/
theorem setoid_isNoncrossing_iff (r : Setoid (Fin n)) (c : ι → Sym2 (Fin n))
    (hr : ∀ x y z, r x y → r y z → x = y ∨ y = z ∨ x = z)
    (hc : ∀ x y, r x y ↔ x = y ∨ ∃ i, c i = s(x, y)) : r.IsNoncrossing ↔ IsNoncrossing c := by
  constructor
  · intro H i j a b x y h1 h2 h3 h4
    have h5 : r a b := (hc a b).2 (Or.inr ⟨i, h1⟩)
    have h6 : r x y := (hc x y).2 (Or.inr ⟨j, h2⟩)
    have h7 : r a x := by
      rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;> try omega
      · exact r.symm ((r.trans h6 (H y a x b h4.1 h3.1 h3.2 (r.symm h6) h5)))
      · exact H a x b y h3.1 h3.2 h4.2 h5 h6
      · exact r.symm (r.trans (H x b y a h3.1 h4.1 h4.2 h6 (r.symm h5)) (r.symm h5))
      · exact r.trans h5 (r.trans (H b y a x h4.1 h4.2 h3.2 (r.symm h5) (r.symm h6)) (r.symm h6))
    rcases hr b a x (r.symm h5) h7 with rfl | rfl | rfl
    exacts [sbtw_irrefl_left_right h3, sbtw_irrefl_left h3, sbtw_irrefl_right h3]
  · intro H a x b y h1 h2 h3 hab hxy
    obtain ⟨i, hi⟩ := ((hc a b).1 hab).resolve_left (h1.trans h2).ne
    obtain ⟨j, hj⟩ := ((hc x y).1 hxy).resolve_left (h2.trans h3).ne
    exact absurd (Or.inr (Or.inr ⟨h1.trans h2, h3⟩)) (H i j a b x y hi hj (Or.inl ⟨h1, h2⟩))

/-- The chords of a chord diagram are a noncrossing family exactly when the intersection graph of
the diagram has no edges. -/
theorem isNoncrossing_chords_iff (σ : CircularChordDiagram.Pairing n) :
    IsNoncrossing (fun c : IntersectionGraph.Chord σ => c.1) ↔
      IntersectionGraph.intersectionGraph σ = ⊥ := by
  rw [SimpleGraph.eq_bot_iff_forall_not_adj]
  refine forall₂_congr fun p q => ?_
  change _ ↔ ¬ p.Intersect q
  rw [IntersectionGraph.Chord.intersect_iff_crosses]
  exact ⟨fun H ⟨a, b, x, y, h1, h2, h3, h4⟩ => H a b x y h1 h2 h3 h4,
    fun H a b x y h1 h2 h3 h4 => H ⟨a, b, x, y, h1, h2, h3, h4⟩⟩

end Published2.NoncrossingChordsSanity

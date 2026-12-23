import Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra


noncomputable section

namespace ChordDiagramBialgebraFurtherChecks4

open LinearChordDiagram

theorem min_mem_chords (D : LinearChordDiagram) {i : ℕ} (hi : i < 2 * D.degree) :
    min i (D.pair i) ∈ D.chords := by
  have h2 := (D.pair_eq_self i).not.2 (by omega)
  have h3 : D.pair i < 2 * D.degree := by
    by_contra h
    exact absurd ((D.pair_eq_self i).1 (((D.pair_eq_self _).2 (not_lt.1 h)).symm.trans
      (D.pair_pair i))) (not_le.2 hi)
  have h4 := D.pair_pair i
  simp only [chords, Finset.mem_filter, Finset.mem_range]
  rcases lt_or_gt_of_ne h2 with h5 | h5
  · rw [min_eq_right h5.le, h4]; exact ⟨h3, h5⟩
  · rw [min_eq_left h5.le]; exact ⟨hi, h5⟩

theorem restrict_congr (D : LinearChordDiagram) {J K : Finset ℕ}
    (h : ∀ i, D.IsKept J i ↔ D.IsKept K i) : D.restrict J = D.restrict K := by
  have e : D.IsKept J = D.IsKept K := funext fun i => propext (h i)
  have c : ∀ n, Nat.count (D.IsKept J) n = Nat.count (D.IsKept K) n := fun n => by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    exact congrArg Finset.card (Finset.filter_congr fun i _ => h i)
  ext k
  · show ((Finset.range (2 * D.degree)).filter fun i => D.IsKept J i ∧ i < D.pair i).card =
      ((Finset.range (2 * D.degree)).filter fun i => D.IsKept K i ∧ i < D.pair i).card
    exact congrArg Finset.card (Finset.filter_congr fun i _ => and_congr_left' (h i))
  · show (if k < Nat.count (D.IsKept J) (2 * D.degree) then
        Nat.count (D.IsKept J) (D.pair (Nat.nth (D.IsKept J) k)) else k) =
      (if k < Nat.count (D.IsKept K) (2 * D.degree) then
        Nat.count (D.IsKept K) (D.pair (Nat.nth (D.IsKept K) k)) else k)
    rw [c, c, e]

theorem restrict_inter_chords (D : LinearChordDiagram) (J : Finset ℕ) :
    restrict D J = restrict D (J ∩ D.chords) :=
  restrict_congr D fun _ =>
    ⟨fun hi => ⟨hi.1, Finset.mem_inter.2 ⟨hi.2, min_mem_chords D hi.1⟩⟩,
      fun hi => ⟨hi.1, (Finset.mem_inter.1 hi.2).1⟩⟩

end ChordDiagramBialgebraFurtherChecks4

import Canon.Published3.Combinatorics.KrewerasComplement
import Canon.Combinatorics.NoncrossingPartition
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the Kreweras complement

An example on eight points, the two extreme partitions, and the property that characterises the
complement: it is the largest partition of the gaps that does not cross the given partition. It is
always noncrossing and reverses the order.
-/

namespace Published3.KrewerasComplement.Sanity

variable {n : ℕ}

/-- Example. Eight points with the blocks `{0, 1, 6}`, `{2}`, `{3, 5}`, `{4}`, `{7}`: the complement
has the blocks `{0}`, `{1, 2, 5}`, `{3, 4}`, `{6, 7}`. -/
theorem eight_points :
    krewerasComplement (Setoid.ker (![0, 0, 1, 2, 3, 2, 0, 4] : Fin 8 → ℕ)) =
      Setoid.ker (![0, 1, 1, 2, 2, 1, 3, 3] : Fin 8 → ℕ) := by
  have h : ∀ g h : Fin 8, (∀ x y : Fin 8,
      (![0, 0, 1, 2, 3, 2, 0, 4] : Fin 8 → ℕ) x = (![0, 0, 1, 2, 3, 2, 0, 4] : Fin 8 → ℕ) y →
        ((x ≤ g ↔ x ≤ h) ↔ (y ≤ g ↔ y ≤ h))) ↔
      (![0, 1, 1, 2, 2, 1, 3, 3] : Fin 8 → ℕ) g = (![0, 1, 1, 2, 2, 1, 3, 3] : Fin 8 → ℕ) h := by
    decide +kernel
  exact Setoid.ext h

/-- Property. The complement is the largest partition `s` of the gaps that does not cross `r`:
points `x`, `y` in one block of `r` and gaps `g`, `h` in one block of `s` never alternate around the
circle. -/
theorem le_iff (r s : Setoid (Fin n)) :
    s ≤ krewerasComplement r ↔ ∀ x y g h : Fin n, r x y → s g h →
      ¬ (x ≤ g ∧ g < y ∧ y ≤ h) ∧ ¬ (g < x ∧ x ≤ h ∧ h < y) := by
  constructor
  · intro H x y g h hxy hgh
    have := H hgh x y hxy
    simp only [Fin.le_def, Fin.lt_def] at *
    omega
  · intro H g h hgh x y hxy
    have h1 := H x y g h hxy hgh
    have h2 := H y x g h (r.symm hxy) hgh
    have h3 := H x y h g hxy (s.symm hgh)
    have h4 := H y x h g (r.symm hxy) (s.symm hgh)
    simp only [Fin.le_def, Fin.lt_def] at *
    omega

/-- Property. The complement is noncrossing. -/
theorem isNoncrossing (r : Setoid (Fin n)) : (krewerasComplement r).IsNoncrossing := by
  intro a b c d hab hbc hcd hac hbd x y hxy
  have h1 := hac x y hxy
  have h2 := hbd x y hxy
  simp only [Fin.le_def, Fin.lt_def] at *
  omega

/-- Property. A coarser partition has a finer complement. -/
theorem antitone : Antitone (krewerasComplement (n := n)) :=
  fun _ _ hrs _ _ h x y hxy => h x y (hrs hxy)

/-- Degenerate case. The partition into points and the partition with one block are complements of
each other. -/
theorem bot_top : krewerasComplement (⊥ : Setoid (Fin n)) = ⊤ ∧
    krewerasComplement (⊤ : Setoid (Fin n)) = ⊥ := by
  refine ⟨Setoid.ext fun g h => iff_of_true (by rintro x _ rfl; rfl) trivial,
    Setoid.ext fun g h => ⟨fun H => ?_, by rintro rfl; exact Setoid.refl' _ _⟩⟩
  have := H g h trivial
  simp only [le_refl, true_iff, iff_true] at this
  exact (le_total g h).elim (fun h' => h'.antisymm (this.1 h')) fun h' => (this.2 h').antisymm h'

end Published3.KrewerasComplement.Sanity

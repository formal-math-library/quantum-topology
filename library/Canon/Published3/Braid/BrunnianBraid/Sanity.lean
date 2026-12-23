/-
Tests for the standard Brunnian braids.
-/
import Canon.Knot.GoussarovMove.Sanity
import Canon.Published3.Braid.BrunnianBraid

/-!
# Tests for `brunnianBraid`

The braids on two and three strands, the word of the library's move of Goussarov and Habiro, and the
Brunnian property: without any one of its strands the braid is trivial.
-/

namespace Published3

open Braid Knot.IsGoussarovMove Knot.GoussarovMoveSanity

open scoped commutatorElement

/-- On two strands the braid is the full twist `σ₀²`. -/
theorem brunnianBraid_zero : brunnianBraid 0 = BraidGroup.σ (0 : Fin (2 - 1)) ^ 2 :=
  PureBraidGroup.A_adjacent (n := 2) 0

/-- The braid is the braid of the word that the library uses for the tangle `B_n`. -/
theorem brunnianBraid_eq_mk (n : ℕ) :
    brunnianBraid n = BraidGroup.mk (n + 2) (FreeGroup.mk (brunnianWord n)) := by
  induction n with
  | zero => rw [mk_brunnianWord_zero]; exact brunnianBraid_zero
  | succ n ih =>
    rw [mk_brunnianWord_succ, brunnianBraid, ih]
    exact congrArg _ (PureBraidGroup.A_adjacent (n := n + 3) ⟨n + 1, by omega⟩)

/-- On three strands the braid is `(σ₀ σ₁⁻¹)³`, the braid of the Borromean rings, and not
trivial. -/
theorem brunnianBraid_one :
    brunnianBraid 1 = (BraidGroup.σ (0 : Fin (3 - 1)) * (BraidGroup.σ (1 : Fin (3 - 1)))⁻¹) ^ 3 ∧
      brunnianBraid 1 ≠ 1 := by
  rw [brunnianBraid_eq_mk]
  exact ⟨mk_brunnianWord_one_eq_pow, mk_brunnianWord_one_ne_one⟩

/-- The strands end where they start. -/
theorem brunnianBraid_mem (n : ℕ) : brunnianBraid n ∈ PureBraidGroup (n + 2) := by
  rw [brunnianBraid_eq_mk]
  exact mk_brunnianWord_mem n

/-- The Brunnian property: some word of the braid becomes a word of the trivial braid on `n + 1`
strands when any one of the strands `0, …, n + 1` is deleted. -/
theorem exists_deleteStrand_eq_one (n : ℕ) :
    ∃ w, BraidGroup.mk (n + 2) (FreeGroup.mk w) = brunnianBraid n ∧ ∀ p ≤ n + 1,
      FreeGroup.lift (Combing.gen (n + 1)) (FreeGroup.mk (deleteStrand p (natWord w))) = 1 :=
  ⟨brunnianWord n, (brunnianBraid_eq_mk n).symm, fun p hp =>
    (lift_gen_deleteStrand_brunnianWord n p hp).2⟩

end Published3

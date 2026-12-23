import Canon.Topology.Knot.ColoredJones.QuantumTrace
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

namespace QuantumSlTwo.QuantumTraceSanity

open GeometricBraid

/-- The braid `σ₁³` on two strands closes to a knot (the trefoil). -/
theorem sameCycle_sigma_one_cubed (j : Fin 2) :
    Equiv.Perm.SameCycle
      (ofWord (n := 2) [((0 : Fin 1), true), ((0 : Fin 1), true), ((0 : Fin 1), true)]).perm 0 j := by
  have hp : (ofWord (n := 2) [((0 : Fin 1), true), ((0 : Fin 1), true),
      ((0 : Fin 1), true)]).perm = Equiv.swap 0 1 := by
    ext x; fin_cases x <;> rfl
  rw [hp]
  fin_cases j
  · exact Equiv.Perm.SameCycle.refl _ _
  · exact ⟨1, by simp⟩

/-- The trivial one-strand braid closes to a knot. -/
theorem sameCycle_nil_one (j : Fin 1) : Equiv.Perm.SameCycle (ofWord (n := 1) []).perm 0 j :=
  Subsingleton.elim 0 j ▸ Equiv.Perm.SameCycle.refl _ _

/-- Non-instance: the trivial two-strand braid closes to a two-component unlink, not a knot, so
the hypothesis of `LongKnotColoring` fails for it. -/
theorem not_sameCycle_nil_two : ¬ ∀ j, Equiv.Perm.SameCycle (ofWord (n := 2) []).perm 0 j := by
  intro h
  have h1 := h 1
  rw [show (ofWord (n := 2) []).perm = 1 from rfl, Equiv.Perm.sameCycle_one] at h1
  exact absurd h1 (by decide)

/-- Degenerate: the long unknot of the empty one-strand word has no crossings, so exactly one
(empty) coloring.
Catalogue: qt-con-coloring-of-the-long-knot-k-by-angle-variables-sanity-1. -/
theorem longKnotColoring_nil_subsingleton :
    Subsingleton (LongKnotColoring (n := 0) [] sameCycle_nil_one) := by
  show Subsingleton (Fin 0 → ℕ)
  infer_instance

/-- Test (Figure 1): the long trefoil of `σ₁³` has three crossings, so `2³ = 8` colorings with
angle variables in `{0, 1}`.
Catalogue: qt-con-coloring-of-the-long-knot-k-by-angle-variables-sanity-2. -/
theorem card_longKnotColoring_sigma_one_cubed :
    Nat.card {k : LongKnotColoring (n := 1) [((0 : Fin 1), true), ((0 : Fin 1), true),
      ((0 : Fin 1), true)] sameCycle_sigma_one_cubed // ∀ j, k j ≤ 1} = 8 := by
  show Nat.card {k : Fin 3 → ℕ // ∀ j, k j ≤ 1} = 8
  have e : {k : Fin 3 → ℕ // ∀ j, k j ≤ 1} ≃ (Fin 3 → Fin 2) :=
    { toFun := fun k j => ⟨k.1 j, Nat.lt_succ_of_le (k.2 j)⟩
      invFun := fun f => ⟨fun j => f j, fun j => Nat.le_of_lt_succ (f j).isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  simp

end QuantumSlTwo.QuantumTraceSanity

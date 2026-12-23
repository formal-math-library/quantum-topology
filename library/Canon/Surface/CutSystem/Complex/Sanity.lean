/-
Tests for the complex of cut systems.
-/
import Canon.Surface.CutSystem.Complex
import Canon.Surface.CutSystem.MoveGraph.Sanity

/-!
# Tests for the complex of cut systems

* Its one-skeleton is the graph of cut systems and simple moves.
* In genus one its two-cells are the closed paths of three moves; in genus two there are also
  two-cells with four and with five sides.
* The two-cells are needed: on the torus the graph alone is not simply connected, and a two-cell
  makes three moves that close up a trivial loop.
-/

namespace FurtherNotions.CutSystemSanity

open Surface Surface.CutSystemSanity SimpleGraph

variable {X : Type*} [TopologicalSpace X] {g : ℕ}

/-- Value. The one-skeleton is the graph of cut systems, whose edges are the simple moves. -/
theorem complex_toSimpleGraph : (CutSystem.complex X g).toSimpleGraph =
    Surface.CutSystem.moveGraph X g ∧
      ∀ s t, (CutSystem.complex X g).Adj s t ↔ s.IsSimpleMove t :=
  ⟨rfl, fun _ _ => Iff.rfl⟩

/-- Value. In genus one the two-cells are attached along all closed paths of three moves. -/
theorem complex_cells_genus_one (s : Surface.CutSystem X 1) :
    (CutSystem.complex X 1).cells s = {p | p.length = 3} :=
  cells_genus_one s

/-- Example. In genus two there are two-cells with four sides and two-cells with five. -/
theorem exists_mem_complex_cells_genus_two (n : ℕ) (hn : n = 4 ∨ n = 5) :
    ∃ (s : Surface.CutSystem (standard 2) 2) (p : (CutSystem.complex (standard 2) 2).Walk s s),
      p ∈ (CutSystem.complex (standard 2) 2).cells s ∧ p.length = n := by
  rcases hn with rfl | rfl
  · obtain ⟨p, hp, h⟩ := genusTwo_square_mem_cells
    exact ⟨_, p, h, Nat.succ_injective (p.length_support.symm.trans (congrArg List.length hp))⟩
  · obtain ⟨p, hp, h⟩ := genusTwo_pentagon_mem_cells
    exact ⟨_, p, h, Nat.succ_injective (p.length_support.symm.trans (congrArg List.length hp))⟩

/-- Without two-cells, homotopic paths have lengths of the same parity. -/
theorem length_mod_two_eq {V : Type*} {G : SimpleGraph V} {u v : V} {p q : G.Walk u v}
    (h : WalkHomotopic (fun _ => ∅) p q) : p.length % 2 = q.length % 2 := by
  induction h with
  | refl _ => rfl
  | symm _ h => exact h.symm
  | trans _ _ h h' => exact h.trans h'
  | backtrack p h q => simp only [Walk.length_append, Walk.length_cons]; omega
  | cell p hc q => exact hc.elim

/-- Non-example. On the torus three moves close up to a loop that is trivial in the complex, but not
in the graph alone. -/
theorem torus_exists_walkHomotopic_nil :
    ∃ (s : Surface.CutSystem (Circle × Circle) 1)
      (p : (CutSystem.complex (Circle × Circle) 1).Walk s s),
      WalkHomotopic (CutSystem.complex (Circle × Circle) 1).cells p .nil ∧
        ¬ WalkHomotopic (fun _ => ∅) p .nil := by
  obtain ⟨p, hp, h⟩ := torus_triangle_contractible
  exact ⟨_, p, h, fun h' =>
    absurd ((congrArg (· % 2) hp).symm.trans (length_mod_two_eq h')) (by decide)⟩

end FurtherNotions.CutSystemSanity

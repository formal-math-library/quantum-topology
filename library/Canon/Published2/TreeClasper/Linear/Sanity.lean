import Canon.Lemmas.Links2.Clasper.FlatTree
import Canon.Published2.TreeClasper.Linear

/-!
# Tests for linear tree claspers

A tree clasper with three nodes in a row is linear, whatever the order in which its nodes are
numbered; a tree clasper with a node that is joined to three other nodes is not.  Tree claspers with
at most one node are linear.
-/

namespace Published2.TreeClasper.LinearSanity

open Clasper
open scoped Manifold

/-- Example. The flat tree clasper with the nodes `1`, `0`, `2` in a row is linear. -/
theorem isLinear_rowTree : IsLinear rowTree := by
  have h : ∀ i j : Fin 3, (i : ℕ) + 1 = j → ∃ e b b',
      endConstituent (rowEnds.symm (e, b)) = .inr (.inr (Equiv.swap 0 1 i)) ∧
        endConstituent (rowEnds.symm (e, b')) = .inr (.inr (Equiv.swap 0 1 j)) := by decide
  exact ⟨(Equiv.swap 0 1 : Equiv.Perm (Fin 3)), fun i j hij =>
    (adjacent_rowTree_iff _ _).2 (h i j hij)⟩

/-- Non-example. The flat tree clasper with a node joined to three other nodes is not linear. -/
theorem not_isLinear_starTree : ¬ IsLinear starTree := by
  have h : ∀ s : Equiv.Perm (Fin 4), ¬ ∀ i j : Fin 4, (i : ℕ) + 1 = j → ∃ e b b',
      endConstituent (starEnds.symm (e, b)) = .inr (.inr (s i)) ∧
        endConstituent (starEnds.symm (e, b')) = .inr (.inr (s j)) := by decide
  exact fun ⟨s, hs⟩ => h s fun i j hij => (adjacent_starTree_iff _ _).1 (hs i j hij)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- Value. A tree clasper with at most one node is linear. -/
theorem isLinear_of_numNodes_le_one (T : Clasper.TreeClasper o γ) (h : T.numNodes ≤ 1) :
    IsLinear T :=
  ⟨1, fun i j hij => by
    have := j.2
    omega⟩

end Published2.TreeClasper.LinearSanity

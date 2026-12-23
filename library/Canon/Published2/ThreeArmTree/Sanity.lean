/-
Tests for the trees with three arms.
-/
import Canon.Lemmas.Graph.DynkinEigenvector
import Canon.Published2.ThreeArmTree
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Tests for the trees with three arms

The graph is connected, and it is built from three paths and one further vertex that is joined to
one end of each.  Small values are the star with three edges and the Dynkin diagram `D₅`.
-/

namespace Published2.ThreeArmTree.Sanity

open SimpleGraph

/-- The edges in terms of the numbers of the vertices. -/
theorem tree_adj {p q r : ℕ} {i j : Fin (p + q + r + 1)} : (tree p q r).Adj i j ↔
    (i.val + 1 = j.val ∧ (j.val ≤ p + q ∨ p + q + 1 ≤ i.val)) ∨ (i.val = p ∧ j.val = p + q + 1) ∨
      (j.val + 1 = i.val ∧ (i.val ≤ p + q ∨ p + q + 1 ≤ j.val)) ∨
        (j.val = p ∧ i.val = p + q + 1) := by
  have h : ∀ (P : Prop) [Decidable P], (if P then 1 else 0) ≠ 0 ↔ P := fun P _ => by
    by_cases hP : P <;> simp [hP]
  rw [tree, fromRel_adj, Subfactor.threeArmTree_adj, Subfactor.threeArmTree_adj, h, h]
  simp only [Subfactor.ArmRel, ne_eq, Fin.ext_iff]
  omega

/-- The graph is connected. -/
theorem tree_connected (p q r : ℕ) : (tree p q r).Connected :=
  PointedGraph.isConnected_threeArmTree p q r

/-- The place in the tree of the vertices of three chains and of one further vertex. -/
def place (p q r : ℕ) : Option (Fin p ⊕ Fin q ⊕ Fin r) → Fin (p + q + r + 1)
  | none => ⟨p, by omega⟩
  | some (.inl i) => ⟨p - 1 - i, by omega⟩
  | some (.inr (.inl i)) => ⟨p + 1 + i, by omega⟩
  | some (.inr (.inr i)) => ⟨p + q + 1 + i, by omega⟩

/-- Every vertex has one place. -/
theorem place_bijective (p q r : ℕ) : Function.Bijective (place p q r) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro (_ | (i | i | i)) (_ | (j | j | j)) h <;>
      simp only [place, Fin.mk.injEq] at h <;> first | rfl | (exfalso; omega) | skip
    all_goals
      have : i = j := Fin.ext (by omega)
      rw [this]
  · simp
    omega

/-- The tree is made of three chains and a further vertex. -/
theorem tree_adj_place_some (p q r : ℕ) (x y : Fin p ⊕ Fin q ⊕ Fin r) :
    (tree p q r).Adj (place p q r (some x)) (place p q r (some y)) ↔
      (pathGraph p ⊕g (pathGraph q ⊕g pathGraph r)).Adj x y := by
  rcases x with i | i | i <;> rcases y with j | j | j <;>
    first
    | (simp only [tree_adj, place, sum_adj_inl, sum_adj_inr, pathGraph_adj]
       omega)
    | (refine iff_of_false (fun h => ?_) (by simp)
       simp only [tree_adj, place] at h
       omega)

/-- The further vertex is joined to the first vertex of each chain and to no other vertex. -/
theorem tree_adj_place_none (p q r : ℕ) (x : Fin p ⊕ Fin q ⊕ Fin r) :
    (tree p q r).Adj (place p q r none) (place p q r (some x)) ↔
      x.elim (fun i => i.val = 0) (Sum.elim (fun i => i.val = 0) fun i => i.val = 0) := by
  rcases x with i | i | i <;> simp only [tree_adj, place, Sum.elim_inl, Sum.elim_inr, true_and] <;>
    omega

/-- With three arms of one vertex the tree is a star. -/
theorem tree_one (i j : Fin 4) : (tree 1 1 1).Adj i j ↔ i ≠ j ∧ (i = 1 ∨ j = 1) := by
  rw [tree_adj]
  revert i j
  decide

end Published2.ThreeArmTree.Sanity

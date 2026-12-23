import Canon.Published2.Cubical.EdgePinch
import Canon.Published3.Topology.ElementaryCube
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Tests for sets of cubes without edge pinches

* Two cubes that meet in an edge only form a pinched set, and a third cube at that edge removes the
  pinch.  Two cubes that meet in a vertex only have no edge pinch.
* A set is pinched exactly when its complement is.
* Two opposite cubes at an edge meet exactly in that edge.
-/

namespace Published2.Cubical.EdgePinchSanity

open Published3 (ElementaryCube)

/-- Two cubes that meet in an edge only form a pinched set. -/
theorem not_hasNoEdgePinch_pair : ¬ HasNoEdgePinch {0, (![1, 1, 0] : Fin 3 → ℤ)} := fun h => by
  have h' := (h 0 0 1 (by decide)).1 (by simp) (Or.inr (by decide))
  revert h'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

/-- The same for two cubes at an edge that lie on the other diagonal. -/
theorem not_hasNoEdgePinch_pair' :
    ¬ HasNoEdgePinch {(![1, 0, 0] : Fin 3 → ℤ), (![0, 1, 0] : Fin 3 → ℤ)} := fun h => by
  have h' := (h 0 0 1 (by decide)).2 (Or.inl (by decide)) (Or.inr (by decide))
  revert h'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

/-- A third cube at the edge removes the pinch. -/
theorem hasNoEdgePinch_triple :
    HasNoEdgePinch {0, (![1, 0, 0] : Fin 3 → ℤ), (![1, 1, 0] : Fin 3 → ℤ)} := by
  intro c i j hij
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl) <;> revert i j <;> decide
  · intro h
    simp only [← eq_sub_iff_add_eq] at h
    rcases h with rfl | rfl | rfl <;> revert i j <;> decide

/-- Two cubes that meet in a vertex only are not pinched along an edge. -/
theorem hasNoEdgePinch_vertex : HasNoEdgePinch {0, (![1, 1, 1] : Fin 3 → ℤ)} := by
  intro c i j hij
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl) <;> revert i j <;> decide
  · intro h
    simp only [← eq_sub_iff_add_eq] at h
    rcases h with rfl | rfl <;> revert i j <;> decide

variable {ι : Type*} [DecidableEq ι]

/-- A set of cubes is pinched along an edge exactly when its complement is. -/
theorem hasNoEdgePinch_compl (C : Set (ι → ℤ)) : HasNoEdgePinch Cᶜ ↔ HasNoEdgePinch C := by
  refine forall₄_congr fun c i j _ => ?_
  simp only [Set.mem_compl_iff]
  tauto

/-- Two opposite cubes at an edge meet exactly in that edge. -/
theorem toSet_inter {d : ℕ} (c : Fin d → ℤ) {i j : Fin d} (h : i ≠ j) :
    ElementaryCube.toSet ⟨c, .univ⟩ ∩
        ElementaryCube.toSet ⟨c + Pi.single i 1 + Pi.single j 1, .univ⟩ =
      ElementaryCube.toSet ⟨c + Pi.single i 1 + Pi.single j 1, {i, j}ᶜ⟩ := by
  ext x
  simp only [ElementaryCube.toSet, Set.mem_inter_iff, Set.mem_univ_pi, ← forall_and]
  refine forall_congr' fun k => ?_
  have key : (c k : ℝ) ≤ x k ∧ x k ≤ c k + 1 ∧ c k + 1 ≤ x k ∧ x k ≤ c k + 1 + 1 ↔
      x k = c k + 1 :=
    ⟨fun h => h.2.1.antisymm h.2.2.1, fun h => by rw [h]; exact ⟨by simp, by simp, by simp, by simp⟩⟩
  rcases eq_or_ne k i with rfl | hi
  · simpa [h, and_assoc] using key
  · rcases eq_or_ne k j with rfl | hj
    · simpa [h.symm, and_assoc] using key
    · simp [hi, hj]

end Published2.Cubical.EdgePinchSanity

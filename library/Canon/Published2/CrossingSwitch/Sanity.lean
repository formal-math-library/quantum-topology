/-
Tests of crossing changes on plane diagrams.
-/
import Canon.Lemmas.Diagram.ClaspedPlaneCircles
import Canon.Lemmas.Diagram.PlaneSymmetry
import Canon.Published2.CrossingSwitch

/-!
# Tests of crossing changes on plane diagrams

* `switch_empty`, `switch_crossings`: changing no crossing and changing all crossings.
* `switch_switch`, `switch_self`: a crossing that is changed twice is the old one.
* `isOver_switch_iff`, `isOver_switch_of_mem`: the overcrossings of the new diagram.
* `localWrithe_switch_of_mem`, `localWrithe_switch_of_notMem`: the signs of the changed crossings
  are reversed, the other ones are kept.
* `switch_stackedCircles`: two circles, one above the other, are clasped by changing one of their
  two crossings.
-/

namespace Published2.CrossingSwitchSanity

open Diagram CrossingSwitch

variable {n : ℕ} (D : PlaneDiagram n) (S T : Set (EuclideanSpace ℝ (Fin 2)))

/-- The overcrossings of the new diagram: the branches through a crossing in `S` that were under,
and those through another crossing that were over. -/
theorem isOver_switch_iff {i : Fin n} {s : ℝ} : (switch D S).IsOver i s ↔
    (∃ j t, D i s = D j t ∧ ¬ SameParam i j s t) ∧ (D i s ∈ S ↔ ¬ D.IsOver i s) := by
  have h1 : D.IsOver i s → ∃ j t, D i s = D j t ∧ ¬ SameParam i j s t := D.isOver_crossing
  change (D i s ∈ S ∧ (∃ j t, D i s = D j t ∧ ¬ SameParam i j s t) ∧ ¬ D.IsOver i s) ∨
    (D i s ∉ S ∧ D.IsOver i s) ↔ _
  generalize (∃ j t, D i s = D j t ∧ ¬ SameParam i j s t) = C at h1 ⊢
  tauto

/-- At a crossing that is changed the overcrossing was the undercrossing. -/
theorem isOver_switch_of_mem {i j : Fin n} {s t : ℝ} (h : D i s = D j t)
    (hne : ¬ SameParam i j s t) (hS : D i s ∈ S) : (switch D S).IsOver i s ↔ D.IsOver j t := by
  rw [isOver_switch_iff, and_iff_right ⟨j, t, h, hne⟩, iff_true_left hS, D.isOver_xor h hne,
    not_not]

/-- Changing no crossing. -/
theorem switch_empty : switch D ∅ = D :=
  PlaneDiagram.ext (fun _ _ => rfl) fun i s => by
    have h1 : D.IsOver i s → ∃ j t, D i s = D j t ∧ ¬ SameParam i j s t := D.isOver_crossing
    rw [isOver_switch_iff, iff_false_left (Set.notMem_empty _), not_not]
    exact and_iff_right_of_imp h1

/-- Changing all crossings gives the mirror image. -/
theorem switch_crossings (hS : D.crossings ⊆ S) : switch D S = D.mirror :=
  PlaneDiagram.ext (fun _ _ => rfl) fun i s => by
    rw [isOver_switch_iff]
    refine and_congr_right fun ⟨j, t, h1, h2⟩ => iff_true_left (hS ?_)
    exact ⟨i, j, s, t, rfl, h1.symm, h2⟩

/-- Changing the crossings in `S` and then those in `T` changes the crossings that lie in exactly
one of the two sets. -/
theorem switch_switch : switch (switch D S) T = switch D (symmDiff S T) :=
  PlaneDiagram.ext (fun _ _ => rfl) fun i s => by
    rw [isOver_switch_iff, isOver_switch_iff, isOver_switch_iff, Set.mem_symmDiff]
    change (∃ j t, D i s = D j t ∧ ¬ SameParam i j s t) ∧ (D i s ∈ T ↔
      ¬ ((∃ j t, D i s = D j t ∧ ¬ SameParam i j s t) ∧ _)) ↔ _
    generalize (∃ j t, D i s = D j t ∧ ¬ SameParam i j s t) = C
    tauto

/-- Changing the same crossings twice gives the diagram back. -/
theorem switch_self : switch (switch D S) S = D := by
  rw [switch_switch, symmDiff_self]
  exact switch_empty D

/-- The sign of a crossing depends only on the curves and on the branches through this crossing. -/
theorem localWrithe_congr {D D' : PlaneDiagram n} (h : D'.toFun = D.toFun)
    {p : EuclideanSpace ℝ (Fin 2)} (ho : ∀ i s, D i s = p → (D'.IsOver i s ↔ D.IsOver i s)) :
    D'.localWrithe p = D.localWrithe p := by
  have key (P : ℝ → Prop) : (∃ i j s t, D' i s = p ∧ D' j t = p ∧ D'.IsOver i s ∧ ¬ D'.IsOver j t ∧
      P (planeDet (deriv (D' i) s) (deriv (D' j) t))) ↔ ∃ i j s t, D i s = p ∧ D j t = p ∧
      D.IsOver i s ∧ ¬ D.IsOver j t ∧ P (planeDet (deriv (D i) s) (deriv (D j) t)) := by
    rw [h]
    refine exists_congr fun i => exists_congr fun j => exists_congr fun s => exists_congr fun t =>
      and_congr_right fun h1 => and_congr_right fun h2 => ?_
    rw [ho i s h1, ho j t h2]
  classical exact if_congr (key fun x => 0 < x) rfl (if_congr (key fun x => x < 0) rfl rfl)

/-- The sign of a crossing that is changed is reversed. -/
theorem localWrithe_switch_of_mem {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ S) :
    (switch D S).localWrithe p = -D.localWrithe p := by
  rw [← D.localWrithe_mirror]
  refine localWrithe_congr (D := D.mirror) (D' := switch D S) rfl fun i s h => ?_
  rw [isOver_switch_iff]
  exact and_congr_right fun _ => iff_true_left (h ▸ hp)

/-- The sign of a crossing that is not changed is kept. -/
theorem localWrithe_switch_of_notMem {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∉ S) :
    (switch D S).localWrithe p = D.localWrithe p := by
  refine localWrithe_congr (D := D) (D' := switch D S) rfl fun i s h => ?_
  have h1 : D.IsOver i s → ∃ j t, D i s = D j t ∧ ¬ SameParam i j s t := D.isOver_crossing
  have hS : D i s ∉ S := h ▸ hp
  rw [isOver_switch_iff, iff_false_left hS, not_not]
  exact and_iff_right_of_imp h1

/-- Of two overlapping circles let the second one pass over the first at both crossings.  If the
upper crossing is changed, the circles are clasped. -/
theorem switch_stackedCircles :
    switch PlaneExample.stackedCircles {p | 0 < p 1} = PlaneExample.claspedPlaneCircles :=
  PlaneDiagram.ext (fun _ _ => rfl) fun i s => by
    rw [isOver_switch_iff]
    refine and_congr_right fun ⟨j, t, h, hne⟩ => ?_
    have hij := (PlaneExample.stackedPlaneCircles_double_point h hne).1
    have ho : PlaneExample.stackedCircles.IsOver i s ↔ i = 1 := by
      rw [PlaneExample.stackedCircles_isProjectionOf.2 i j s t h hne]
      change (j : ℝ) < (i : ℝ) ↔ i = 1
      rw [Nat.cast_lt, Fin.val_fin_lt]
      omega
    have hy : PlaneExample.stackedCircles i s 1 = Real.sin s := by
      rw [PlaneExample.stackedCircles_apply]
      rfl
    rw [ho, Set.mem_ofPred_eq, hy]
    fin_cases i <;> simp

end Published2.CrossingSwitchSanity

/-
Tests for crossing virtualization and for the removal of kinks.
-/
import Canon.Lemmas.Links3.VirtualTangle.Wire
import Canon.Published3.VirtualTangle.Virtualization

/-!
# Tests for crossing virtualization and the removal of kinks

* A diagram has one crossing less after a crossing has been turned into a virtual one, and its
  skeleton is the same.  It does not matter which strand was over.
* Examples: a long trefoil knot becomes a long virtual trefoil knot, and a crossing a virtual
  crossing.
* Kinks are removed from a strand, from a circle and from the loop of another kink.  The long
  trefoil knot has no kink.
-/

namespace Published3.VirtualTangleDiagram.VirtualizationSanity

open BarNatan

variable {k : ℕ} (D : VirtualTangleDiagram k) (c : Fin D.numCrossings)

/-- One crossing disappears. -/
theorem numCrossings_virtualize : (D.virtualize c).numCrossings + 1 = D.numCrossings := by
  have h (i : Fin D.numCrossings) : VirtualTangleDiagram.numCrossings
      (if i = c then virtualCrossing else singleCrossing (D.oddOver i)) =
        if i = c then 0 else 1 := by
    split_ifs <;> rfl
  change ∑ i, VirtualTangleDiagram.numCrossings
    (if i = c then virtualCrossing else singleCrossing (D.oddOver i)) + 1 = _
  simp_rw [h]
  have := c.pos
  simp [Finset.sum_ite, Finset.filter_ne', Finset.card_erase_of_mem]
  omega

/-- The strands run as before. -/
theorem skeleton_virtualize : (D.virtualize c).skeleton = D.skeleton := by
  have h (i : Fin D.numCrossings) : VirtualTangleDiagram.skeleton
      (if i = c then virtualCrossing else singleCrossing (D.oddOver i)) = crossingSkeleton := by
    split_ifs
    · exact ArcDiagram.eq_of_pair_eq (by decide) (by decide)
    · generalize D.oddOver i = o
      exact ArcDiagram.eq_of_pair_eq (by revert o; decide) (by revert o; decide)
  refine (skeleton_wire _ _).trans ?_
  rw [funext h]
  rfl

/-- It does not matter which strand was over at the crossing. -/
theorem virtualize_crossing_change (o : Bool) :
    VirtualTangleDiagram.virtualize { D with oddOver := Function.update D.oddOver c o } c =
      D.virtualize c := by
  refine congrArg (wire D.arcs) (funext fun i => ?_)
  by_cases h : i = c
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    exact congrArg singleCrossing (Function.update_of_ne h _ _)

/-! ### Examples -/

/-- A crossing becomes a virtual crossing. -/
theorem isIso_virtualize_crossing (o : Bool) :
    ((singleCrossing o).virtualize (0 : Fin 1)).IsIso virtualCrossing := by
  revert o
  decide +kernel

/-- The long trefoil knot. -/
def trefoil : VirtualTangleDiagram 2 where
  numCrossings := 3
  arcs := TangleDiagram.tableArcs 2 3 ![2, 9, 0, 8, 11, 10, 13, 12, 3, 1, 5, 4, 7, 6] (by decide)
    (by decide)
  oddOver := fun _ => true

/-- A long virtual trefoil knot, with two crossings. -/
def virtualTrefoil : VirtualTangleDiagram 2 where
  numCrossings := 2
  arcs := TangleDiagram.tableArcs 2 2 ![2, 9, 0, 8, 6, 7, 4, 5, 3, 1] (by decide) (by decide)
  oddOver := fun _ => true

/-- When its last crossing is turned into a virtual one, the long trefoil knot becomes a long
virtual trefoil knot. -/
theorem isIso_virtualize_trefoil : (trefoil.virtualize (2 : Fin 3)).IsIso virtualTrefoil :=
  ⟨by decide +kernel, Equiv.refl (Fin 2), fun _ => 0, by decide +kernel, by decide +kernel⟩

/-- A strand without crossings. -/
def strand : VirtualTangleDiagram 2 := ⟨0, ⟨Sum.map ![1, 0] id, by decide, by decide, 0⟩, Fin.elim0⟩

/-- A strand with a kink, at which it passes first below if `o` is true and first above if not. -/
def kink (o : Bool) : VirtualTangleDiagram 2 where
  numCrossings := 1
  arcs := TangleDiagram.tableArcs 2 1 ![2, 5, 0, 4, 3, 1] (by decide) (by decide)
  oddOver := fun _ => o

/-- The kink is removed from the strand. -/
theorem isKinkRemoval_kink (o : Bool) : (kink o).IsKinkRemoval ⟨(0 : Fin 1), 1⟩ strand :=
  ⟨by cases o <;> rfl, by revert o; decide +kernel⟩

/-- A circle with a kink becomes a circle without crossings. -/
theorem isKinkRemoval_circle : IsKinkRemoval
    (⟨1, TangleDiagram.tableArcs 0 1 ![1, 0, 3, 2] (by decide) (by decide), fun _ => true⟩ :
      VirtualTangleDiagram 0) ⟨(0 : Fin 1), 0⟩
    ⟨0, { TangleDiagram.tableArcs 0 0 Fin.elim0 (by decide) (by decide) with loops := 1 },
      Fin.elim0⟩ :=
  ⟨rfl, by decide +kernel⟩

/-- A strand with a kink whose loop has a kink. -/
def kinkOnKink : VirtualTangleDiagram 2 where
  numCrossings := 2
  arcs := TangleDiagram.tableArcs 2 2 ![2, 5, 0, 9, 6, 1, 4, 8, 7, 3] (by decide) (by decide)
  oddOver := ![true, false]

/-- The kink on the loop is removed, and the other kink is left. -/
theorem isKinkRemoval_kinkOnKink : kinkOnKink.IsKinkRemoval ⟨(1 : Fin 2), 1⟩ (kink true) :=
  ⟨rfl, by decide +kernel⟩

/-- The long trefoil knot has no kink. -/
theorem not_isKinkRemoval_trefoil (x : trefoil.Dart) (D' : VirtualTangleDiagram 2) :
    ¬ trefoil.IsKinkRemoval x D' := fun h =>
  (by decide : ∀ x : trefoil.Dart, trefoil.arcs.pair (Sum.inr (trefoil.rot x)) ≠ Sum.inr x) x h.1

end Published3.VirtualTangleDiagram.VirtualizationSanity

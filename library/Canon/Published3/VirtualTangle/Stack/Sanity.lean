/-
Tests for the stacking of virtual tangle diagrams.
-/
import Canon.Lemmas.Links3.VirtualTangle.StackLaws
import Canon.Published3.VirtualTangle.Stack

/-!
# Stacking virtual tangle diagrams, tested

* The crossings of the composite are the crossings of the two diagrams.
* Arcs are joined where the squares meet, in the order from left to right: a snake is a straight
  strand.
* A cap on top of a cup is a closed curve.
* Two crossings, one on top of the other.
* Stacking is associative, and vertical strands are its units.
-/

namespace Published3.VirtualTangleDiagram.StackSanity

open BarNatan.TangleDiagram (tableArcs)

/-- The crossings of the composite are those of the two diagrams. -/
theorem numCrossings_stack {a b c : ℕ} (E : VirtualTangleDiagram (b + c))
    (D : VirtualTangleDiagram (a + b)) :
    (stack E D).numCrossings = E.numCrossings + D.numCrossings := by
  simp only [stack, wire, Fin.sum_univ_two]
  rfl

/-- A snake: a strand with a cup on its right, and on top of them a cap with a strand on its right.
It is a single strand from the bottom to the top. -/
theorem isIso_stack_snake :
    IsIso (stack (a := 1) (b := 3) (c := 1)
        ⟨0, tableArcs 4 0 ![1, 0, 3, 2] (by decide) (by decide), Fin.elim0⟩
        ⟨0, tableArcs 4 0 ![3, 2, 1, 0] (by decide) (by decide), Fin.elim0⟩)
      ⟨0, tableArcs 2 0 ![1, 0] (by decide) (by decide), Fin.elim0⟩ := by
  decide +kernel

/-- A cap on top of a cup is a closed curve. -/
theorem loops_stack_cap_cup :
    (stack (a := 0) (b := 2) (c := 0)
      ⟨0, tableArcs 2 0 ![1, 0] (by decide) (by decide), Fin.elim0⟩
      ⟨0, tableArcs 2 0 ![1, 0] (by decide) (by decide), Fin.elim0⟩).arcs.loops = 1 := by
  decide +kernel

/-- Two crossings of two strands, one on top of the other, where the strand through the darts `1`
and `3` is over at the upper crossing iff `o` is true and at the lower crossing iff `o'` is true. -/
theorem isIso_stack_crossings (o o' : Bool) :
    IsIso (stack (a := 2) (b := 2) (c := 2)
        ⟨1, BarNatan.ArcDiagram.radial 4, fun _ => o⟩
        ⟨1, BarNatan.ArcDiagram.radial 4, fun _ => o'⟩)
      ⟨2, tableArcs 4 2 ![8, 9, 6, 7, 11, 10, 2, 3, 0, 1, 5, 4] (by decide) (by decide),
        ![o, o']⟩ := by
  revert o o'
  decide +kernel

/-- Stacking is associative. -/
theorem isIso_stack_assoc {a b c d : ℕ} (F : VirtualTangleDiagram (c + d))
    (E : VirtualTangleDiagram (b + c)) (D : VirtualTangleDiagram (a + b)) :
    IsIso (stack F (stack E D)) (stack (stack F E) D) :=
  isIso_stack_stack F E D

/-- Vertical strands, on top of a diagram or below it, change nothing. -/
theorem isIso_stack_vertical {a b : ℕ} (D : VirtualTangleDiagram (a + b))
    {I : VirtualTangleDiagram (b + b)} (h0 : I.numCrossings = 0) (hl : I.arcs.loops = 0)
    (hp : ∀ q, I.arcs.pair (Sum.inl q) = Sum.inl q.rev) {J : VirtualTangleDiagram (a + a)}
    (h0' : J.numCrossings = 0) (hl' : J.arcs.loops = 0)
    (hp' : ∀ q, J.arcs.pair (Sum.inl q) = Sum.inl q.rev) :
    IsIso (stack I D) D ∧ IsIso (stack D J) D :=
  ⟨isIso_stack_vertical_top D h0 hl hp, isIso_stack_vertical_bottom D h0' hl' hp'⟩

end Published3.VirtualTangleDiagram.StackSanity

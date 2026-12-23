/-
Tests for the Mercedes-Benz diagram.
-/
import Canon.Jacobi.TangleInsertion.Sanity
import Canon.Published2.JacobiDiagram.MercedesBenz

/-!
# Tests for the Mercedes-Benz diagram

The diagram has one trivalent vertex and three legs on the loop; its class has degree two, is the
difference of the two chord diagrams with two chords, is fixed by the unit of Vogel's algebra, has
the value `6` in the weight system of the rotation algebra, and changes sign when two legs exchange
their places on the loop.
-/

namespace Published2.JacobiDiagram.MercedesBenzSanity

open Jacobi Jacobi.SmallDiagram

/-- Value. There are one trivalent vertex and three legs. -/
theorem card_mercedesBenz : Fintype.card mercedesBenz.V = 1 ∧ Fintype.card mercedesBenz.L = 3 :=
  ⟨rfl, rfl⟩

/-- Value. Each half-edge of the trivalent vertex is joined to a leg of its own. -/
theorem pair_mercedesBenz (i : Fin 3) :
    mercedesBenz.graph.pair (Sum.inl ((0 : Fin 1), i)) = Sum.inr i := rfl

/-- Value. The loop meets the legs in the cyclic order of the half-edges at the vertex. -/
theorem legs_mercedesBenz : mercedesBenz.legs () = ([0, 1, 2] : List (Fin 3)) := rfl

/-- Link. The unit of Vogel's algebra sends the Mercedes-Benz diagram to itself. -/
theorem mercedesAct_one : mercedesAct 1 = mercedesBenzClass ℚ :=
  TangleInsertionSanity.mercedesAct_one

/-- Value. By the relation STU the Mercedes-Benz diagram is the difference of the diagrams of two
parallel and of two crossing chords. -/
theorem mercedesBenzClass_eq_sub :
    mercedesBenzClass ℚ = TangleSpace.of ℚ (fun _ : Unit => SiteKind.circle) parallelChords -
      TangleSpace.of ℚ (fun _ : Unit => SiteKind.circle) crossedChords :=
  mercedesAct_one.symm.trans TangleInsertionSanity.mercedesAct_one_eq_sub

/-- Value. The Mercedes-Benz diagram has degree two. -/
theorem mercedesBenzClass_mem_degreePart :
    mercedesBenzClass ℚ ∈ TangleSpace.degreePart ℚ (fun _ : Unit => SiteKind.circle) 2 :=
  mercedesAct_one ▸ TangleInsertionSanity.mercedesAct_one_mem_degreePart

/-- Value. The weight system of the rotation algebra has the value `6` on the class. -/
theorem so3Closed_mercedesBenzClass : so3Closed ℚ (mercedesBenzClass ℚ) = 6 :=
  mercedesAct_one ▸ TangleInsertionSanity.so3Closed_mercedesAct_one

/-- Value. The class of the Mercedes-Benz diagram is not zero. -/
theorem mercedesBenzClass_ne_zero : mercedesBenzClass ℚ ≠ 0 :=
  mercedesAct_one ▸ TangleInsertionSanity.mercedesAct_one_ne_zero

/-- Non-example. With two legs exchanged on the loop the class is another one, the opposite. -/
theorem of_permLegs :
    TangleSpace.of ℚ (fun _ : Unit => SiteKind.circle)
      (mercedesBenz.permLegs (Equiv.swap (1 : Fin 3) (2 : Fin 3))) = -mercedesBenzClass ℚ :=
  TangleInsertionSanity.of_permLegs_eq_neg_mercedesAct_one.trans (congrArg Neg.neg mercedesAct_one)

end Published2.JacobiDiagram.MercedesBenzSanity

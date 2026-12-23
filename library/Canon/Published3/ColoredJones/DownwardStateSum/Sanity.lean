/-
Tests for the state sum of the coloured Jones polynomial of a downward link diagram.
-/
import Canon.Diagram.Witnesses.Standard
import Canon.LinkPoly.Jones
import Canon.Published3.ColoredJones.DownwardStateSum
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the state sum of the coloured Jones polynomial

The closed braids of the two trefoils and of the Hopf link and two round circles with a curl are
downward diagrams.  Every piece of a downward diagram has one unbounded region.  The state sum is
`1` for the colour `0`, gives the Jones polynomial for the colour `1`, does not see a curl, and has
the known values on the Hopf link.
-/

namespace Published3

namespace DownwardStateSumSanity

open Diagram

/-! ### Downward diagrams -/

/-- The turns of the arcs of a closed braid with two strands and three crossings, which runs down
through the crossings `0`, `2`, `1` and is closed on the right by two arcs that start at the bottom
of the crossing `1`. -/
def trefoilTurns (d : Fin 3 × ZMod 4) : ℤ :=
  if d = (1, 2) ∨ d = (1, 3) then 1 else if d = (0, 0) ∨ d = (0, 1) then -1 else 0

/-- Example. The right-handed trefoil as a closed braid. -/
def trefoilRight : DownwardDiagram where
  toPD := Example.trefoilRight
  orientation := Example.trefoilRightOrientation
  turns := trefoilTurns
  turns_edge := by decide
  regionTurns_eq := by decide

/-- Example. The left-handed trefoil as a closed braid. -/
def trefoilLeft : DownwardDiagram where
  toPD := Example.trefoilLeft
  orientation := Example.trefoilLeftOrientation
  turns := trefoilTurns
  turns_edge := by decide
  regionTurns_eq := by decide

/-- The turns of the arcs of a closed braid with two strands and two crossings, which runs down
through the crossings `0` and `1` and is closed on the right. -/
def hopfTurns (d : Fin 2 × ZMod 4) : ℤ :=
  if d = (1, 2) ∨ d = (1, 3) then 1 else if d = (0, 0) ∨ d = (0, 1) then -1 else 0

/-- Example. The Hopf link with negative crossings as a closed braid with two strands. -/
def hopfNeg : DownwardDiagram where
  toPD := Example.hopf
  orientation := Example.hopfOrientationNeg
  turns := hopfTurns
  turns_edge := by decide
  regionTurns_eq := by decide

/-- Example. A circle in the form of the figure eight, with a positive crossing.  One of its arcs
turns clockwise and the other one counterclockwise. -/
def kink : DownwardDiagram where
  toPD := Example.kink
  orientation := Example.kinkOrientation
  turns d := ![1, -1, 1, -1] d.2
  turns_edge := by decide
  regionTurns_eq := by decide

/-- Example. A circle in the form of the figure eight, with a negative crossing. -/
def kinkNeg : DownwardDiagram where
  toPD := Example.kinkNeg
  orientation := Example.kinkNegOrientation
  turns d := ![1, -1, 1, -1] d.2
  turns_edge := by decide
  regionTurns_eq := by decide

/-- Example. Circles without crossings. -/
def unlink (k : ℕ) : DownwardDiagram where
  toPD := Example.unlink k
  orientation := Example.unlinkOrientation k fun _ => true
  turns d := d.1.elim0
  turns_edge d := d.1.elim0
  regionTurns_eq d := d.1.elim0

/-- Value. In the closed braid of the trefoil the boundary of the unbounded region, which passes
through `(0, 2)`, turns clockwise, and the boundaries of the bounded regions turn counterclockwise.
-/
theorem regionTurns_trefoil (turn : Fin 3 × ZMod 4 → ℤ)
    (h : turn = regionTurns Example.trefoilRight Example.trefoilRightOrientation trefoilTurns) :
    turn (0, 2) = -2 ∧ turn (0, 0) = 2 ∧ turn (0, 1) = 2 := by
  subst h
  decide

/-- Non-example. The strands of the closed braid of the trefoil do not close up without local maxima
and minima. -/
theorem not_trefoil_of_no_turns :
    ¬ ∀ d, regionTurns Example.trefoilRight Example.trefoilRightOrientation 0 d = 2 ∨
      regionTurns Example.trefoilRight Example.trefoilRightOrientation 0 d = -2 := by
  decide

/-- Above and below each crossing there is one corner between two strands that both arrive or both
leave. -/
theorem sum_half_turns (D : PD) (o : D.Orientation) :
    ∑ e, (if o.out (D.edge e) = o.out (D.nextCorner e) then (1 : ℤ) else 0) =
      2 * D.numCrossings := by
  have key : ∀ g : ZMod 4 → Bool, (∀ i, g (i + 2) = !g i) →
      ∑ i, (if g i = g (i + 1) then (1 : ℤ) else 0) = 2 := by decide
  have h1 : ∑ e, (if o.out (D.edge e) = o.out (D.nextCorner e) then (1 : ℤ) else 0) =
      ∑ e : D.Dart, (if o.out e = o.out (D.rot e) then (1 : ℤ) else 0) :=
    Equiv.sum_comp D.edgePerm fun e => if o.out e = o.out (D.rot e) then (1 : ℤ) else 0
  rw [h1, Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun c _ => key (fun i => o.out (c, i)) fun i => o.out_opp (c, i)).trans
    ?_
  simp [mul_comm]

/-- The number of regions, by Euler's formula. -/
theorem card_regions (D : PD) : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid D.nextCorner)) =
    D.numCrossings + 2 * D.numPieces := by
  rw [← D.numFaces_eq]
  let : DecidableRel (Equiv.Perm.SameCycle.setoid D.nextCorner).r := fun a b =>
    inferInstanceAs (Decidable (D.nextCorner.SameCycle a b))
  exact Nat.card_eq_fintype_card

/-- Property. Exactly one region of every piece is unbounded: there are as many regions whose
boundary turns clockwise as the diagram has pieces with a crossing. -/
theorem card_unbounded (X : DownwardDiagram) :
    Nat.card {p : Quotient (Equiv.Perm.SameCycle.setoid X.toPD.nextCorner) //
      ∀ d, Quotient.mk _ d = p → regionTurns X.toPD X.orientation X.turns d = -2} =
      X.toPD.numPieces := by
  classical
  let f : X.toPD.Dart → ℤ := fun e =>
    (if X.orientation.out (X.toPD.edge e) = X.orientation.out (X.toPD.nextCorner e) then 1 else 0) -
      2 * X.turns e
  let s := Equiv.Perm.SameCycle.setoid X.toPD.nextCorner
  let T : Quotient s → ℤ := fun p => ∑ e with Quotient.mk s e = p, f e
  have hT : ∀ d, regionTurns X.toPD X.orientation X.turns d = T (Quotient.mk s d) := fun d =>
    Finset.sum_congr (Finset.filter_congr fun e _ =>
      ⟨fun h => (Quotient.sound h).symm, fun h => Quotient.exact h.symm⟩) fun _ _ => rfl
  have hT2 : ∀ p, T p = 2 - 4 * if T p = -2 then 1 else 0 := fun p => by
    induction p using Quotient.inductionOn with | _ d
    rw [← hT]
    rcases X.regionTurns_eq d with h | h <;> simp [h]
  have hturns : ∑ e, X.turns e = 0 := by
    have h := Equiv.sum_comp X.toPD.edgePerm X.turns
    have h2 : ∑ e, X.turns (X.toPD.edgePerm e) = -∑ e, X.turns e := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun e _ => X.turns_edge e
    omega
  have hsum : ∑ p, T p = 2 * X.toPD.numCrossings := by
    rw [Finset.sum_fiberwise Finset.univ (Quotient.mk s) f, Finset.sum_sub_distrib, sum_half_turns,
      ← Finset.mul_sum, hturns, mul_zero, sub_zero]
  have hfaces : Fintype.card (Quotient s) = X.toPD.numCrossings + 2 * X.toPD.numPieces := by
    rw [← Nat.card_eq_fintype_card, ← card_regions]
  rw [Finset.sum_congr rfl fun p _ => hT2 p, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole, Finset.sum_const, Finset.card_univ, hfaces] at hsum
  have hcard : Nat.card {p : Quotient s //
      ∀ d, Quotient.mk _ d = p → regionTurns X.toPD X.orientation X.turns d = -2} =
      (Finset.univ.filter fun p => T p = -2).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    refine Finset.filter_congr fun p _ => ?_
    induction p using Quotient.inductionOn with | _ d
    exact ⟨fun h => (hT d).symm.trans (h d rfl), fun h d' hd => (hT d').trans (hd ▸ h)⟩
  rw [hcard]
  simp only [nsmul_eq_mul] at hsum
  push_cast at hsum
  omega

/-! ### The state sum -/

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- Value. The state sum of colour `0` is `1`. -/
theorem stateSum_zero (X : DownwardDiagram) : X.stateSum v 0 = 1 := by
  have h : ∀ (r : X.Arc → Fin 1) c, X.weight v r c = 1 := fun r c => by
    simp [DownwardDiagram.weight, DownwardDiagram.labelIn, DownwardDiagram.labelOut,
      ColouredJones.crossingWeight, qPochhammerSelf, qBinomial, qBinomialNat]
  have : Unique (X.Arc → Fin (0 + 1)) := inferInstanceAs (Unique (X.Arc → Fin 1))
  unfold DownwardDiagram.stateSum
  rw [Fintype.sum_unique]
  simp [h]

/-- Value. Each of `k` circles gives the factor `[n + 1] = q ^ (-n / 2) + ⋯ + q ^ (n / 2)`. -/
theorem stateSum_unlink (k n : ℕ) :
    (unlink k).stateSum v n =
      (∑ a ∈ Finset.range (n + 1), ((v ^ (2 * (a : ℤ) - n) : Rˣ) : R)) ^ k := by
  have hA : IsEmpty (unlink k).Arc := ⟨fun d => d.1.1.elim0⟩
  have hc : IsEmpty (unlink k).toPD.Crossing := ⟨fun c => c.elim0⟩
  unfold DownwardDiagram.stateSum
  rw [Fintype.sum_unique, Fintype.prod_empty, Fintype.prod_empty, mul_one, mul_one]
  rfl

/-- The unit `2` of `ZMod 101`, with inverse `51`. -/
def two : (ZMod 101)ˣ := ⟨2, 51, by decide, by decide⟩

/-- Value. A curl does not matter: the circle with a curl has the value `[n + 1]`.  Here `n = 2` and
`q ^ (1 / 2) = 2`. -/
theorem stateSum_kink :
    kink.stateSum two 2 = 2 ^ 2 + 1 + 51 ^ 2 ∧ kinkNeg.stateSum two 2 = 2 ^ 2 + 1 + 51 ^ 2 := by
  decide +kernel

/-- Value. For the colour `1` the state sum of the two trefoils is `[2]` times the Jones polynomial
at `t ^ (1 / 2) = -q ^ (1 / 2)`. Here `q ^ (1 / 2) = 2`. -/
theorem stateSum_trefoil :
    trefoilRight.stateSum two 1 = (2 + 51) *
        LinkPoly.jonesAt (-two) Example.trefoilRight Example.trefoilRightOrientation ∧
      trefoilLeft.stateSum two 1 = (2 + 51) *
        LinkPoly.jonesAt (-two) Example.trefoilLeft Example.trefoilLeftOrientation := by
  decide +kernel

/-- Value. The Hopf link of colour `n` has the state sum `[(n + 1) ^ 2]` times a power of `q`, which
for negative crossings is `q ^ (-(n ^ 2 + 2 n) / 2)`.  Here `n = 2` and `q ^ (1 / 2) = 2`. -/
theorem stateSum_hopfNeg :
    hopfNeg.stateSum two 2 = 51 ^ 8 * ((2 ^ 8 + 2 ^ 6 + 2 ^ 4 + 2 ^ 2) + 1 +
      (51 ^ 2 + 51 ^ 4 + 51 ^ 6 + 51 ^ 8)) := by
  decide +kernel

end DownwardStateSumSanity

end Published3

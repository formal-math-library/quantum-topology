/-
Tests for diagrams of virtual tangles and the number of their positive crossings.
-/
import Canon.BarNatan.OrientedTangleDiagram
import Canon.Published.Virtual.TangleDiagram
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Tests for virtual tangle diagrams

* Every diagram is made by wiring single crossings together, and it has as many incoming as outgoing
  ends.
* The number of positive crossings is one at the positive crossing and nought at the negative one,
  and it is additive when diagrams are wired together.  It is the only function on the diagrams with
  these properties.
* Examples: the diagram of the source with two negative crossings and a positive one, and the
  virtual Hopf link, whose only crossing is positive and which no diagram in the plane gives.
* A tangle diagram in the plane draws a virtual tangle diagram, and the number of its positive
  crossings is the one computed from the over strands and the directions.
-/

namespace Published.Virtual.TangleDiagramSanity

open DirectedCircuitAlgebra

/-! ### Values on single crossings and on composites -/

/-- The positive crossing. -/
def positive : Crossing 2 2 := ⟨true, rfl, rfl⟩

/-- The negative crossing. -/
def negative : Crossing 2 2 := ⟨false, rfl, rfl⟩

/-- The diagram that consists of one crossing, the ends of the crossing being those of the
tangle. -/
def single {p q : ℕ} (c : Crossing p q) : TangleDiagram p q :=
  Quot.mk _ ⟨1, fun _ => (p, q), WiringDiagram.id (p, q), fun _ => c⟩

/-- The diagram that results when the diagrams `x i` are put into the inputs of a wiring
diagram. -/
noncomputable def wire {ι : Type} [Fintype ι] {ins : ι → ℕ × ℕ} {p q : ℕ}
    (D : WiringDiagram ins (p, q)) (x : ∀ i, TangleDiagram (ins i).1 (ins i).2) :
    TangleDiagram p q :=
  (Free Crossing).act D x

/-- The positive crossing has one positive crossing. -/
theorem numPositive_positive : (single positive).numPositive = 1 := rfl

/-- The negative crossing has none. -/
theorem numPositive_negative : (single negative).numPositive = 0 := rfl

/-- A virtual tangle diagram has as many incoming as outgoing ends. -/
theorem incoming_eq_outgoing {p q : ℕ} (x : TangleDiagram p q) : p = q := by
  obtain ⟨⟨n, ins, D, c⟩, -⟩ := Quot.exists_rep x
  have h := Fintype.card_congr D.arc
  have hc : ∀ i, (ins i).1 = (ins i).2 := fun i => (c i).2.1.trans (c i).2.2.symm
  simpa [hc] using h

/-- Counting the points of a sum of finite types with some property. -/
theorem card_sigma {ι : Type} [Fintype ι] {n : ι → ℕ} (P : (Σ i, Fin (n i)) → Bool) :
    Fintype.card {p // P p = true} = ∑ i, Fintype.card {k // P ⟨i, k⟩ = true} := by
  simp only [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sigma]

/-- The positive crossings of a composite are those of the diagrams that are wired together. -/
theorem numPositive_wire {ι : Type} [Fintype ι] {ins : ι → ℕ × ℕ} {p q : ℕ}
    (D : WiringDiagram ins (p, q)) (x : ∀ i, TangleDiagram (ins i).1 (ins i).2) :
    (wire D x).numPositive = ∑ i, (x i).numPositive := by
  choose a ha using fun i => Quot.exists_rep (x i)
  obtain rfl : (fun i => Quot.mk _ (a i)) = x := funext ha
  have h : wire D (fun i => Quot.mk _ (a i)) =
      Quot.mk _ (FreeTerm.compTerm D a (Fintype.equivFin _)) := freeAct_mk D a _
  rw [h]
  refine (Fintype.card_congr ((Fintype.equivFin (Σ j, Fin (a j).1)).symm.subtypeEquiv
    (q := fun p => ((a p.1).2.2.2 p.2).1 = true) fun _ => Iff.rfl)).trans ?_
  exact card_sigma (n := fun i => (a i).1) fun p => ((a p.1).2.2.2 p.2).1

/-- Every diagram is made by wiring single crossings together. -/
theorem exists_eq_wire_single {p q : ℕ} (x : TangleDiagram p q) :
    ∃ (n : ℕ) (ins : Fin n → ℕ × ℕ) (D : WiringDiagram ins (p, q))
      (c : ∀ i, Crossing (ins i).1 (ins i).2), x = wire D fun i => single (c i) := by
  obtain ⟨⟨n, ins, D, c⟩, rfl⟩ := Quot.exists_rep x
  refine ⟨n, ins, D, c, ((freeAct_mk D (fun i => (⟨1, fun _ => ins i, WiringDiagram.id (ins i),
    fun _ => c i⟩ : FreeTerm Crossing (ins i))) (WiringDiagram.sigmaUnitRight _).symm).trans
      (congrArg (Quot.mk _) ?_)).symm⟩
  have h : FreeTerm.numbered (D.comp fun i => WiringDiagram.id (ins i))
      (fun p : Σ _ : Fin n, Fin 1 => c p.1) (WiringDiagram.sigmaUnitRight (Fin n)).symm =
      FreeTerm.numbered D c (Equiv.refl _) := by
    rw [WiringDiagram.comp_id D]
    exact FreeTerm.numbered_reindex_diagram D c (WiringDiagram.sigmaUnitRight (Fin n))
      (WiringDiagram.sigmaUnitRight (Fin n)).symm
  exact h.trans (FreeTerm.reindex_refl ⟨n, ins, D, c⟩)

/-- The number of positive crossings is the only function on the diagrams that is additive when
diagrams are wired together, is one at the positive and nought at the negative crossing. -/
theorem eq_numPositive (f : ∀ p q, TangleDiagram p q → ℕ)
    (hwire : ∀ {n : ℕ} {ins : Fin n → ℕ × ℕ} {p q : ℕ} (D : WiringDiagram ins (p, q))
      (x : ∀ i, TangleDiagram (ins i).1 (ins i).2), f p q (wire D x) = ∑ i, f _ _ (x i))
    (hpos : f 2 2 (single positive) = 1) (hneg : f 2 2 (single negative) = 0) (p q : ℕ)
    (x : TangleDiagram p q) : f p q x = x.numPositive := by
  obtain ⟨n, ins, D, c, rfl⟩ := exists_eq_wire_single x
  rw [hwire, numPositive_wire]
  refine Finset.sum_congr rfl fun i _ => ?_
  have key : ∀ {p q : ℕ} (c : Crossing p q), f p q (single c) = (single c).numPositive := by
    rintro _ _ ⟨_ | _, rfl, rfl⟩
    · exact hneg
    · exact hpos
  exact key (c i)

/-! ### Examples -/

/-- Two negative crossings and a positive one, wired together in any way, make a diagram with one
positive crossing. -/
theorem numPositive_three {p q : ℕ} (D : WiringDiagram (fun _ : Fin 3 => (2, 2)) (p, q)) :
    (wire D fun i => single (![negative, negative, positive] i)).numPositive = 1 := by
  rw [numPositive_wire, Fin.sum_univ_three]
  rfl

/-- The virtual Hopf link: the positive crossing with each outgoing end wired to the incoming end on
the same strand.  In a picture the two closed curves also meet in a virtual crossing. -/
noncomputable def virtualHopf : TangleDiagram 0 0 :=
  wire (ins := fun _ : Fin 1 => (2, 2)) { arc := Equiv.refl _, circles := 0 } fun _ =>
    single positive

/-- The virtual crossing of the virtual Hopf link does not count. -/
theorem numPositive_virtualHopf : virtualHopf.numPositive = 1 := by
  rw [virtualHopf, numPositive_wire, Fin.sum_univ_one]
  rfl

/-- No link diagram in the plane is the virtual Hopf link: the opposite ends of a single crossing
cannot be joined by arcs that do not meet. -/
theorem not_planar_virtualHopf (T : BarNatan.TangleDiagram 0) (hT : T.numCrossings = 1) :
    ¬ ∀ c p, T.arcs.pair (Sum.inr ⟨c, p⟩) = Sum.inr ⟨c, p + 2⟩ := by
  revert hT
  obtain ⟨n, arcs, -, m, region, base, sides, h⟩ := T
  rintro (rfl : n = 1) hp
  have hE : (⟨arcs.pair, arcs.pair_pair, arcs.pair_ne, 0⟩ :
      BarNatan.ArcDiagram (Fin 1) (fun _ => 4) 0) =
      ⟨Sum.elim Fin.elim0 fun y => Sum.inr ⟨y.1, y.2 + 2⟩, by decide, by decide, 0⟩ :=
    BarNatan.ArcDiagram.ext (fun x => by
      rcases x with q | ⟨c, p⟩
      · exact q.elim0
      · exact hp c p) rfl
  have hd : (⟨arcs.pair, arcs.pair_pair, arcs.pair_ne, 0⟩ :
      BarNatan.ArcDiagram (Fin 1) (fun _ => 4) 0).IsDrawable := h.1
  rw [hE] at hd
  exact absurd hd (by decide)

/-! ### Diagrams in the plane -/

/-- The dart at the lower left of a crossing, when it is turned so that both strands run upwards:
`f i` tells whether a strand leaves the crossing at the dart `i`, the darts running
counterclockwise. -/
def lowerLeft (f : Fin 4 → Bool) : Fin 4 :=
  match f 0, f 1 with
  | false, false => 0
  | true, false => 1
  | true, true => 2
  | false, true => 3

/-- The darts of a crossing at which a strand arrives, or leaves if `b` holds, numbered
counterclockwise from the lower left or the upper right one. -/
noncomputable def dartEquiv (f : Fin 4 → Bool) (hf : ∀ i, f (i + 2) = !f i) (b : Bool) :
    Fin 2 ≃ {i // f i = b} :=
  Equiv.ofBijective (fun j => ⟨lowerLeft f + (if b then 2 else 0) + (if j = 0 then 0 else 1), by
    revert f b j; decide⟩) (by revert f b; decide)

/-- The crossing at which the strand through the odd darts passes over iff `o` holds: it is positive
when the strand from the lower left passes over. -/
def crossingOf (f : Fin 4 → Bool) (o : Bool) : Crossing 2 2 :=
  if o == (lowerLeft f == 1 || lowerLeft f == 3) then positive else negative

variable {s : List Bool} (T : BarNatan.OrientedTangleDiagram s)

/-- The marked points of an oriented tangle diagram at which an arc ends, or starts if `b` holds:
some ends of the tangle and two darts at each crossing. -/
noncomputable def pointEquiv (b : Bool) :
    Fin (Fintype.card {q // s.get q = b}) ⊕ (Σ _ : Fin T.numCrossings, Fin 2) ≃
      {x // T.start x = b} :=
  ((Fintype.equivFin {q // s.get q = b}).symm.trans
      (Equiv.subtypeEquivRight fun q => by rw [T.start_outer])).sumCongr
    ((Equiv.sigmaCongrRight fun c => dartEquiv (fun i => T.start (Sum.inr ⟨c, i⟩))
      (T.start_opp c) b).trans
        { toFun := fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩
          invFun := fun y => ⟨y.1.1, y.1.2, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }) |>.trans
    (Equiv.subtypeSum (p := fun x => T.start x = b)).symm

/-- The virtual tangle diagram that is drawn by an oriented tangle diagram in a disk. -/
noncomputable def ofPlanar :
    TangleDiagram (Fintype.card {q // s.get q = true}) (Fintype.card {q // s.get q = false}) :=
  Quot.mk _ ⟨T.numCrossings, fun _ => (2, 2),
    { arc := (pointEquiv T true).trans ((T.arcs.pairPerm.subtypeEquiv fun x => by
          show _ ↔ T.start (T.arcs.pair x) = false
          rw [T.start_pair, Bool.not_eq_false']).trans (pointEquiv T false).symm)
      circles := T.arcs.loops },
    fun c => crossingOf (fun i => T.start (Sum.inr ⟨c, i⟩)) (T.oddOver c)⟩

/-- For a tangle diagram in the plane, without virtual crossings, the number of positive crossings
is the one computed from the over strands and the directions. -/
theorem numPositive_ofPlanar : (ofPlanar T).numPositive = T.numPositive := by
  refine (Fintype.card_subtype _).trans (congrArg Finset.card (Finset.filter_congr fun c _ => ?_))
  have key : ∀ (f : Fin 4 → Bool) (o : Bool), (∀ i, f (i + 2) = !f i) →
      ((crossingOf f o).1 = true ↔ (if (f 0 == f 1) != o then (1 : ℤ) else -1) = 1) := by decide
  exact key (fun i => T.start (Sum.inr ⟨c, i⟩)) (T.oddOver c) (T.start_opp c)

end Published.Virtual.TangleDiagramSanity

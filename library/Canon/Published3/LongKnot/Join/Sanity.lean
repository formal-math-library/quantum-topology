/-
Tests for the sum of long knot diagrams.
-/
import Canon.Published3.LongKnot.Join
import Canon.Published3.VirtualTangle.Diagram.Sanity
import Canon.Published3.VirtualTangle.Wire.Sanity

/-!
# Tests for the sum of long knot diagrams

* The long knot diagrams form a monoid: the sum is associative, and the straight line is the unit.
* The crossings of a sum are those of the two summands.  An example shows that the strand runs first
  through the first summand, and that the sum of long virtual knot diagrams depends on their order.
-/

namespace Published3.LongKnotDiagram.JoinSanity

open BarNatan VirtualTangleDiagram VirtualTangleDiagram.Sanity VirtualTangleDiagram.WireSanity

/-! ### The monoid of long knot diagrams -/

/-- A wire as a wiring diagram without inputs. -/
def wireOnly : ArcDiagram (Fin 0) (fun _ => 2) 2 := ⟨Sum.map ![1, 0] id, by decide, by decide, 0⟩

/-- A wire as a wiring diagram, whatever one would put into its inputs, is the straight line. -/
theorem isIso_wireOnly (T : Fin 0 → VirtualTangleDiagram 2) :
    IsIso (wire wireOnly T) trivial.toVirtualTangleDiagram := by
  rw [show T = fun _ => trivial.toVirtualTangleDiagram from funext fun i => i.elim0]
  decide

/-- The sum with the straight line behind. -/
theorem isIso_join_trivial (K : LongKnotDiagram) :
    (K.join trivial).IsIso K.toVirtualTangleDiagram := by
  let V : ∀ i : Fin 2, ArcDiagram (Fin (![1, 0] i)) (fun _ => 2) 2 :=
    Fin.cons (ArcDiagram.radial 2) (Fin.cons wireOnly finZeroElim)
  have hV : (inARow.subst V).reindex finSigmaFinEquiv = ArcDiagram.radial 2 :=
    ArcDiagram.eq_of_pair_eq (by decide) (by decide)
  have h : IsIso (wire (ArcDiagram.radial 2) fun _ => K.toVirtualTangleDiagram)
      (wire inARow fun i => wire (V i) fun _ => K.toVirtualTangleDiagram) :=
    hV ▸ isIso_wire_wire inARow V fun _ _ => K.toVirtualTangleDiagram
  refine equivalence_isIso.trans (equivalence_isIso.symm
    (equivalence_isIso.trans h (IsIso.wire _ fun i => ?_))) (isIso_wire_radial _)
  fin_cases i
  exacts [isIso_wire_radial _, isIso_wireOnly _]

/-- The sum with the straight line in front. -/
theorem isIso_trivial_join (K : LongKnotDiagram) :
    (trivial.join K).IsIso K.toVirtualTangleDiagram := by
  let V : ∀ i : Fin 2, ArcDiagram (Fin (![0, 1] i)) (fun _ => 2) 2 :=
    Fin.cons wireOnly (Fin.cons (ArcDiagram.radial 2) finZeroElim)
  have hV : (inARow.subst V).reindex finSigmaFinEquiv = ArcDiagram.radial 2 :=
    ArcDiagram.eq_of_pair_eq (by decide) (by decide)
  have h : IsIso (wire (ArcDiagram.radial 2) fun _ => K.toVirtualTangleDiagram)
      (wire inARow fun i => wire (V i) fun _ => K.toVirtualTangleDiagram) :=
    hV ▸ isIso_wire_wire inARow V fun _ _ => K.toVirtualTangleDiagram
  refine equivalence_isIso.trans (equivalence_isIso.symm
    (equivalence_isIso.trans h (IsIso.wire _ fun i => ?_))) (isIso_wire_radial _)
  fin_cases i
  exacts [isIso_wireOnly _, isIso_wire_radial _]

/-- Three inputs in a row. -/
def threeInARow : ArcDiagram (Fin 3) (fun _ => 2) 2 where
  pair := Sum.elim ![Sum.inr ⟨0, 0⟩, Sum.inr ⟨2, 1⟩]
    fun x => ![![Sum.inl 0, Sum.inr ⟨1, 0⟩], ![Sum.inr ⟨0, 1⟩, Sum.inr ⟨2, 0⟩],
      ![Sum.inr ⟨1, 1⟩, Sum.inl 1]] x.1 x.2
  loops := 0

/-- The sum is associative. -/
theorem isIso_join_assoc (K L M : LongKnotDiagram) :
    ((K.join L).join M).IsIso (K.join (L.join M)).toVirtualTangleDiagram := by
  let T (i : Fin 3) : VirtualTangleDiagram 2 := (![K, L, M] i).toVirtualTangleDiagram
  have h1 : IsIso (wire threeInARow T) ((K.join L).join M).toVirtualTangleDiagram := by
    let V : ∀ i : Fin 2, ArcDiagram (Fin (![2, 1] i)) (fun _ => 2) 2 :=
      Fin.cons inARow (Fin.cons (ArcDiagram.radial 2) finZeroElim)
    let S : ∀ i : Fin 2, Fin (![2, 1] i) → VirtualTangleDiagram 2 :=
      Fin.cons (fun i => (![K, L] i).toVirtualTangleDiagram)
        (Fin.cons (fun _ => M.toVirtualTangleDiagram) finZeroElim)
    have hV : (inARow.subst V).reindex finSigmaFinEquiv = threeInARow :=
      ArcDiagram.eq_of_pair_eq (by decide) (by decide)
    have hS : (fun c => S (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) = T := by
      funext i
      fin_cases i <;> rfl
    have h : IsIso (wire threeInARow T) (wire inARow fun i => wire (V i) (S i)) :=
      hS ▸ hV ▸ isIso_wire_wire inARow V S
    refine equivalence_isIso.trans h (IsIso.wire _ fun i => ?_)
    fin_cases i
    exacts [equivalence_isIso.refl _, isIso_wire_radial _]
  have h2 : IsIso (wire threeInARow T) (K.join (L.join M)).toVirtualTangleDiagram := by
    let V : ∀ i : Fin 2, ArcDiagram (Fin (![1, 2] i)) (fun _ => 2) 2 :=
      Fin.cons (ArcDiagram.radial 2) (Fin.cons inARow finZeroElim)
    let S : ∀ i : Fin 2, Fin (![1, 2] i) → VirtualTangleDiagram 2 :=
      Fin.cons (fun _ => K.toVirtualTangleDiagram)
        (Fin.cons (fun i => (![L, M] i).toVirtualTangleDiagram) finZeroElim)
    have hV : (inARow.subst V).reindex finSigmaFinEquiv = threeInARow :=
      ArcDiagram.eq_of_pair_eq (by decide) (by decide)
    have hS : (fun c => S (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) = T := by
      funext i
      fin_cases i <;> rfl
    have h : IsIso (wire threeInARow T) (wire inARow fun i => wire (V i) (S i)) :=
      hS ▸ hV ▸ isIso_wire_wire inARow V S
    refine equivalence_isIso.trans h (IsIso.wire _ fun i => ?_)
    fin_cases i
    exacts [isIso_wire_radial _, equivalence_isIso.refl _]
  exact equivalence_isIso.trans (equivalence_isIso.symm h1) h2

/-! ### The crossings of a sum -/

/-- The crossings of a sum are those of the two summands. -/
theorem numCrossings_join (K L : LongKnotDiagram) :
    (K.join L).numCrossings = K.numCrossings + L.numCrossings := by
  simp [join, wire]

/-- The number of the crossing that the strand reaches after `n` others, and whether the strand is
over there.  It is `none` when the strand has reached the end. -/
def passage (D : VirtualTangleDiagram 2) (n : ℕ) : Option (ℕ × Bool) :=
  (D.straightOn^[n + 1] (Sum.inl 0)).elim (fun _ => none)
    fun x => some (x.1, D.oddOver x.1 == decide (x.2 = 1 ∨ x.2 = 3))

/-- A kink, at which the strand passes first below if `o` is true and first above if not. -/
def kink (o : Bool) : LongKnotDiagram where
  numCrossings := 1
  arcs := TangleDiagram.tableArcs 2 1 ![2, 5, 0, 4, 3, 1] (by decide) (by decide)
  oddOver := fun _ => o
  skeleton_loops := by
    revert o
    decide +kernel

/-- The strand of a sum runs through the first summand and then through the second. -/
theorem passage_join_kink :
    (fun n : Fin 5 => passage ((kink true).join (kink false)).toVirtualTangleDiagram n) =
      ![some (0, false), some (0, true), some (1, true), some (1, false), none] := by
  decide +kernel

/-- The sum of two long knot diagrams depends on their order. -/
theorem not_isIso_join_comm : ¬ ((kink true).join (kink false)).IsIso
    ((kink false).join (kink true)).toVirtualTangleDiagram := by
  decide +kernel

end Published3.LongKnotDiagram.JoinSanity

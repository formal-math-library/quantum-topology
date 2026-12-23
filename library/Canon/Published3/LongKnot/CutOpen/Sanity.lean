/-
Tests for knot diagrams cut open to long knot diagrams.
-/
import Canon.Published3.LongKnot.CutOpen
import Canon.Published3.VirtualTangle.Diagram.Sanity

/-!
# Tests for knot diagrams cut open

* A knot diagram that is cut open has the same crossings, and it comes back when the two ends are
  joined.
* The cut is on the given arc, and the strand starts at the given side of it.
* Example: the trefoil knot cut open.
-/

namespace Published3.AbstractLinkDiagram.CutOpenSanity

open BarNatan VirtualTangleDiagram VirtualTangleDiagram.Sanity

variable (A : AbstractLinkDiagram) (h : A.IsKnotDiagram) (d : Fin A.numCrossings × ZMod 4)

/-- The crossings stay. -/
theorem numCrossings_cutOpen : (A.cutOpen h d).numCrossings = A.numCrossings := rfl

/-- The arc at the dart `d` is the one that is cut: the end `0` of the long knot leads to `d`, and
the end `1` to the other end of that arc. -/
theorem pair_cutOpen : (A.cutOpen h d).arcs.pair (Sum.inl 0) = Sum.inr ⟨d.1, d.2⟩ ∧
    (A.cutOpen h d).arcs.pair (Sum.inl 1) = Sum.inr ⟨(A.edge d).1, (A.edge d).2⟩ :=
  ⟨rfl, rfl⟩

/-- One input with two points, which are joined around the outside. -/
def closeUp : ArcDiagram (Fin 1) (fun _ => 2) 0 where
  pair := Sum.map id fun x => ⟨x.1, x.2.rev⟩
  loops := 0

/-- When the two ends of a knot diagram that was cut open are joined, the knot diagram comes back.
-/
theorem isIso_closeUp : (wire closeUp fun _ => (A.cutOpen h d).toVirtualTangleDiagram).IsIso
    (closedEquiv.symm A) := by
  let a := ArcDiagram.substArc closeUp fun _ : Fin 1 => A.cutArcs d
  have ha : Function.Involutive a := ArcDiagram.substArc_involutive _ _
  have hb := ArcDiagram.substSeam_involutive (ι := Fin 1) (ks := fun _ => 2) (k := 0)
    (κ := fun _ => Fin A.numCrossings) (ls := fun _ _ => 4)
  let dart (y : Fin A.numCrossings × ZMod 4) : ArcDiagram.SubstEnd (Fin 1) (fun _ => 2) 0
    (fun _ => Fin A.numCrossings) (fun _ _ => 4) := Sum.inr ⟨0, Sum.inr ⟨y.1, y.2⟩⟩
  have hloop : Fintype.card (closeUp.SubstLoop fun _ : Fin 1 => A.cutArcs d) = 0 := by
    refine ClosedCurve.card_eq_zero_of_walk _ _ 3 ?_
    rintro ((q | ⟨i, p⟩) | ⟨i, (p | y)⟩)
    · exact q.elim0
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨0, rfl⟩
  have key (y : Fin A.numCrossings × ZMod 4) :
      through a ArcDiagram.substSeam (dart y) = dart (A.edge y) := by
    have e : a (dart y) = Sum.inr ⟨0, A.cutEnd d y⟩ := rfl
    by_cases h : y = d
    · refine through_eq_of_iterate ha hb rfl 2 ?_ rfl
      rw [e, cutEnd, if_pos h, h]
      rfl
    by_cases h' : y = A.edge d
    · refine through_eq_of_iterate ha hb rfl 2 ?_ rfl
      rw [e, cutEnd, if_neg h, if_pos h', h', A.edge_edge]
      rfl
    · refine through_eq_of_iterate ha hb rfl 0 ?_ rfl
      rw [e, cutEnd, if_neg h, if_neg h']
      rfl
  refine isIso_of_arcs_eq_reindex (closeUp.subst fun _ : Fin 1 => A.cutArcs d) finSigmaFinEquiv
    (Equiv.uniqueSigma _) rfl (ArcDiagram.eq_of_pair_eq ?_ ?_) fun i => ?_
  · rintro (q | ⟨c, p⟩)
    · exact q.elim0
    · exact (congrArg (fun z => ArcDiagram.reindexEnd (Equiv.uniqueSigma _)
        (ArcDiagram.substProj (Sum.inr ⟨⟨0, c⟩, p⟩) z)) (key (c, p))).symm
  · change _ = 0 + ∑ _ : Fin 1, A.loops + Fintype.card _
    rw [hloop]
    simp [closedEquiv]
  · obtain ⟨j, c⟩ := i
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact (congrArg (fun i : Σ _ : Fin 1, Fin A.numCrossings => A.isOver (i.2, 1))
      (finSigmaFinEquiv.symm_apply_apply (⟨0, c⟩ : Σ _ : Fin 1, Fin A.numCrossings))).symm

/-- The trefoil knot. -/
def trefoil : AbstractLinkDiagram where
  numCrossings := 3
  edge x := ![![(1, 3), (1, 2), (2, 1), (2, 0)], ![(2, 3), (2, 2), (0, 1), (0, 0)],
    ![(0, 3), (0, 2), (1, 1), (1, 0)]] x.1 x.2
  isOver x := decide (x.2 = 1 ∨ x.2 = 3)
  loops := 0

/-- The trefoil knot has one component. -/
theorem isKnotDiagram_trefoil : trefoil.IsKnotDiagram :=
  trefoil.isKnotDiagram_of_walk rfl ((0 : Fin 3), 0) (by decide)

/-- The long trefoil knot. -/
def longTrefoil : VirtualTangleDiagram 2 where
  numCrossings := 3
  arcs := TangleDiagram.tableArcs 2 3 ![2, 9, 0, 8, 11, 10, 13, 12, 3, 1, 5, 4, 7, 6] (by decide)
    (by decide)
  oddOver := fun _ => true

/-- The trefoil knot cut open at the arc between the dart `0` of its first crossing and the dart `3`
of its second is the long trefoil knot. -/
theorem cutOpen_trefoil :
    (trefoil.cutOpen isKnotDiagram_trefoil ((0 : Fin 3), 0)).IsIso longTrefoil := by
  decide +kernel

end Published3.AbstractLinkDiagram.CutOpenSanity

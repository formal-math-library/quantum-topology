/-
Knot diagrams cut open to long knot diagrams.
-/
import Canon.Lemmas.Links3.VirtualTangle.StrandWalk
import Canon.Lemmas.Links3.VirtualTangle.Wire
import Canon.Published3.Diagram.AbstractLinkKinds
import Canon.Published3.LongKnot.Diagram

/-!
# Knot diagrams cut open

A closed knot diagram that is cut at a point of an arc becomes the diagram of a long knot.

## Main definitions

* `Published3.AbstractLinkDiagram.cutOpen`: a knot diagram cut open at an arc.
-/

namespace Published3

namespace AbstractLinkDiagram

open BarNatan

variable (A : AbstractLinkDiagram)

/-- The other end of the arc at the dart `y`, when the arc between `d` and `A.edge d` has been cut
into two arcs: one from `d` to the end `0` and one from `A.edge d` to the end `1`. -/
def cutEnd (d y : Fin A.numCrossings × ZMod 4) : ArcEnd (Fin A.numCrossings) (fun _ => 4) 2 :=
  if y = d then Sum.inl 0 else if y = A.edge d then Sum.inl 1
    else Sum.inr ⟨(A.edge y).1, (A.edge y).2⟩

/-- The arcs of a diagram that is cut open between the dart `d` and the other end of its arc. -/
def cutArcs (d : Fin A.numCrossings × ZMod 4) :
    ArcDiagram (Fin A.numCrossings) (fun _ => 4) 2 where
  pair
    | Sum.inl q => Sum.inr ⟨(![d, A.edge d] q).1, (![d, A.edge d] q).2⟩
    | Sum.inr x => A.cutEnd d (x.1, x.2)
  pair_pair := by
    rintro (q | ⟨c, p⟩)
    · fin_cases q
      · exact if_pos rfl
      · exact (if_neg (A.edge_ne d)).trans (if_pos rfl)
    · dsimp only [cutEnd]
      split_ifs with h h'
      · exact congrArg (fun y : Fin A.numCrossings × ZMod 4 =>
          (Sum.inr ⟨y.1, y.2⟩ : ArcEnd (Fin A.numCrossings) (fun _ => 4) 2)) h.symm
      · exact congrArg (fun y : Fin A.numCrossings × ZMod 4 =>
          (Sum.inr ⟨y.1, y.2⟩ : ArcEnd (Fin A.numCrossings) (fun _ => 4) 2)) h'.symm
      · have h1 : A.edge (c, p) ≠ d := fun e => h' (by rw [← e, A.edge_edge])
        have h2 : A.edge (c, p) ≠ A.edge d := fun e =>
          h (by rw [← A.edge_edge (c, p), e, A.edge_edge])
        refine (if_neg h1).trans ((if_neg h2).trans ?_)
        exact congrArg (fun y : Fin A.numCrossings × ZMod 4 =>
          (Sum.inr ⟨y.1, y.2⟩ : ArcEnd (Fin A.numCrossings) (fun _ => 4) 2)) (A.edge_edge (c, p))
  pair_ne := by
    rintro (q | ⟨c, p⟩) h
    · cases h
    · dsimp only [cutEnd] at h
      split_ifs at h
      obtain ⟨h1, h2⟩ := Sigma.mk.inj (Sum.inr_injective h)
      exact A.edge_ne (c, p) (Prod.ext h1 (eq_of_heq h2))
  loops := A.loops

/-- The tangle diagram with two ends that is left when a diagram is cut open between the dart `d`
and the other end of its arc. -/
def cutTangle (d : Fin A.numCrossings × ZMod 4) : VirtualTangleDiagram 2 where
  numCrossings := A.numCrossings
  arcs := A.cutArcs d
  oddOver c := A.isOver (c, 1)

/-- When a knot diagram is cut open, no closed strand is left. -/
theorem skeleton_cutTangle (h : A.IsKnotDiagram) (d : Fin A.numCrossings × ZMod 4) :
    (A.cutTangle d).skeleton.loops = 0 := by
  obtain ⟨h0, -⟩ | ⟨-, hl, h⟩ := h
  · exact (Fin.cast h0 d.1).elim0
  let opp (x : Fin A.numCrossings × ZMod 4) : Fin A.numCrossings × ZMod 4 := (x.1, x.2 + 2)
  have hopp : Function.Involutive opp := fun x =>
    Prod.ext rfl ((by decide : ∀ i : ZMod 4, i + 2 + 2 = i) x.2)
  have hstep (x : Fin A.numCrossings × ZMod 4) :
      (A.cutTangle d).straightOn (Sum.inr ⟨x.1, x.2⟩) = A.cutEnd d (opp x) := rfl
  have hend (x : Fin A.numCrossings × ZMod 4) (hx : opp x = d ∨ opp x = A.edge d) :
      ∃ n q, (A.cutTangle d).straightOn^[n] (Sum.inr ⟨x.1, x.2⟩) = Sum.inl q := by
    by_cases h0 : opp x = d
    · exact ⟨1, 0, (hstep x).trans (if_pos h0)⟩
    · exact ⟨1, 1, (hstep x).trans ((if_neg h0).trans (if_pos (hx.resolve_left h0)))⟩
  have key (i : ℕ) (x : Fin A.numCrossings × ZMod 4)
      (hi : opp ((fun y => A.edge (opp y))^[i] x) = d ∨
        opp ((fun y => A.edge (opp y))^[i] x) = A.edge d) :
      ∃ n q, (A.cutTangle d).straightOn^[n] (Sum.inr ⟨x.1, x.2⟩) = Sum.inl q := by
    induction i generalizing x with
    | zero => exact hend x hi
    | succ i ih =>
      by_cases hx : opp x = d ∨ opp x = A.edge d
      · exact hend x hx
      · obtain ⟨n, q, hn⟩ := ih _ hi
        refine ⟨n + 1, q, (congrArg (A.cutTangle d).straightOn^[n] ?_).trans hn⟩
        exact (hstep x).trans ((if_neg fun h => hx (Or.inl h)).trans
          (if_neg fun h => hx (Or.inr h)))
  refine (VirtualTangleDiagram.skeleton_loops_eq_zero_iff _).2 ⟨hl, ?_⟩
  rintro (q | x)
  · exact ⟨0, q, rfl⟩
  · obtain ⟨i, hi⟩ := exists_iterate_of_eqvGen A.edge_edge hopp (h (x.1, x.2) d)
    exact key i _ hi

/-- **A knot diagram cut open** at an arc between two crossings.  A small piece of the arc is
removed, and what is left is the diagram of a long knot.  The arc is given by its dart `d`: the
strand starts with the piece of the arc that leads to the crossing `d.1`, and it returns along the
other piece of the arc, from the dart `A.edge d`.

See more: garoufalidis-le-asymptotics-colored-jones p.16
Convention: a knot diagram without crossings has no arc between crossings, and is not cut open. -/
def cutOpen (h : A.IsKnotDiagram) (d : Fin A.numCrossings × ZMod 4) : LongKnotDiagram where
  toVirtualTangleDiagram := A.cutTangle d
  skeleton_loops := A.skeleton_cutTangle h d

end AbstractLinkDiagram

end Published3

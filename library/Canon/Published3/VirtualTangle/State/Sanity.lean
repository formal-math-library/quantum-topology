/-
Tests for the components of a resolution of a virtual tangle diagram.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.KhovanovLoops
import Canon.Lemmas.Links3.VirtualTangle.State
import Canon.Published3.VirtualTangle.State

/-!
# Tests for the components of a resolution of a virtual tangle diagram

* For the code of a link diagram the components that meet a crossing are the circles of the state.
* The components that are not closed are the arcs of the resolution: they have exactly two ends,
  which the matching of the state exchanges.
* The closed components are the closed curves of the resolution.
* Examples: the two states of a crossing with four ends, and circles without crossings.
-/

namespace Published3.VirtualTangleDiagram.StateSanity

open BarNatan

variable {k : ℕ}

/-- For the code of a link diagram, two ends of arcs lie on one component exactly when they lie on
one circle of the state. -/
theorem component_ofPD_iff (Q : Diagram.PD) (s : Q.State) (c c' : Fin Q.numCrossings)
    (p p' : Fin 4) :
    (Sum.inl (Quotient.mk _ (Sum.inr ⟨c, p⟩)) :
        StateComponent ⟨Q.numCrossings, ArcDiagram.ofPD Q, Q.oddOver⟩ s) =
      Sum.inl (Quotient.mk _ (Sum.inr ⟨c', p'⟩)) ↔
        Q.dartCircle s (c, p) = Q.dartCircle s (c', p') := by
  rw [Diagram.PD.dartCircle_eq_iff_circleSetoid, Sum.inl_injective.eq_iff, Quotient.eq]
  exact (curveSetoid_iff_sameComponent ⟨Q.numCrossings, ArcDiagram.ofPD Q, Q.oddOver⟩ s
    (Sum.inl (Sum.inr ⟨c, p⟩)) (Sum.inl (Sum.inr ⟨c', p'⟩))).symm.trans
    (ArcDiagram.curveSetoid_ofPD_iff Q s _ _)

/-- A component that is not closed has exactly two ends, which the matching of the state
exchanges. -/
theorem exists_ends {D : VirtualTangleDiagram k} {s : Fin D.numCrossings → Bool}
    {T : D.StateComponent s} (hT : ¬ T.IsClosed) : ∃ q : Fin k, ∀ q' : Fin k,
      Sum.inl (Quotient.mk _ (Sum.inl q')) = T ↔ q' = q ∨ q' = D.stateMatching s q := by
  obtain ⟨q, hq⟩ := not_forall_not.1 hT
  refine ⟨q, fun q' => ?_⟩
  rw [← hq, Sum.inl_injective.eq_iff, eq_comm, Quotient.eq]
  exact D.sameComponent_inl_iff s q q'

/-- The closed components are the closed curves of the resolution. -/
theorem card_closed (D : VirtualTangleDiagram k) (s : Fin D.numCrossings → Bool) :
    Nat.card {T : D.StateComponent s // T.IsClosed} = (D.resolution s).loops :=
  D.card_isClosed s

/-- In the `0`-smoothing of the crossing whose strand from `1` to `3` is over, the ends `0` and `1`
lie on one component, and the ends `2` and `3`; in the `1`-smoothing the ends `1` and `2` do, and
`3` and `0`. -/
theorem component_crossing (b : Bool) (q q' : Fin 4) :
    (Sum.inl (Quotient.mk _ (Sum.inl q)) :
        StateComponent ⟨1, ArcDiagram.radial 4, fun _ => true⟩ fun _ => b) =
      Sum.inl (Quotient.mk _ (Sum.inl q')) ↔
        q' = q ∨ q' = if b then ![3, 2, 1, 0] q else ![1, 0, 3, 2] q := by
  rw [Sum.inl_injective.eq_iff, Quotient.eq]
  refine (sameComponent_inl_iff _ _ q q').trans ?_
  revert b q q'
  decide +kernel

/-- The diagram of `n` circles without crossings. -/
def circles (n : ℕ) : VirtualTangleDiagram 0 where
  numCrossings := 0
  arcs :=
    { pair := id
      pair_pair := fun _ => rfl
      pair_ne := fun x => by
        rcases x with q | ⟨c, -⟩
        exacts [q.elim0, c.elim0]
      loops := n }
  oddOver c := c.elim0

/-- Circles without crossings are components of the resolution. -/
theorem card_circles (n : ℕ) (s : Fin 0 → Bool) :
    Nat.card ((circles n).StateComponent s) = n := by
  have : IsEmpty (Quotient ((circles n).sameComponent s)) := ⟨by
    rintro ⟨q | ⟨c, -⟩⟩
    exacts [q.elim0, c.elim0]⟩
  exact (Nat.card_congr (Equiv.emptySum _ _)).trans (Nat.card_fin n)

end Published3.VirtualTangleDiagram.StateSanity

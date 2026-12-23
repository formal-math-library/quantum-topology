/-
Tests for the relation of lying on one circle of a state of a link diagram.
-/
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.CircleCount
import Canon.Published3.Diagram.SameStateCircle

/-!
# Tests for the relation of lying on one circle of a state

The classes of the relation for states of the Hopf link and of the trefoil; the relation is the
finest one that joins the ends of arcs and the ends joined by the smoothing of a crossing; it tells
which ends lie on one circle of `Diagram.PD.Circle`; and its classes, with the components without
crossings, number the circles of the state.
-/

namespace Published3

namespace SameStateCircleSanity

open Diagram Diagram.Example

instance (D : PD) (s : D.State) : DecidableRel (sameStateCircle D s).r :=
  D.instDecidableRelCircleSetoid s

/-- In the Hopf link, whose over strands end at the odd places of every crossing, the `A`-resolution
joins the place `1` to the place `0` and the `B`-resolution joins it to the place `2`.  Neither
joins opposite ends, although these lie on one component of the link. -/
theorem sameStateCircle_hopf :
    (∀ c, sameStateCircle hopf (fun _ => false) (c, 1) (c, 0) ∧
      ¬ sameStateCircle hopf (fun _ => false) (c, 1) (c, 2)) ∧
    (∀ c, sameStateCircle hopf (fun _ => true) (c, 1) (c, 2) ∧
      ¬ sameStateCircle hopf (fun _ => true) (c, 1) (c, 0)) ∧
    ∀ (b : Bool) c i, ¬ sameStateCircle hopf (fun _ => b) (c, i) (c, i + 2) := by
  decide +kernel

/-- The state of the Hopf link with one crossing smoothed in each way has one circle. -/
theorem sameStateCircle_hopf_mixed :
    ∀ d d', sameStateCircle hopf (fun c => decide (c.1 = 0)) d d' := by
  decide +kernel

/-- In the standard diagram of the left trefoil the state with all crossings resolved as `A` has
three circles, and the one with all crossings resolved as `B` has two. -/
theorem card_quotient_trefoilLeft :
    Nat.card (Quotient (sameStateCircle trefoilLeft fun _ => false)) = 3 ∧
      Nat.card (Quotient (sameStateCircle trefoilLeft fun _ => true)) = 2 := by
  constructor <;> rw [Nat.card_eq_fintype_card] <;> decide +kernel

/-- The relation is the one that the circles of the state induce on the ends. -/
theorem sameStateCircle_iff_dartCircle_eq (D : PD) (s : D.State) (d d' : D.Dart) :
    sameStateCircle D s d d' ↔ D.dartCircle s d = D.dartCircle s d' :=
  (D.dartCircle_eq_iff s d d').symm

/-- The two ends of an arc lie on one circle of every state. -/
theorem sameStateCircle_edge (D : PD) (s : D.State) (d : D.Dart) :
    sameStateCircle D s d (D.edge d) :=
  (sameStateCircle_iff_dartCircle_eq D s _ _).2 (D.dartCircle_edge s d).symm

/-- The two ends of a smoothing arc lie on one circle of the state. -/
theorem sameStateCircle_smooth (D : PD) (s : D.State) (d : D.Dart) :
    sameStateCircle D s d (D.smooth s d) :=
  (sameStateCircle_iff_dartCircle_eq D s _ _).2 (D.dartCircle_smooth s d).symm

/-- The relation is the finest equivalence relation that joins the two ends of each arc and the two
ends of each smoothing arc. -/
theorem sameStateCircle_le (D : PD) (s : D.State) (r : Setoid D.Dart) (he : ∀ d, r d (D.edge d))
    (hs : ∀ d, r d (D.smooth s d)) : sameStateCircle D s ≤ r := by
  intro d d' h
  have h' := (D.circleRel_iff_circleSetoid s d d').1 h
  refine (Setoid.eqvGen_le (s := r) ?_) h'
  rintro x _ (rfl | rfl)
  · exact he x
  · exact hs x

/-- The classes of ends and the components without crossings are together the circles of the
state. -/
theorem card_quotient_add_loops (D : PD) (s : D.State) :
    Nat.card (Quotient (sameStateCircle D s)) + D.loops = D.numCircles s := by
  rw [D.numCircles_eq s, show sameStateCircle D s =
    StateCircles.circleSetoid D.edge (D.smooth s) from
      Setoid.ext (D.circleRel_iff_circleSetoid s)]
  rfl

end SameStateCircleSanity

end Published3

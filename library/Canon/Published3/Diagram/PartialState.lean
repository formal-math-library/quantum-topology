/-
States of a link diagram in which some crossings are kept.
-/
import Canon.Diagram.Basic
import Canon.Lemmas.Diagram.Dart
import Canon.Lemmas.Perm.InvolutionPair
import Mathlib.Data.Fintype.Sum

/-!
# States that keep some of the crossings

The skein relations of the HOMFLY-PT and Kauffman polynomials compare a crossing with its two
smoothings, and the state models that come from them smooth some of the crossings of a diagram and
keep the others.  What is left is again a link diagram: it has components, it can be given an
orientation, and the crossings that were kept have signs, whose sum is the writhe of the state.

## Main definitions

* `Published3.PartialState D`: for each crossing of `D`, one of its two smoothings or the decision
  to keep it.
* `Published3.PartialState.Component`: the components of the link diagram that a state leaves.
* `Published3.PartialState.Orientation`: an orientation of this link diagram.
* `Published3.PartialState.writhe`: its writhe, the sum of the signs of the kept crossings.
-/

namespace Published3

open Diagram

/-- A **state** of the link diagram `D` as it occurs in the state models of the two-variable
polynomials: at every crossing it prescribes one of the two smoothings or leaves the crossing as
it is.  The value `none` keeps the crossing, `some false` replaces it by the `A`-smoothing and
`some true` by the `B`-smoothing.

See more: zhang-gauss-diagram-kauffman p.5
Convention: the two smoothings of a crossing are called `A` and `B`, as for the states of the Kauffman bracket (`Diagram.PD.State`); the source calls them 0 and ∞ with the help of an orientation of the knot. -/
abbrev PartialState (D : PD) : Type := D.Crossing → Option Bool

namespace PartialState

variable {D : PD} (s : PartialState D)

/-- The end of a strand that the state connects with the end `d` at the same crossing: the
opposite one when the crossing is kept, otherwise the one that the smoothing joins with `d`. -/
def connect (d : D.Dart) : D.Dart :=
  (s d.1).elim (D.opp d) fun b => D.smooth (fun _ => b) d

theorem connect_connect (d : D.Dart) : s.connect (s.connect d) = d := by
  rcases h : s d.1 with _ | b
  · have h' : s (D.opp d).1 = none := h
    simp only [connect, h, h', Option.elim_none, D.opp_opp]
  · simp only [connect, h, Option.elim_some, D.smooth_fst, D.smooth_involutive _ d]

/-- Two ends of strands lie on one component of the link diagram that the state leaves when one is
reached from the other by passing along arcs and through crossings as the state prescribes. -/
def componentSetoid : Setoid D.Dart :=
  Relation.EqvGen.setoid fun d d' => d' = D.edge d ∨ d' = s.connect d

instance : DecidableRel s.componentSetoid.r := fun d d' =>
  decidable_of_iff ((Function.Involutive.toPerm s.connect s.connect_connect * D.edgePerm).SameCycle
      d d' ∨ (Function.Involutive.toPerm s.connect s.connect_connect * D.edgePerm).SameCycle d
        (D.edgePerm d'))
    (InvolutionPair.circleRel_iff_eqvGen (e := D.edgePerm)
      (a := Function.Involutive.toPerm s.connect s.connect_connect) D.edge_edge s.connect_connect
      d d')

/-- The **components of a state**: the closed curves into which the diagram turns when the
crossings are smoothed as the state prescribes, every strand running straight on at the crossings
that are kept.  They are the components of the link diagram that the state leaves; when all
crossings are smoothed they are disjoint circles.

See more: zhang-gauss-diagram-kauffman p.5
See more: zhang-gauss-diagram-kauffman p.6
Convention: the smoothings of a crossing are named `A` and `B`, in the source 0 and ∞ by an orientation of the knot; a component that meets crossings of `D`, smoothed ones included, is the class of the ends of strands on it; each closed curve of `D` without crossings is a component of its own. -/
def Component : Type :=
  Quotient s.componentSetoid ⊕ Fin D.loops

instance : DecidableEq s.Component :=
  show DecidableEq (_ ⊕ _) from fun x y =>
    match x, y with
    | Sum.inl a, Sum.inl b => decidable_of_iff (a = b) Sum.inl_injective.eq_iff.symm
    | Sum.inr i, Sum.inr j => decidable_of_iff (i = j) Sum.inr_injective.eq_iff.symm
    | Sum.inl _, Sum.inr _ => isFalse Sum.inl_ne_inr
    | Sum.inr _, Sum.inl _ => isFalse Sum.inr_ne_inl

instance : Fintype s.Component :=
  inferInstanceAs (Fintype (_ ⊕ _))

/-- The component of the state on which the end `d` of a strand lies. -/
def componentOf (d : D.Dart) : s.Component :=
  Sum.inl (Quotient.mk s.componentSetoid d)

/-- An **orientation of a state**: a direction for each of its components.  It is given as for a
link diagram: `out d` tells whether the strand leaves its crossing at the end `d`.  An arc leaves
one of its ends and arrives at the other, and of two ends that the state connects at a crossing one
is a way in and the other a way out.  A diagram with a smoothed crossing is in general oriented in
other ways than the diagram itself.

See more: cdm-vassiliev-book p.21 -/
structure Orientation where
  /-- Whether the strand leaves the crossing at this end. -/
  out : D.Dart → Bool
  /-- An arc leaves exactly one of its two ends. -/
  out_edge : ∀ d, out (D.edge d) = !out d
  /-- A strand that arrives at a crossing leaves it at the end that the state connects. -/
  out_connect : ∀ d, out (s.connect d) = !out d
  /-- The direction of each component without crossings. -/
  loopDir : Fin D.loops → Bool

/-- The **writhe of a state** with an orientation: the sum of the signs of the crossings that the
state keeps.  The sign is `+1` where the direction of the under strand is obtained from that of the
over strand by a counterclockwise quarter turn, and `-1` otherwise, as for `Diagram.PD.sign`.

See more: zhang-gauss-diagram-kauffman p.3
See more: cdm-vassiliev-book p.22 -/
def writhe (o : s.Orientation) : ℤ :=
  ∑ c with s c = none, if (o.out (c, 0) == o.out (c, 1)) != D.oddOver c then 1 else -1

end PartialState

end Published3

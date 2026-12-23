/-
The code of the plane diagram of a tangle in generic position.
-/
import Canon.Tangle.Diagram
import Canon.Tangle.EndWord
import Canon.Tangle.PlanarDiagram

/-!
# Codes of plane diagrams of tangles

A tangle `T` in generic position (`TangleB.HasGenericProjection`) has a plane diagram: its
projection to the `(x, z)`-plane, with the branch in front marked at every crossing.  A code
`P : TangleB.PD a b` is the combinatorial record of such a picture.  This file says when an
oriented code is the record of the diagram of a given tangle.

## Main definition

* `TangleB.PD.Presents P o T`: the code `P` with the orientation `o` is read off the plane diagram
  of the tangle `T`.

The components of a tangle are parametrised, so a tangle is directed and its components are
numbered; a code has no numbering of its components, and its direction is the separate datum `o`.
A statement about undirected diagrams quantifies over `o`.
-/

open Set

namespace TangleB

variable {a b k l : ℕ}

/-- The parametrisation of a component of a tangle: the arc `T.arc i` for `Sum.inl i` and the
closed curve `T.circle j` for `Sum.inr j`. -/
def curve (T : TangleB k l) (x : Fin k ⊕ Fin l) : ℝ → ℝ × ℝ × ℝ :=
  Sum.elim T.arc T.circle x

/-- The parameters `s` and `t` give the same point of the component `x` of a tangle: on an arc
they are equal, and on a closed curve, which has period `1`, they differ by an integer. -/
def SameParam (x : Fin k ⊕ Fin l) (s t : ℝ) : Prop :=
  Sum.elim (fun _ => s = t) (fun _ => ∃ z : ℤ, s - t = z) x

namespace PD

/-- The functions `comp` and `par` place the darts of the code `P` on the tangle `T`: the dart
`d` sits at the point of parameter `par d` of the component `comp d`.  A dart at a crossing is one
of the two ends at that crossing of the branch through its point: the end along which the tangle,
in the direction of its parametrisation, runs out of the crossing if `o.out d` is true, and the
other end otherwise.  The conditions, in the order in which they are written:

* the two darts of a strand through a crossing of `P` sit at the same point, and every dart sits
  at a parameter of `[0, 1]`;
* the darts `(c, 0)` and `(c, 1)` sit at two different points of `T` over one point of the plane;
* the strand through `(c, 1)` is in front at `c` in `P` exactly when the point of `(c, 1)` is in
  front of the point of `(c, 0)`;
* the four darts at `c`, in their order `0`, `1`, `2`, `3`, leave the crossing counterclockwise:
  the projected velocities at `(c, 0)` and `(c, 1)` form a positive pair exactly when these two
  darts are directed alike;
* the crossings of `P` correspond bijectively to the crossings of the diagram of `T`;
* the bottom end points of `P`, in their order, sit at the end points of the arcs of `T` on the
  bottom face, from left to right, the initial point of an arc for a dart with `o.out` true and
  the final point otherwise, and every end point on the bottom face is reached; likewise on the
  top face;
* if the tangle runs out of a crossing, or starts at an end point, along the dart `d`, the first
  crossing or end point that it meets afterwards is the point of the dart `P.edge d`;
* the loops of `P` are as many as the closed components of `T` that pass through no crossing. -/
def IsMarking (P : PD a b) (o : P.Orientation) (T : TangleB k l)
    (comp : P.Dart → Fin k ⊕ Fin l) (par : P.Dart → ℝ) : Prop :=
  (∀ x, comp (Sum.inl (P.opp x)) = comp (Sum.inl x) ∧ par (Sum.inl (P.opp x)) = par (Sum.inl x)) ∧
    (∀ d, par d ∈ Icc (0 : ℝ) 1) ∧
    (∀ c, T.curve (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0))) ≠
        T.curve (comp (Sum.inl (c, 1))) (par (Sum.inl (c, 1))) ∧
      proj (T.curve (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0)))) =
        proj (T.curve (comp (Sum.inl (c, 1))) (par (Sum.inl (c, 1))))) ∧
    (∀ c, P.oddOver c = true ↔
      InFront (T.curve (comp (Sum.inl (c, 1))) (par (Sum.inl (c, 1))))
        (T.curve (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0))))) ∧
    (∀ c, o.out (Sum.inl (c, 0)) = o.out (Sum.inl (c, 1)) ↔
      0 < det2 (proj (deriv (T.curve (comp (Sum.inl (c, 0)))) (par (Sum.inl (c, 0)))))
        (proj (deriv (T.curve (comp (Sum.inl (c, 1)))) (par (Sum.inl (c, 1)))))) ∧
    BijOn (fun c => proj (T.curve (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0))))) univ
      T.crossings ∧
    (∀ i : Fin a, ∃ e : Fin k × Bool, comp (Sum.inr (Sum.inl i)) = Sum.inl e.1 ∧
      par (Sum.inr (Sum.inl i)) = (if e.2 then 1 else 0) ∧
      o.out (Sum.inr (Sum.inl i)) = !e.2 ∧ (T.endPoint e).2.2 = 0) ∧
    StrictMono (fun i : Fin a =>
      (T.curve (comp (Sum.inr (Sum.inl i))) (par (Sum.inr (Sum.inl i)))).1) ∧
    (∀ e, (T.endPoint e).2.2 = 0 → ∃ i : Fin a,
      T.curve (comp (Sum.inr (Sum.inl i))) (par (Sum.inr (Sum.inl i))) = T.endPoint e) ∧
    (∀ i : Fin b, ∃ e : Fin k × Bool, comp (Sum.inr (Sum.inr i)) = Sum.inl e.1 ∧
      par (Sum.inr (Sum.inr i)) = (if e.2 then 1 else 0) ∧
      o.out (Sum.inr (Sum.inr i)) = !e.2 ∧ (T.endPoint e).2.2 = T.height) ∧
    StrictMono (fun i : Fin b =>
      (T.curve (comp (Sum.inr (Sum.inr i))) (par (Sum.inr (Sum.inr i)))).1) ∧
    (∀ e, (T.endPoint e).2.2 = T.height → ∃ i : Fin b,
      T.curve (comp (Sum.inr (Sum.inr i))) (par (Sum.inr (Sum.inr i))) = T.endPoint e) ∧
    (∀ d, o.out d = true → ∃ δ > 0, comp (P.edge d) = comp d ∧
      SameParam (comp d) (par (P.edge d)) (par d + δ) ∧
        ∀ θ ∈ Ioo 0 δ, proj (T.curve (comp d) (par d + θ)) ∉ T.crossings) ∧
    P.loops = Nat.card {j : Fin l // ∀ t, proj (T.circle j t) ∉ T.crossings}

/-- The oriented code `(P, o)` is the code of the plane diagram of the tangle `T`: the tangle is
in generic position; the crossings of `P` are the crossings of its diagram; the four darts at a
crossing are the four ends of the two branches through it, in counterclockwise order; the strand
of `P` in front is the branch with the smaller `y`-coordinate; the bottom and the top end points
of `P` are the end points of the arcs of `T` on the bottom and on the top face, from left to
right; an arc of `P` joins two darts exactly when `T` runs from one to the other without meeting
a crossing in between; `o.out d` tells whether `T`, in the direction of its parametrisation, runs
out of the crossing, or starts at the end point, along the dart `d`; and the loops of `P` count
the closed components of `T` without crossings.

Such a component enters the code only through the number `P.loops`: running it backwards gives a
fixed-end isotopic tangle with the same codes, so the direction bits `o.loopDir` of the loops are
not compared with `T`.

See more: khovanov-functor-valued-tangles p.27
See more: hass-lagarias-pippenger-complexity p.8
Convention: the diagram is seen from negative `y`, with `x` to the right and `z` upwards, which fixes the counterclockwise order of the darts and the branch in front (smaller `y`); the code forgets the numbering of the components and the position and direction of closed components without crossings.
-/
def Presents (P : PD a b) (o : P.Orientation) (T : TangleB k l) : Prop :=
  T.HasGenericProjection ∧
    ∃ (comp : P.Dart → Fin k ⊕ Fin l) (par : P.Dart → ℝ), P.IsMarking o T comp par

end PD

end TangleB

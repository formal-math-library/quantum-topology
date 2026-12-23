import Canon.GaussDiagram.Formula.LongFiniteType
import Canon.Published.Diagram.CurveCrossing
import Canon.Published.GaussDiagram.GaussWord

/-!
# Diagrams of long knots with double points

A long knot with double points is drawn in the plane by projecting it along the vertical direction.
The picture is a smooth plane curve which is the first coordinate axis outside a bounded set and
which crosses itself transversally in finitely many points. At a self-intersection of the picture
either one branch of the knot passes over the other, or the knot itself has a double point. Going
along the knot and writing down the passages through the self-intersections gives the Gauss word of
the diagram.

## Main definitions

* `Published.LongKnot.SingularDiagram`: diagrams of long knots with double points.
* `Published.LongKnot.SingularDiagram.IsProjectionOf`: a diagram is the picture of a long knot with
  double points in space.
* `Published.LongKnot.SingularDiagram.HasGaussWord`: the Gauss word of a diagram.

## See more

* *Finite-type invariants of classical and virtual knots* (2000), Section 4.2, by M. Goussarov,
  M. Polyak and O. Viro
-/

open scoped ContDiff

namespace Published.LongKnot

open GaussDiagram (Letter)

/-- A *diagram of a long knot with double points*: a smooth immersed plane curve which agrees with
the first coordinate axis outside a bounded interval of parameters and whose only singularities are
transversal double points, together with the choice, at some of these points, of the branch that
passes over the other one. The points with a choice are the crossings of the diagram; the others are
the double points of the knot.

See more: cdm-vassiliev-book p.386
See more: cdm-vassiliev-book p.21
Convention: the curve is parametrised, and its ends are those of `t ↦ (t, 0)`; the numbers of crossings and of double points, which are finite, may be zero. -/
structure SingularDiagram where
  /-- The plane curve. -/
  toFun : ℝ → EuclideanSpace ℝ (Fin 2)
  /-- The branch through the first parameter passes over the branch through the second one. -/
  IsOver : ℝ → ℝ → Prop
  /-- The curve is smooth. -/
  contDiff' : ContDiff ℝ ∞ toFun
  /-- The velocity of the curve vanishes nowhere. -/
  deriv_ne_zero' : ∀ t, deriv toFun t ≠ 0
  /-- The two branches through a self-intersection are transversal. -/
  transversal' : ∀ s t, s ≠ t → toFun s = toFun t →
    LinearIndependent ℝ ![deriv toFun s, deriv toFun t]
  /-- There are no triple points. -/
  no_triple' : ∀ s t u, toFun s = toFun t → toFun t = toFun u → s = t ∨ t = u ∨ s = u
  /-- Outside a bounded interval of parameters the curve is the first coordinate axis. -/
  eq_line' : ∃ R : ℝ, ∀ t, R ≤ |t| → toFun t = !₂[t, 0]
  /-- A branch passes over another one only where the curve meets itself. -/
  eq_of_isOver' : ∀ s t, IsOver s t → toFun s = toFun t
  /-- Of two branches at most one passes over the other. -/
  isOver_asymm' : ∀ s t, IsOver s t → ¬ IsOver t s

namespace SingularDiagram

instance : CoeFun SingularDiagram (fun _ => ℝ → EuclideanSpace ℝ (Fin 2)) := ⟨toFun⟩

/-- Two diagrams with the same curve and the same crossings are equal. -/
@[ext] theorem ext {D D' : SingularDiagram} (h : ∀ t, D t = D' t)
    (ho : ∀ s t, D.IsOver s t ↔ D'.IsOver s t) : D = D' := by
  obtain ⟨f, o, _⟩ := D
  obtain ⟨f', o', _⟩ := D'
  obtain rfl : f = f' := funext h
  obtain rfl : o = o' := funext fun s => funext fun t => propext (ho s t)
  rfl

/-- The diagram `D` is the picture of the long knot `K` with double points, seen from above: its
curve is the vertical projection of `K`, and at every crossing the branch that passes over is the
higher one.

See more: cdm-vassiliev-book p.21
Convention: the vertical direction is the third coordinate axis, and the diagram has the parametrisation of the knot. -/
def IsProjectionOf {k : ℕ} (D : SingularDiagram) (K : Knot.SingularLongKnot k) : Prop :=
  (∀ t, D t = Diagram.vertProj (K.toFun t)) ∧
    ∀ s t, D.IsOver s t ↔ Published.Diagram.IsCrossing K.toFun s t

/-- The sign of two transversal directions `u` and `v` in the plane: `1` if `v` points to the left
of `u`, and `-1` if it points to the right. -/
noncomputable def turn (u v : EuclideanSpace ℝ (Fin 2)) : ℤˣ :=
  if 0 < Diagram.planeDet u v then 1 else -1

open Classical in
/-- The letter, with the name `a`, that the diagram `D` has at the parameter `s` of a
self-intersection whose other parameter is `t`: the tail of an arrow for an over passage, the head
of an arrow for an under passage, and otherwise an end of a chord. The sign of an arrow is that of
the direction of the upper branch followed by the direction of the lower one, and the sign of a
chord is that of the direction of the first passage followed by the direction of the second one. -/
noncomputable def letter {ι : Type*} (D : SingularDiagram) (a : ι) (s t : ℝ) : Letter ι :=
  if D.IsOver s t then .tail a (turn (deriv D s) (deriv D t))
  else if D.IsOver t s then .head a (turn (deriv D t) (deriv D s))
  else .chordEnd a (turn (deriv D (min s t)) (deriv D (max s t)))

/-- The word `w` is the *Gauss word* of the diagram `D` of a long knot with double points: the
parameters of the self-intersections of `D` are `θ 0 < θ 1 < …`, one for each letter of `w`; two
letters have the same name exactly when their parameters belong to the same point of the plane; and
each letter says what happens at its parameter. A crossing gives an arrow from its over passage to
its under passage, whose sign is the local writhe of the crossing. A double point of the knot gives
a chord, whose sign is positive exactly when the crossing that arises by lifting the first passage
is positive.

See more: cdm-vassiliev-book p.385
See more: cdm-vassiliev-book p.34
Convention: the Gauss diagram is recorded as a word in the ends of its arrows and chords, from left to right, with any names for the arrows and chords. -/
def HasGaussWord {ι : Type*} (D : SingularDiagram) (w : List (Letter ι)) : Prop :=
  ∃ θ : Fin w.length → ℝ, StrictMono θ ∧ (∀ s, s ∈ Set.range θ ↔ ∃ t, s ≠ t ∧ D s = D t) ∧
    ∀ i j, i ≠ j → (w[i].name = w[j].name ↔ D (θ i) = D (θ j)) ∧
      (D (θ i) = D (θ j) → w[i] = D.letter w[i].name (θ i) (θ j))

end SingularDiagram

end Published.LongKnot

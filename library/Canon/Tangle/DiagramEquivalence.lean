/-
Equivalence of tangle diagrams, after Le–Murakami, The universal Vassiliev–Kontsevich invariant
for framed oriented links, §3, on the tangles in a box of `Canon.Tangle.Basic`.
-/
import Canon.Tangle.Diagram

/-!
# Equivalence of tangle diagrams

A tangle diagram is the projection to the `(x, t)`-plane of a tangle in generic position, with the
branch in front marked at every double point.  Le and Murakami regard tangle diagrams up to the
moves

* (a) an isotopy of the plane that maps every horizontal line `t = const` to itself,
* (b) a rescaling of the plane,
* (c) a translation along the `t`-axis.

As in `Canon.Tangle.Diagram`, a diagram is recorded by a tangle in generic position that projects
to it; the coordinates of space are `(x, y, z)`, so `z` is the coordinate `t` of the source.  The
box of such a tangle has its lower left corner at the origin, so the bottom boundary line of every
diagram is the line `t = 0`: a diagram and its translates along the `t`-axis are recorded by the
same tangle.  The move (c) is therefore the identity on the tangles that record diagrams, and the
moves (a) and (b), the latter with the origin fixed, remain.

## Main definitions

* `TangleB.IsLevelMove`: the move (a).
* `TangleB.IsScalingMove`: the move (b).
* `TangleB.DiagramEquivalent`: equivalence of tangle diagrams.
-/

open Set
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-- The pairs of points that two parametrised tangles have at the same parameter of the same
component: the points `T.arc i t` and `T'.arc i t` for `t` in `[0, 1]`, and the points
`T.circle j t` and `T'.circle j t`. -/
def matchedPoints (T T' : TangleB a c) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {m | (∃ i, ∃ t ∈ Icc (0 : ℝ) 1, m = (T.arc i t, T'.arc i t)) ∨
    ∃ j t, m = (T.circle j t, T'.circle j t)}

/-- `T.IsDiagramImage H T'`: the tangles `T` and `T'` are in generic position, and the plane
diagram of `T'` is the image of the plane diagram of `T` under the map `H` of the plane.  After an
orientation-preserving change of parametrisation of `T'`, every point of `T'` lies over the image
under `H` of the point of the plane below the point of `T` at the same parameter, and a point of
`T` is in front of another one exactly when the same holds for the two points of `T'` at the same
parameters. -/
def IsDiagramImage (H : ℝ × ℝ → ℝ × ℝ) (T T' : TangleB a c) : Prop :=
  T.HasGenericProjection ∧ T'.HasGenericProjection ∧
    ∃ T₀ : TangleB a c, T₀.IsReparam T' ∧
      ∀ m ∈ T.matchedPoints T₀, ∀ m' ∈ T.matchedPoints T₀,
        proj m.2 = H (proj m.1) ∧ (InFront m.1 m'.1 ↔ InFront m.2 m'.2)

/-- `Φ` is an isotopy of the plane through maps that preserve every horizontal line: the maps
`(x, t) ↦ (Φ s (x, t), t)` depend smoothly on `s`, `x` and `t`, the one for `s = 0` is the
identity, and for `0 ≤ s ≤ 1` each of them carries every horizontal line onto itself by an
increasing diffeomorphism `x ↦ Φ s (x, t)` of the line. -/
def IsLevelIsotopy (Φ : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => Φ q.1 q.2) ∧ (∀ p, Φ 0 p = p.1) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, IsIncrDiffeo fun x => Φ s (x, t)

/-- The move (a): the diagram of `T'` is obtained from the diagram of `T` by an isotopy of the
plane that maps every horizontal line to itself.  The two diagrams have the same top boundary
line, and the diagram of `T'` is the image of that of `T` under the last map
`(x, t) ↦ (Φ 1 (x, t), t)` of the isotopy. -/
def IsLevelMove (T T' : TangleB a c) : Prop :=
  T'.height = T.height ∧
    ∃ Φ : ℝ → ℝ × ℝ → ℝ, IsLevelIsotopy Φ ∧ T.IsDiagramImage (fun p => (Φ 1 p, p.2)) T'

/-- The move (b): the diagram of `T'` is obtained from the diagram of `T` by a rescaling of the
plane, the map `(x, t) ↦ (r x, r t)` for a factor `r > 0`, which carries the top boundary line of
the first diagram to that of the second. -/
def IsScalingMove (T T' : TangleB a c) : Prop :=
  ∃ r : ℝ, 0 < r ∧ T'.height = r * T.height ∧ T.IsDiagramImage (fun p => (r * p.1, r * p.2)) T'

/-- Two tangles in generic position have equivalent tangle diagrams: the diagram of the second is
obtained from the diagram of the first by a finite sequence of moves, each of which is an isotopy
of the plane that maps every horizontal line to itself (`TangleB.IsLevelMove`) or a rescaling of
the plane (`TangleB.IsScalingMove`), run forwards or backwards.  A diagram consists of the
projected oriented curve, the branch in front at every double point, and the two boundary lines.
A tangle that is not in generic position has no diagram, and the relation does not hold for it.

See more: le-murakami-universal-vk p.6
See more: le-murakami-universal-vk p.6
Convention: a diagram is recorded by a tangle in generic position in its box, whose lower left corner is the origin; a translate of a diagram along the t-axis is recorded by the same tangle, so move (c) is the identity; rescalings fix the origin; a move may be run backwards.
-/
def DiagramEquivalent (T T' : TangleB a c) : Prop :=
  T.HasGenericProjection ∧
    Relation.EqvGen (fun S S' : TangleB a c => S.IsLevelMove S' ∨ S.IsScalingMove S') T T'

end TangleB

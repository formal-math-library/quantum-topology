/-
Tangles in a box, after Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev knot invariants, §1.7.1,
with the skeleton presented as in Etingof–Gelaki–Nikshych–Ostrik, Example 2.3.14.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Order.Interval.Set.Basic

/-!
# Tangles in a box

A parametrised tangle is a smooth embedding of a compact oriented one-dimensional manifold into a
box `[0, w] × [-1, 1] × [0, h]` in `ℝ³`. Its boundary points lie in the plane `y = 0` on the open
top and bottom faces of the box, and all its other points lie in the open box.

The manifold is the disjoint union of `a` intervals `[0, 1]` and `c` circles `ℝ/ℤ`. The numbers
`a` and `c` are parameters of the type, and the components of a tangle are the curves `arc i` for
`i : Fin a`, restricted to `[0, 1]`, and the `1`-periodic curves `circle j` for `j : Fin c`.

## Main definitions

* `TangleB a c`: the parametrised tangles with `a` interval components and `c` circle components.
* `TangleB.carrier`: the image of a tangle, a subset of `ℝ³`.
* `TangleB.openBox`, `TangleB.endLines`: the open box, and the two open segments on its top and
  bottom faces that contain the end points of the interval components.

## See more

* S. Chmutov, S. Duzhin, J. Mostovoy, *Introduction to Vassiliev knot invariants*, §1.7.1
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*, Example 2.3.14
-/

open Set
open scoped ContDiff

/-- The open box `(0, w) × (-1, 1) × (0, h)` in `ℝ³`, with coordinates `(x, y, z)`. -/
def TangleB.openBox (w h : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < w ∧ -1 < p.2.1 ∧ p.2.1 < 1 ∧ 0 < p.2.2 ∧ p.2.2 < h}

/-- The two open segments in which the plane `y = 0` meets the open bottom face `z = 0` and the
open top face `z = h` of the box `[0, w] × [-1, 1] × [0, h]`. -/
def TangleB.endLines (w h : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < w ∧ p.2.1 = 0 ∧ (p.2.2 = 0 ∨ p.2.2 = h)}

/-- A (parametrised) tangle with `a` interval components and `c` circle components: a smooth
embedding of a compact oriented one-dimensional manifold into a box in `ℝ³`, sending the boundary
points into the plane `y = 0` on the open top and bottom faces and all other points into the open
box.

The box is `[0, width] × [-1, 1] × [0, height]` with coordinates `(x, y, z)`, so `z` is the
height. The manifold is the disjoint union of `a` intervals `[0, 1]` and `c` circles `ℝ/ℤ`, each
oriented by the increasing parameter; both numbers may be zero. The `i`-th interval is embedded
by the restriction of `arc i` to `[0, 1]` and the `j`-th circle by the `1`-periodic map
`circle j`. An injective immersion of a compact manifold is an embedding, which is how the
embedding condition is stated.

See more: cdm-vassiliev-book p.28
See more: egno-tensor-categories p.46
Convention: interior points in the open box, end points on the open top and bottom faces; the manifold is `a` unit intervals and `c` circles `ℝ/ℤ`, oriented by the increasing parameter; circle maps have period 1 on `ℝ`, interval maps restrict smooth maps on `ℝ`; the box's lower left corner is the origin.
-/
structure TangleB (a c : ℕ) where
  /-- The width `w > 0` of the box. -/
  width : ℝ
  /-- The height `h > 0` of the box. -/
  height : ℝ
  width_pos : 0 < width
  height_pos : 0 < height
  /-- The interval components; only the restriction of `arc i` to `[0, 1]` matters. -/
  arc : Fin a → ℝ → ℝ × ℝ × ℝ
  /-- The circle components, as `1`-periodic maps. -/
  circle : Fin c → ℝ → ℝ × ℝ × ℝ
  arc_contDiff : ∀ i, ContDiff ℝ ∞ (arc i)
  circle_contDiff : ∀ j, ContDiff ℝ ∞ (circle j)
  circle_periodic : ∀ j, Function.Periodic (circle j) 1
  arc_deriv_ne_zero : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (arc i) t ≠ 0
  circle_deriv_ne_zero : ∀ j t, deriv (circle j) t ≠ 0
  arc_injective : ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
    arc i t = arc i' t' → i = i' ∧ t = t'
  circle_injective : ∀ j j', ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1,
    circle j t = circle j' t' → j = j' ∧ t = t'
  arc_ne_circle : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t', arc i t ≠ circle j t'
  arc_mem_openBox : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, arc i t ∈ TangleB.openBox width height
  circle_mem_openBox : ∀ j t, circle j t ∈ TangleB.openBox width height
  arc_zero_mem : ∀ i, arc i 0 ∈ TangleB.endLines width height
  arc_one_mem : ∀ i, arc i 1 ∈ TangleB.endLines width height

namespace TangleB

variable {a c : ℕ}

/-- The image of a parametrised tangle, that is, the underlying unoriented tangle: the union of
the arcs `arc i '' [0, 1]` and of the closed curves `range (circle j)`.

See more: cdm-vassiliev-book p.28
-/
def carrier (T : TangleB a c) : Set (ℝ × ℝ × ℝ) :=
  (⋃ i, T.arc i '' Icc (0 : ℝ) 1) ∪ ⋃ j, range (T.circle j)

end TangleB

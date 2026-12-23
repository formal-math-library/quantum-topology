/-
Tracing a normal curve through a triangulated surface, from its corner numbers.
-/
import Mathlib.Data.Fin.Basic

/-!
# Tracing normal curves

A normal curve, possibly with many components, meets a triangle in arcs that run from one side to
another one, so that each of them cuts off a corner.  Up to isotopy the curve is given by its corner
numbers, the numbers of arcs that cut off each corner.  They tell in which points the curve meets
the sides and which of these points are joined by an arc, and so the curve can be followed from
triangle to triangle.

The corners of a triangle are the elements of `Fin 3`, in counterclockwise order, and the side `k`
runs from the corner `k` to the corner `k + 1`.  The points of the curve on a side are numbered from
`0` on, in this direction.

## Main definitions

* `Published2.NormalCurve.sideNumber c k`: the number of points on the side `k`.
* `Published2.NormalCurve.IsArc c p q`: the points `p` and `q` are the ends of one arc.
* `Published2.NormalCurve.IsStep side c p q`: the curve that enters a triangle at `p` enters the
  next one at `q`.
-/

namespace Published2.NormalCurve

/-- The number of points in which a normal curve meets the side `k` of a triangle, where `c v` is
the number of its arcs that cut off the corner `v`: the sum of the corner numbers at the two ends of
the side.

See more: moon-wong-roger-yang-skein p.15
Convention: the side `k` joins the corners `k` and `k + 1`, where the source names a side after the opposite corner. -/
def sideNumber (c : Fin 3 → ℕ) (k : Fin 3) : ℕ :=
  c k + c (k + 1)

/-- The points `p` and `q` on the sides of a triangle are joined by an arc of the normal curve with
the corner numbers `c`.  Here `(k, x)` is the point number `x` on the side `k`.

The arcs that cut off the corner `v` join the first `c v` points of the side `v`, which starts at
`v`, to the last `c v` points of the side `v + 2`, which ends at `v`, in the opposite order.

See more: lackenby-algorithms-3-manifold-theory p.21 -/
def IsArc (c : Fin 3 → ℕ) (p q : Fin 3 × ℕ) : Prop :=
  ∃ v, ∃ x < c v, ∃ y, x + y + 1 = sideNumber c (v + 2) ∧
    (p = (v, x) ∧ q = (v + 2, y) ∨ p = (v + 2, y) ∧ q = (v, x))

/-- One step of **tracing a normal curve**.  The surface consists of triangles, indexed by `F`,
whose sides are glued, with opposite directions, when they have the same label under `side`; and
`c f` are the corner numbers of the curve in the triangle `f`.  A triple `(f, k, x)` is the point
number `x` on the side `k` of the triangle `f`.  If the curve enters a triangle at the point `p`, it
leaves the triangle at the other end of the arc that starts there, and enters the next triangle at
`q`.

See more: standard notion (Erickson and Nayyeri, Tracing compressed curves in triangulated surfaces)
See more: lackenby-algorithms-3-manifold-theory p.21
Convention: Lackenby has the faces of a triangulated 3-manifold and the relation of lying on one arc; here the faces are those of a surface and the direction in which the curve is traced is kept. -/
def IsStep {F E : Type*} (side : F → Fin 3 → E) (c : F → Fin 3 → ℕ) (p q : F × Fin 3 × ℕ) : Prop :=
  ∃ k x, IsArc (c p.1) p.2 (k, x) ∧
    (p.1, k) ≠ (q.1, q.2.1) ∧ side p.1 k = side q.1 q.2.1 ∧
    x + q.2.2 + 1 = sideNumber (c p.1) k

end Published2.NormalCurve

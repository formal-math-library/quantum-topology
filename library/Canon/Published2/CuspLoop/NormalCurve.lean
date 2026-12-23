/-
Normal curves on the cusps of an ideal triangulation.
-/
import Canon.KnotResurgence.CuspLoop

/-!
# Normal curves

A cusp loop (`TuraevViro.GluedTetrahedra.CuspLoop`) is a list of triangles of the cusp triangulation
and of corners which are cut off in them.  A normal curve with this list is an actual simple closed
curve on the cusp: it crosses the triangles one after the other, each along a chord between two
sides.

## Main definitions

* `Published2.CuspLoop.NormalCurve L`: the normal curves that run through the triangles of the cusp
  loop `L` and cut off its corners.
-/

namespace Published2.CuspLoop

open TuraevViro GluedTetrahedra

/-- A **normal curve** of the cusp loop `L`: a simple closed curve on the cusp that crosses the
triangles of `L` one after the other.  In each triangle it runs straight from a point inside the
side where it enters to a point inside the side where it leaves, and so cuts off the corner between
these two sides.

The curve comes with these points, given by their distances from the corner that is cut off, in
units of the length of the side.

See more: purcell-hyperbolic-knot-theory p.327
See more: ghrs-1-efficient-triangulations p.26
Convention: the curve is simple, parametrised, with equal times in the triangles, and straight in each of them, which an isotopy that keeps the sides always achieves. -/
structure NormalCurve {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    (L : T.CuspLoop) where
  /-- The point where the curve starts and ends. -/
  start : M
  /-- The curve. -/
  path : Path start start
  /-- The curve does not meet itself. -/
  injOn_path : Set.InjOn path {s | (s : ℝ) < 1}
  /-- The points where the curve enters the triangles. -/
  entry : Fin (L.n + 1) → Set.Ioo (0 : ℝ) 1
  /-- The points where the curve leaves the triangles. -/
  exit : Fin (L.n + 1) → Set.Ioo (0 : ℝ) 1
  /-- In each triangle the curve is the chord between these two points. -/
  path_eq (i : Fin (L.n + 1)) (s : unitInterval) :
    path.extend (((i : ℕ) + (s : ℝ)) / (L.n + 1)) =
      T.homeo (Quot.mk _ ⟨(L.step i).1, ⟨CuspLoop.chordPoint (L.step i).2 (entry i) (exit i) s,
        CuspLoop.chordPoint_mem _ _ _ s _⟩⟩)

end Published2.CuspLoop

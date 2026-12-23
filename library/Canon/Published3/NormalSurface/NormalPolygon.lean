/-
Discs in a tetrahedron that are bounded by normal curves.
-/
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Normal polygons

A normal arc crosses a face of a tetrahedron from one edge to another, and a normal curve is a
closed curve made of normal arcs.  The pieces of normal and almost normal surfaces that are discs
are bounded by normal curves.

## Main definition

* `Published3.NormalSurface.IsNormalPolygon n D`: a disc bounded by a normal curve of length `n`.
-/

namespace Published3.NormalSurface

open Set Metric Topology
open scoped Real

/-- The subset `D` of the tetrahedron is a properly embedded disc that is bounded by a **normal
curve of length** `n`, that is, a curve made of `n` normal arcs.  Such a disc is a normal triangle
if `n` is three, a normal quadrilateral if `n` is four, and an octagon if `n` is eight.

See more: schleimer-sphere-recognition-lies p.6
Convention: the embedding is only continuous; the arc `l` is the image of the `l`-th of `n` equal arcs of the unit circle and lies in the face opposite the vertex `face l`; its ends lie on different edges since three arcs in a row lie in three faces. -/
def IsNormalPolygon (n : ℕ) [NeZero n] (D : Set (stdSimplex ℝ (Fin 4))) : Prop :=
  ∃ (f : closedBall (0 : ℂ) 1 → stdSimplex ℝ (Fin 4)) (face : Fin n → Fin 4),
    IsEmbedding f ∧ range f = D ∧
      (∀ z i, (f z : Fin 4 → ℝ) i = 0 ↔ ∃ l, face l = i ∧ ∃ s ∈ Icc (0 : ℝ) 1,
        (z : ℂ) = Circle.exp (2 * π * (l + s) / n)) ∧
      ∀ l, [face l, face (l + 1), face (l + 2)].Nodup

end Published3.NormalSurface

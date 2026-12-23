/-
Moving surface-knots whose projections are generic as a one-parameter family.
-/
import Canon.SurfaceKnot.RosemanMove

/-!
# Generic one-parameter families of surface-knots

When a surface-knot moves, its projection to `ℝ³` cannot be kept in general position all the time.
In a generic movement it fails to be so at isolated times only, each time over one point, where the
diagram changes by a Roseman move.

## Main definitions

* `Published2.SurfaceDiagram.IsGenericAt K t`: the movement `K` is generic at the time `t`.
-/

open scoped Manifold ContDiff

namespace Published2.SurfaceDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]

/-- The moving surface-knot `K s` is *generic at the time `t`* as a one-parameter family: at this
time its projection is in general position, or it is so over all points of `ℝ³` except one, and over
this point one of the seven Roseman moves happens at the time `t`.

See more: standard notion (Roseman, Reidemeister-type moves for surfaces in four-dimensional space)
See more: cjkls-quandle-cohomology-state p.10
Convention: two moves do not happen at the same time; `SurfaceKnot.HasEvent` is about the time `1/2`, so the time is shifted. -/
def IsGenericAt (K : ℝ → SurfaceKnot M) (t : ℝ) : Prop :=
  (K t).HasGenericProjection ∨
    ∃ (T : SurfaceKnot.RosemanMoveType) (x : EuclideanSpace ℝ (Fin 3)),
      SurfaceKnot.HasEvent (fun s => K (s + (t - 1 / 2))) T x ∧ ∀ y, y ≠ x → (K t).IsGenericOver y

end Published2.SurfaceDiagram

/-
Gluing two smooth manifolds along a common boundary piece by means of collars.
-/
import Canon.Lemmas.Links2.CollarGluing.PieceMap

/-!
# Gluing two manifolds along collars

Let `X` and `X'` be smooth manifolds, possibly with boundary and corners, and let the manifold
`Y` be a face of both.  The space `X ∪_Y X'`, in which the two copies of `Y` are identified, is a
topological manifold.  It has no preferred smooth structure, but a collar `[0, ∞) × Y → X` and a
collar `[0, ∞) × Y → X'` determine one: the two collars fit together to a two-sided collar
`ℝ × Y → X ∪_Y X'`, which is then smooth across `Y`.

## Main definitions

* `Published2.CollarGluing I J X X' Y`: the gluing data, a collar of `Y` in `X` and one in `X'`.
* `Published2.CollarGluing.Space`: the glued space `X ∪_Y X'`.
* `Published2.CollarGluing.instChartedSpace`: its smooth structure.

The inclusions of `X` and `X'`, the two-sided collar and their smoothness are in
`Canon.Lemmas.Links2.CollarGluing.Basic`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']

/-- The data for **gluing two smooth manifolds `X` and `X'` along a common boundary piece `Y`**:
a collar of `Y` in `X` and a collar of `Y` in `X'`.  A collar is an injective local
diffeomorphism from the half-open cylinder `[0, ∞) × Y` onto an open subset, whose end
`{0} × Y` has a closed image; this image is then a face of the manifold, with its collar.

See more: schommer-pries-thesis-2d-extended-tqft p.204 -/
structure CollarGluing (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (X X' Y : Type*) [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    [TopologicalSpace X'] [ChartedSpace H X'] [IsManifold I ∞ X']
    [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y] where
  /-- The collar of `Y` in `X`. -/
  left : EuclideanHalfSpace 1 × Y → X
  /-- The collar of `Y` in `X'`. -/
  right : EuclideanHalfSpace 1 × Y → X'
  isLocalDiffeomorph_left : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ left
  isLocalDiffeomorph_right : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ right
  injective_left : Function.Injective left
  injective_right : Function.Injective right
  /-- The copy of `Y` in `X` is closed. -/
  isClosed_left : IsClosed (range fun y => left (0, y))
  /-- The copy of `Y` in `X'` is closed. -/
  isClosed_right : IsClosed (range fun y => right (0, y))

namespace CollarGluing

variable {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {X X' Y : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [TopologicalSpace X'] [ChartedSpace H X'] [IsManifold I ∞ X']
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]

/-- The glued space `X ∪_Y X'`: the disjoint union of `X` and `X'` in which, for every point `y`
of `Y`, the end point `left (0, y)` of the collar of `X` is identified with the end point
`right (0, y)` of the collar of `X'`.

See more: schommer-pries-thesis-2d-extended-tqft p.204 -/
def Space (c : CollarGluing I J X X' Y) : Type _ :=
  GluedSpace (fun y => c.left (0, y)) (fun y => c.right (0, y))

/-- The glued space has the quotient topology of the disjoint union of `X` and `X'`. -/
instance instTopologicalSpace (c : CollarGluing I J X X' Y) : TopologicalSpace c.Space :=
  inferInstanceAs (TopologicalSpace (GluedSpace _ _))

/-- The smooth structure of the glued space `X ∪_Y X'` determined by the two collars: it is
compatible with the smooth structures of `X` and `X'`, which minus `Y` are open submanifolds, and
the two-sided collar `ℝ × Y → X ∪_Y X'` made of the collar of `X`, run backwards, and the collar
of `X'` is a diffeomorphism onto an open subset.

Its charts are those of `X` and `X'` away from `Y`, and those of the open collar of `X` after it
has been pushed across `Y` along the two-sided collar.

See more: schommer-pries-thesis-2d-extended-tqft p.204
See more: schommer-pries-thesis-2d-extended-tqft p.205 -/
instance instChartedSpace (c : CollarGluing I J X X' Y) : ChartedSpace H c.Space :=
  CollarPieces.gluedChartedSpace
    (CollarPieces.isClosedEmbedding_end c.isLocalDiffeomorph_left c.injective_left c.isClosed_left)
    (CollarPieces.isClosedEmbedding_end c.isLocalDiffeomorph_right c.injective_right
      c.isClosed_right)
    c.isLocalDiffeomorph_left c.injective_left c.isLocalDiffeomorph_right c.injective_right
    (fun _ => by rw [CollarPieces.halfLineMk_zero]) (fun _ => by rw [CollarPieces.halfLineMk_zero])

/-- The glued space is a smooth manifold. -/
instance instIsManifold (c : CollarGluing I J X X' Y) : IsManifold I ∞ c.Space :=
  CollarPieces.isManifold_gluedChartedSpace _ _ _ _ _ _ _ _

end CollarGluing

end Published2

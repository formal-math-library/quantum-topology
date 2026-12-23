/-
The search for an almost normal sphere among the fundamental surfaces.
-/
import Canon.NormalSurface.Gluing
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The search for an almost normal sphere

If a triangulation of the 3-sphere has no normal spheres but the links of its vertices, it contains
an almost normal sphere, and also a fundamental one.  There are only finitely many fundamental
surfaces, and they can be listed.

## Main definitions

* `Published3.NormalSurface.IsAlmostNormalSphere g S`: the surface `S` is an almost normal sphere.
* `Published3.NormalSurface.HasFundamentalSphere g`: the search finds a fundamental almost normal
  sphere.
-/

namespace Published3.NormalSurface

variable {τ : Type*}

/-- The subset `S` of the space of the triangulation `g` is an **almost normal 2-sphere**: it is
homeomorphic to the 2-sphere, and it meets the tetrahedra in triangles and squares, except that in
one tetrahedron there is also an octagon.

See more: scharlemann-thin-position p.34
See more: schleimer-sphere-recognition-lies p.9; lackenby-algorithms-3-manifold-theory p.34
Convention: the almost normal piece is an octagon, not a tubed piece. -/
def IsAlmostNormalSphere (g : TetrahedralGluing τ) (S : Set g.space) : Prop :=
  g.IsOctagonalAlmostNormalSurface S ∧
    Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The **search for an almost normal sphere** in the triangulated 3-manifold `g` is successful:
there is a fundamental almost normal 2-sphere `S`.  This means that `S` is not the Haken sum of an
almost normal surface `F` and a nonempty normal surface `G`, which would have together as many
pieces of each type as `S`; the octagon of `F` would be of the same type as that of `S`.

See more: schleimer-sphere-recognition-lies p.8; schleimer-sphere-recognition-lies p.9
Convention: the almost normal piece is an octagon, not a tubed piece; defined for every gluing of tetrahedra. -/
def HasFundamentalSphere (g : TetrahedralGluing τ) : Prop :=
  ∃ (S : Set g.space) (x : τ × Fin 10 → ℕ), IsAlmostNormalSphere g S ∧ g.HasPieceCoordinates S x ∧
    ∀ (F G : Set g.space) (y z : τ × Fin 10 → ℕ), g.IsOctagonalAlmostNormalSurface F →
      g.IsNormalSurface G → G.Nonempty → g.HasPieceCoordinates F y → g.HasPieceCoordinates G z →
        x ≠ y + z

end Published3.NormalSurface

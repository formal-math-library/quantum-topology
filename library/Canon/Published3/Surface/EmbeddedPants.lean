/-
Pairs of pants embedded in an oriented surface.
-/
import Canon.GoldmanTuraev.PlanarSurface
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Embedded pairs of pants

A pair of pants is a closed disc without two open discs, the closures of which are disjoint and lie
in the interior of the disc.  We parametrise the pairs of pants in an oriented surface by such a
part of the plane with round holes, a `GoldmanTuraev.PlanarSurface 2`.

## Main definitions

* `Published3.IsEmbeddedPants P o f`: the map `f` embeds the pair of pants `P` in the surface.
-/

open scoped Manifold ContDiff

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- The map `f` is an **embedded pair of pants** in the surface `M` with the orientation `o`: on the
pair of pants `P` in the plane, a closed disc without two open discs, `f` is continuous and
injective, and at every point of the interior of `P` it is a local diffeomorphism which preserves
the orientation.

See more: ozsvath-szabo-holomorphic-disks p.5
Convention: the pair of pants is parametrised by a disc of the plane with two round holes and has the orientation of the surface; smoothness is asked in its interior alone, and the values of `f` outside `P` are not used. -/
def IsEmbeddedPants (P : GoldmanTuraev.PlanarSurface 2) (o : Manifold.Orientation I M)
    (f : EuclideanSpace ℝ (Fin 2) → M) : Prop :=
  ContinuousOn f P.carrier ∧ Set.InjOn f P.carrier ∧
    ∀ x ∈ P.openPart, IsLocalDiffeomorphAt (𝓡 2) I ∞ f x ∧
      (Manifold.Orientation.euclidean 2).PreservesAt o f x

end Published3

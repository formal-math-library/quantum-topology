/-
Atoroidal 3-manifolds, in the sense of embedded tori.
-/
import Canon.Manifold3.BoundaryParallel
import Canon.Manifold3.Incompressible

/-!
# Geometrically atoroidal 3-manifolds

A 3-manifold is atoroidal if its incompressible tori are parallel to the boundary.  For embedded
tori this is the geometric notion; the one for all maps of tori, `Manifold3.IsAtoroidal`, is
stronger for some Seifert fibred manifolds.

## Main definitions

* `Published3.IsGeometricallyAtoroidal M`: every incompressible torus embedded in `M` is boundary
  parallel.
-/

namespace Published3

/-- The 3-manifold `M` is **geometrically atoroidal**: every incompressible torus embedded in `M` is
parallel to the boundary.  The torus is the middle level of an embedded product `(S¹ × S¹) × ℝ`, as
every tame torus inside an orientable 3-manifold is, and it is incompressible if its fundamental
group injects into that of `M`.

See more: lackenby-certification-knottedness p.16
See more: ghrs-1-efficient-triangulations p.4
Convention: incompressible is read on fundamental groups; the source's `M` is compact and orientable, and for other spaces nothing is said of the ends. -/
def IsGeometricallyAtoroidal (M : Type*) [TopologicalSpace M] : Prop :=
  ∀ c : (Circle × Circle) × ℝ → M, Topology.IsOpenEmbedding c →
    Manifold3.IsPi1Injective (c '' {p | p.2 = 0}) →
    Manifold3.IsBoundaryParallel (c '' {p | p.2 = 0})

end Published3

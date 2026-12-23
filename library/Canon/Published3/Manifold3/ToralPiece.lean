/-
Irreducible 3-manifolds whose boundary consists of incompressible tori.
-/
import Canon.Manifold3.Incompressible
import Canon.Manifold3.Irreducible
import Canon.Manifold3.ToroidalBoundary
import Canon.TopManifold.Orientation

/-!
# Toral pieces

A compact, orientable, irreducible 3-manifold with incompressible boundary tori can be cut along
further incompressible tori, its JSJ tori, and every piece is again a 3-manifold of this kind.

## Main definitions

* `Published3.IsToralPiece M`: `M` is a compact, connected, orientable, irreducible 3-manifold, and
  its boundary is a collection of incompressible tori.
-/

namespace Published3

/-- The space `M` is a **toral piece**: a compact, connected, orientable, irreducible 3-manifold
whose boundary is a possibly empty collection of incompressible tori.  A boundary torus is
incompressible if its fundamental group injects into that of `M`; no disc of `M` then bounds an
essential curve of the torus.  So the 3-sphere and the thickened torus `(S¹ × S¹) × [0, 1]` are
toral pieces, and the solid torus is not.

See more: coward-lackenby-upper-bound p.25
See more: afw-3-manifold-groups p.8
Convention: `M` is connected; incompressible is read on fundamental groups.
-/
def IsToralPiece (M : Type*) [TopologicalSpace M] : Prop :=
  CompactSpace M ∧ ConnectedSpace M ∧ TopManifold.IsTopologicalManifold 3 M ∧
    Nonempty (TopManifold.Orientation 3 M) ∧ Manifold3.IsIrreducible M ∧
    Manifold3.HasToroidalBoundary M ∧ Manifold3.IsPi1Injective (TopManifold.boundary 3 M)

end Published3

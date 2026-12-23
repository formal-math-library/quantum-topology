/-
The geometric pieces of a 3-manifold that is cut along tori.
-/
import Canon.Hyperbolic.Manifold
import Canon.Manifold3.SeifertFibred
import Canon.TopManifold.Boundary
import Mathlib.Topology.Connected.Basic

/-!
# Geometric pieces of a 3-manifold

The geometrization theorem cuts a 3-manifold along tori into pieces, the connected components of
the complement of the tori, and each piece is Seifert fibred or hyperbolic.  A piece is hyperbolic
when its interior carries a complete hyperbolic structure.

## Main definitions

* `Published3.Manifold3.IsGeometricPiece P`: the piece `P` is Seifert fibred or hyperbolic.
* `Published3.Manifold3.HasFiniteVolumePieces A`: cut along `A`, the manifold has only pieces that
  are Seifert fibred or hyperbolic of finite volume.
-/

namespace Published3.Manifold3

open _root_.Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- The subset `P` of the 3-manifold `M`, which is meant to be a connected component of the
complement of a family of tori, is a **geometric piece**: it admits a Seifert fibration, or it is
hyperbolic, which means that its interior, the part of `P` off the boundary of `M`, carries a
complete hyperbolic structure.

See more: detcherry-kalfagianni-gromov-norm p.6
See more: afw-3-manifold-groups p.11
Convention: the volume of the hyperbolic structure may be infinite, as in the second source's definition of a hyperbolic manifold. -/
def IsGeometricPiece (P : Set M) : Prop :=
  Nonempty (SeifertFibration P) ∨
    Nonempty (Hyperbolic.CompleteStructure ↥(P \ TopManifold.boundary 3 M))

/-- Every connected component of the complement of the subset `A` of the 3-manifold `M`, which is
meant to be a union of tori, is Seifert fibred or hyperbolic of finite volume: a component `P` that
admits no Seifert fibration has an interior, the part of `P` off the boundary of `M`, that carries a
complete hyperbolic structure of finite volume.

See more: afw-3-manifold-groups p.13
See more: afw-3-manifold-groups p.12
Convention: a hyperbolic manifold has finite volume, as the second page agrees. -/
def HasFiniteVolumePieces (A : Set M) : Prop :=
  ∀ x ∉ A, Nonempty (SeifertFibration (connectedComponentIn Aᶜ x)) ∨
    ∃ S : Hyperbolic.CompleteStructure ↥(connectedComponentIn Aᶜ x \ TopManifold.boundary 3 M),
      S.volume ≠ ⊤

end Published3.Manifold3

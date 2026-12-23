/-
Punctured bordered surfaces: compact oriented surfaces with boundary minus finitely many points.
-/
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.Connected.Basic

/-!
# Punctured bordered surfaces

The surfaces on which stated skein algebras and quantum traces live are obtained from a compact
oriented surface with boundary by removing finitely many points, at least one in all and at
least one on each component of the boundary.  The components of what is left of the boundary
are the boundary edges.

## Main definitions

* `Surface.IsPuncturedBordered o`: the oriented surface `(S, o)` is a compact oriented surface
  with boundary minus a finite non-empty set of points that meets every component of the
  boundary.
-/

open scoped Manifold ContDiff

universe u

namespace Surface

/-- The smooth surface `S` with the orientation `o` is a *punctured bordered surface*: it is
`K ∖ P` for a compact Hausdorff smooth oriented surface `K`, with or without boundary, and a
finite non-empty set `P` of points of `K` such that every connected component of the boundary of
`K` contains a point of `P`.  Here `S` is identified with `K ∖ P` by a diffeomorphism `e` of
class `C^∞` from `S` onto the open subset `U = K ∖ P` of `K`, and this diffeomorphism, read as a
map from `S` to `K`, preserves the orientations.

The surface need not be connected, and `P` may contain interior points of `K`.  The connected
components of the boundary of `S` are its *boundary edges*; none of them is compact.

See more: costantino-le-stated-skein p.10
Convention: the surface carries its smooth structure and its orientation as data, and the compact surface is Hausdorff. -/
def IsPuncturedBordered {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) : Prop :=
  ∃ (K : Type u) (_ : TopologicalSpace K) (_ : ChartedSpace (EuclideanHalfSpace 2) K)
      (_ : IsManifold (𝓡∂ 2) ∞ K) (oK : Manifold.Orientation (𝓡∂ 2) K) (P : Set K)
      (U : TopologicalSpace.Opens K) (e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ U),
    CompactSpace K ∧ T2Space K ∧ P.Finite ∧ P.Nonempty ∧
      (∀ y ∈ (𝓡∂ 2).boundary K, (connectedComponentIn ((𝓡∂ 2).boundary K) y ∩ P).Nonempty) ∧
      (U : Set K) = Pᶜ ∧ o.Preserves oK fun x => (e x : K)

end Surface

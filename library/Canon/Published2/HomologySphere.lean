/-
Closed orientable 3-manifolds, and homology 3-spheres with coefficients in the integers modulo `r`.
-/
import Canon.AlgebraicTopology.HomologySphere
import Canon.TopManifold.Closed
import Canon.TopManifold.Orientation

/-!
# Closed orientable 3-manifolds and `ℤ/r`-homology 3-spheres

Both notions are properties of a topological space; neither an atlas nor an orientation is part
of the data.

## Main definitions

* `Published2.HomologySphere.IsClosedOrientableThreeManifold M`: the space `M` is a closed,
  connected, orientable 3-manifold.
* `Published2.HomologySphere.IsModHomologySphere r M`: the space `M` is a `ℤ/r`-homology 3-sphere.
-/

universe u

namespace Published2.HomologySphere

/-- The topological space `M` is a **closed, connected, orientable 3-manifold**: a compact
topological manifold of dimension three without boundary, which is connected and has an
orientation.  No smooth structure is asked for, and no orientation is chosen.

See more: standard textbooks -/
structure IsClosedOrientableThreeManifold (M : Type u) [TopologicalSpace M] : Prop where
  /-- `M` is a compact manifold of dimension three without boundary. -/
  isClosedManifold : TopManifold.IsClosedManifold 3 M
  /-- `M` is connected; in particular it is not empty. -/
  connectedSpace : ConnectedSpace M
  /-- `M` has an orientation. -/
  orientable : Nonempty (TopManifold.Orientation 3 M)

/-- The topological space `M` is a **`ℤ/r`-homology 3-sphere**: a closed, connected, orientable
3-manifold whose first singular homology group `H₁(M; ℤ/r)` vanishes.

See more: standard textbooks
Convention: the vanishing of `H₁(M; ℤ/r)` is asked for; for a closed, connected, orientable 3-manifold it is the same as `H_k(M; ℤ/r) ≅ H_k(S³; ℤ/r)` for every `k`, by Poincaré duality. All `r` are allowed: `r = 0` gives the integral homology 3-spheres and `r = 1` all closed, connected, orientable 3-manifolds. -/
structure IsModHomologySphere (r : ℕ) (M : Type u) [TopologicalSpace M] : Prop
    extends IsClosedOrientableThreeManifold M where
  /-- The first homology group with coefficients in `ℤ/r` is trivial. -/
  subsingleton_singularHomology_one :
    Subsingleton (AlgebraicTopology.singularHomology (ZMod r) 1 M)

end Published2.HomologySphere

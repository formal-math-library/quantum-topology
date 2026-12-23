/-
Systems of disjoint spheres in a 3-manifold.
-/
import Canon.Manifold3.Irreducible
import Canon.TopManifold.Closed

/-!
# Sphere systems

A sphere system is a finite collection of disjoint embedded 2-spheres in a 3-manifold.  It cuts the
manifold into pieces, and the boundary spheres of each piece can be capped off with balls.  The
system is adequate when every piece becomes irreducible in this way; the capped pieces are then the
irreducible summands of the manifold, together with some 3-spheres.

## Main definitions

* `Published2.SphereSystem.IsEmbeddedSphere S`: the subset `S` is an embedded 2-sphere.
* `Published2.SphereSystem.IsSphereSystem 𝒮`: the collection `𝒮` is a sphere system.
* `Published2.SphereSystem.IsPunctured N U`: the closed manifold `N` is the open piece `U` capped
  off.
* `Published2.SphereSystem.IsThin U`: the piece `U` is a 3-sphere when capped off.
* `Published2.SphereSystem.IsAdequate 𝒮`: every piece of the complement of the sphere system `𝒮` is
  irreducible when capped off.
-/

open Metric Topology

namespace Published2.SphereSystem

universe u

/-- The subset `S` of `M` is an *embedded 2-sphere*, with a bicollar: it is closed, and it is the
image of `S² × {0}` under an open embedding `c : S² × ℝ → M`.

Original citation: Brown, Locally flat imbeddings of topological manifolds.
See more: standard notion (Kalmár, Decomposition space theory, arXiv:2103.02977, Definition 4.6 (after Brown,
1962))
Convention: wild spheres are left out; a smooth or piecewise linear 2-sphere in the interior of a 3-manifold has a bicollar. -/
def IsEmbeddedSphere {M : Type u} [TopologicalSpace M] (S : Set M) : Prop :=
  IsClosed S ∧ ∃ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M,
    IsOpenEmbedding c ∧ Set.range (fun x => c (x, 0)) = S

/-- The collection `𝒮` of subsets of `M` is a *sphere system*: it is finite, and its members are
embedded 2-spheres, no two of which meet.

See more: cfw-positivity-universal-pairing p.13 -/
structure IsSphereSystem {M : Type u} [TopologicalSpace M] (𝒮 : Set (Set M)) : Prop where
  finite : 𝒮.Finite
  isEmbeddedSphere : ∀ S ∈ 𝒮, IsEmbeddedSphere S
  disjoint : 𝒮.PairwiseDisjoint id

/-- The closed 3-manifold `N` is the result of *capping off* the piece `U`, a component of the
complement of a sphere system in a 3-manifold: `U` is `N` with finitely many points removed.  Near a
missing point, `U` looks like a ball without its centre, which is a collar `S² × (0, 1)` of a
boundary sphere of `U`.

See more: cfw-positivity-universal-pairing p.13
Convention: a boundary sphere of the open piece `U` is capped off by one point instead of a ball. -/
def IsPunctured (N U : Type*) [TopologicalSpace N] [TopologicalSpace U] : Prop :=
  TopManifold.IsClosedManifold 3 N ∧ ∃ F : Set N, F.Finite ∧ Nonempty (U ≃ₜ (Fᶜ : Set N))

/-- The piece `U` is *thin*: it is a 3-sphere when capped off, so it is the 3-sphere with finitely
many points removed.

See more: cfw-positivity-universal-pairing p.13 -/
def IsThin (U : Type*) [TopologicalSpace U] : Prop :=
  IsPunctured (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) U

/-- The sphere system `𝒮` of the closed 3-manifold `M` is *adequate*: each component of the
complement of the spheres is irreducible when capped off, so it is a closed irreducible 3-manifold
with finitely many points removed.

See more: cfw-positivity-universal-pairing p.13 -/
def IsAdequate {M : Type u} [TopologicalSpace M] (𝒮 : Set (Set M)) : Prop :=
  IsSphereSystem 𝒮 ∧ ∀ x ∈ (⋃₀ 𝒮)ᶜ, ∃ (N : Type u) (_ : TopologicalSpace N),
    Manifold3.IsIrreducible N ∧ IsPunctured N (connectedComponentIn (⋃₀ 𝒮)ᶜ x)

end Published2.SphereSystem

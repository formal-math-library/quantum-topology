import Canon.Other.Proofs.Manifold.Topological
import Mathlib.Topology.UnitInterval

/-!
# Surfaces in 3-manifolds

Properly embedded and two-sided surfaces in a 3-manifold, the discs and balls that their curves
and spheres may bound, and parallelism to the boundary. A surface is a subset with the induced
topology, and the ambient manifold is a plain topological space.
-/

noncomputable section

open Set Metric Topology
open scoped unitInterval

namespace Canon

variable {M : Type*} [TopologicalSpace M]

/-- Each point of the subset has a neighbourhood `U` in it such that `U × (-1, 1)` embeds as an open
subset of the space, the middle level going to `U` by inclusion. -/
def IsLocallyBicollared (S : Set M) : Prop :=
  ∀ x : S, ∃ U : Set S, IsOpen U ∧ x ∈ U ∧
    ∃ c : U × Ioo (-1 : ℝ) 1 → M, IsOpenEmbedding c ∧ ∀ u : U, c (u, ⟨0, by simp⟩) = u.1

/-- A surface properly embedded in a 3-manifold: a closed subset which, in the induced topology,
is a topological 2-manifold with boundary, whose boundary consists of its points on the boundary
of the 3-manifold, where it meets that boundary transversely. Transversality and tameness are
the condition that each point of the surface has a neighbourhood in it with a bicollar.

-/
structure IsProperlyEmbeddedSurface (S : Set M) : Prop where
  isClosed : IsClosed S
  isSurface : IsTopologicalManifoldWithBoundary 2 S
  boundary_eq : Subtype.val '' manifoldBoundary 2 S = S ∩ manifoldBoundary 3 M
  isLocallyBicollared : IsLocallyBicollared S

/-- A properly embedded surface is two-sided, or bicollared, when it has a product neighbourhood:
its product with an open interval embeds as an open subset of the manifold, the middle level
going to the surface by inclusion.

-/
def IsTwoSided (S : Set M) : Prop :=
  ∃ c : S × Ioo (-1 : ℝ) 1 → M, IsOpenEmbedding c ∧ ∀ x : S, c (x, ⟨0, by simp⟩) = x

/-- The set `γ` bounds a disc inside `A`: some embedded closed disc lies in `A` and has `γ` as
the image of its boundary circle.

-/
def BoundsDiscIn (A γ : Set M) : Prop :=
  ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M,
    IsEmbedding f ∧ range f ⊆ A ∧ f '' {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} = γ

/-- The set `S` bounds a ball: some embedded closed 3-ball has `S` as the image of its boundary
sphere.

-/
def BoundsBall (S : Set M) : Prop :=
  ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → M,
    IsEmbedding f ∧ f '' {p | ‖(p : EuclideanSpace ℝ (Fin 3))‖ = 1} = S

/-- A surface is boundary parallel when it can be pushed into the boundary of the 3-manifold
through a product region: an embedded `S × [0, 1]` which starts at `S` by inclusion, ends in the
boundary, and keeps the boundary of `S` in the boundary throughout.

-/
def IsBoundaryParallel (S : Set M) : Prop :=
  ∃ h : S × I → M, IsClosedEmbedding h ∧ (∀ x, h (x, 0) = x) ∧
    (∀ x, h (x, 1) ∈ manifoldBoundary 3 M) ∧
    ∀ x ∈ manifoldBoundary 2 S, ∀ t, h (x, t) ∈ manifoldBoundary 3 M

end Canon

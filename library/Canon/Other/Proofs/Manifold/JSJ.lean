import Canon.Other.Proofs.Manifold.Hyperbolic.Basic
import Canon.Other.Proofs.Manifold.SeifertFibration
import Canon.Other.Proofs.Manifold.ThreeManifold.EssentialTorus
import Mathlib.Order.Minimal

/-!
# Decompositions of three-manifolds along incompressible tori

Finite systems of disjoint incompressible tori whose complementary pieces are Seifert fibred or
hyperbolic, and the minimal such systems.
-/

noncomputable section

open Set

namespace Canon

variable {M : Type*} [TopologicalSpace M]

/-- The connected components of the complement of the union of a family of subsets.

-/
def decompositionPieces (T : Set (Set M)) : Set (Set M) :=
  connectedComponentIn (⋃₀ T)ᶜ '' (⋃₀ T)ᶜ

/-- A geometric decomposition of a three-manifold along tori: a finite, possibly empty, family of
pairwise disjoint incompressible tori such that every component of the complement is Seifert
fibred or hyperbolic.

-/
structure IsGeometricDecomposition (T : Set (Set M)) : Prop where
  finite : T.Finite
  pairwiseDisjoint : T.PairwiseDisjoint id
  isIncompressibleTorus : ∀ S ∈ T, IsIncompressibleTorus S
  isSeifertFibred_or_isHyperbolic :
    ∀ P ∈ decompositionPieces T,
      IsSeifertFibred P ∨ IsHyperbolicThreeManifold (manifoldInterior 3 P)

/-- A minimal geometric decomposition: one no proper subfamily of which is a geometric
decomposition.

-/
def IsMinimalGeometricDecomposition (T : Set (Set M)) : Prop :=
  Minimal IsGeometricDecomposition T

end Canon
